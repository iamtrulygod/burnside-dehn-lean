/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrPrep
import BurnsideDehn.SDiagram.TrapeziumConstrDef

/-!
# Lemma 7.3 of W25: every computation is the history of a trapezium

For a computation `W₀ → ⋯ → W_t` (`t ≥ 1`) of an S-machine with history `H`, we build a diagram
over any presentation containing the relators of `M(S)` together with a trapezium of it
(`SpTrapezium`, glued up to spelling) whose bottom spells `W₀`, whose top spells `W_t`, whose
history is `H` and whose height is `t`, with at most `t · max ‖W_i‖` cells (W25 Lemma 7.3, W20
Lemma 6.3). The construction follows the paper: one θ-band per rule application
(`exists_prepBand`), and the bands are glued along their sides (`exists_zip`), from the top band
down (`Stack.prepend`).

## Main results

* `SDiagram.Stack`: a stack of θ-bands glued along their sides, with its contour cut into four
  pieces.
* `SDiagram.Stack.toSpTrapezium`: a stack is a trapezium.
* `SDiagram.exists_spTrapezium`: Lemma 7.3.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Stack

variable (S : SMachine Q Y R) [DecidableEq Y] {P : Presentation S.Gen}

/-- A **stack of θ-bands** `T₀, …, T_n` (from bottom to top) in a diagram `D`: strips of cells
whose data say that `T_j` is a band of the step `Wf j → Wf (j + 1)` by `θf j`, the `q`-edges
`left j` and `right j` joining the first and the last cells of consecutive bands, and the contour
of `D` cut as `Lp Bt Rp Tp`, where `Bt` reads the trimmed bottom of `T₀` and `Tp` the inverse of
the trimmed top of `T_n`. -/
structure Stack {w : Word S.Gen} (D : Diagram P w) (n : ℕ) (Wf : ℕ → SMachineEmulation.Word Q Y)
    (θf : ℕ → R × Bool) where
  m : ℕ → ℕ
  σ : ℕ → ℕ → CellSpec S.Gen
  c : ℕ → ℕ → D.Cell
  lt : ℕ → ℕ → D.Dart
  rt : ℕ → ℕ → D.Dart
  Bs : ℕ → ℕ → List D.Dart
  Ts : ℕ → ℕ → List D.Dart
  strip : ∀ j ≤ n, IsStrip D (m j + 1) (σ j) (c j) (lt j) (rt j) (Bs j) (Ts j)
  facts : ∀ j ≤ n, BandFacts S (m j) (σ j) (θf j) (Wf j) (Wf (j + 1))
  size : ∀ j ≤ n, m j + 1 ≤ max (Wf j).len (Wf (j + 1)).len
  left : ℕ → D.Dart
  right : ℕ → D.Dart
  left_q : ∀ j < n, isQ S (D.label (left j)).1 = true
  left_bot : ∀ j < n, left j ∈ Bs j 0
  left_top : ∀ j < n, D.pairing.edge (left j) ∈ Ts (j + 1) 0
  right_q : ∀ j < n, isQ S (D.label (right j)).1 = true
  right_bot : ∀ j < n, right j ∈ Bs j (m j)
  right_top : ∀ j < n, D.pairing.edge (right j) ∈ Ts (j + 1) (m (j + 1))
  Lp : List D.Dart
  Bt : List D.Dart
  Rp : List D.Dart
  Tp : List D.Dart
  rim : D.Rim (Lp ++ Bt ++ Rp ++ Tp)
  bt : Bt.map (fun x => invLetter (D.label x)) =
    trimQ S (List.ofFn fun i : Fin (m 0 + 1) => (σ 0 i).T).flatten
  tp : Tp.map (fun x => invLetter (D.label x)) =
    FreeGroup.invRev (trimQ S (List.ofFn fun i : Fin (m n + 1) => (σ n i).B).flatten)
  bt_head : ∀ d ∈ Bt.head?, d ∈ Ts 0 0
  bt_last : ∀ d ∈ Bt.getLast?, d ∈ Ts 0 (m 0)
  tp_last : ∀ d ∈ Tp.getLast?, d ∈ Bs n 0 ∧ isQ S (D.label d).1 = true
  tp_head : ∀ d ∈ Tp.head?, d ∈ Bs n (m n) ∧ isQ S (D.label d).1 = true
  area : D.area = ∑ j ∈ Finset.range (n + 1), (m j + 1)

variable {S}

omit [DecidableEq Y] in
lemma IsStrip.not_mem_outside' {w : Word S.Gen} {D : Diagram P w} {m : ℕ}
    {σ : ℕ → CellSpec S.Gen} {c : ℕ → D.Cell} {lt rt : ℕ → D.Dart} {Bs Ts : ℕ → List D.Dart}
    (hS : IsStrip D m σ c lt rt Bs Ts) {i : ℕ} (hi : i < m) {x : D.Dart}
    (hx : x ∈ lt i :: (Bs i ++ rt i :: Ts i)) : x ∉ D.outside :=
  D.not_mem_outside _ _ ((hS.shape i hi).mem hx)

lemma invRev_ne_nil {X : Type*} {L : List (X × Bool)} (h : L ≠ []) :
    FreeGroup.invRev L ≠ [] := by
  intro e
  apply h
  have h2 := congrArg FreeGroup.invRev e
  rw [FreeGroup.invRev_invRev] at h2
  exact h2

lemma ne_nil_of_map_eq {α β : Type*} {L : List α} {f : α → β} {M : List β} (h : L.map f = M)
    (hM : M ≠ []) : L ≠ [] := by
  rintro rfl
  exact hM h.symm

/-- **One band** is a stack. -/
theorem exists_stack_one (hrels : mRels S ⊆ P.rels) (θ : R × Bool)
    {V : SMachineEmulation.Word Q Y} (hθ : (S.rl θ).Admits V) :
    ∃ (v : Word S.Gen) (D : Diagram P v),
      Nonempty (Stack S D 0 (ncons V fun _ => (S.rl θ).apply V) fun _ => θ) := by
  obtain ⟨v, D, m, σ, c, lt, rt, Bs, Ts, Lp, TN, Rp, BN, hS, hF, hsz, ha, hR, hTN, hBN, h1, h2,
    h3, h4⟩ := exists_prepBand hrels θ hθ
  refine ⟨v, D, ⟨{
    m := fun _ => m
    σ := fun _ => σ
    c := fun _ => c
    lt := fun _ => lt
    rt := fun _ => rt
    Bs := fun _ => Bs
    Ts := fun _ => Ts
    strip := fun _ _ => hS
    facts := fun j hj => ?_
    size := fun j hj => ?_
    left := fun _ => lt 0
    right := fun _ => lt 0
    left_q := fun j hj => absurd hj (Nat.not_lt_zero _)
    left_bot := fun j hj => absurd hj (Nat.not_lt_zero _)
    left_top := fun j hj => absurd hj (Nat.not_lt_zero _)
    right_q := fun j hj => absurd hj (Nat.not_lt_zero _)
    right_bot := fun j hj => absurd hj (Nat.not_lt_zero _)
    right_top := fun j hj => absurd hj (Nat.not_lt_zero _)
    Lp := Lp
    Bt := TN
    Rp := Rp
    Tp := BN
    rim := hR
    bt := hTN
    tp := hBN
    bt_head := h1
    bt_last := h2
    tp_last := h3
    tp_head := h4
    area := by simp [ha] }⟩⟩
  · obtain rfl : j = 0 := by omega
    exact hF
  · obtain rfl : j = 0 := by omega
    exact hsz

/-- **Adding a band at the bottom of a stack**: the band of the step `V → V · θ` is glued to the
bottom of a stack of the computation starting at `V · θ`. -/
theorem Stack.prepend (hrels : mRels S ⊆ P.rels) (θ : R × Bool) {V : SMachineEmulation.Word Q Y}
    (hθ : (S.rl θ).Admits V) {w : Word S.Gen} {D : Diagram P w} {n : ℕ}
    {Wf : ℕ → SMachineEmulation.Word Q Y} {θf : ℕ → R × Bool} (st : Stack S D n Wf θf)
    (hW : (S.rl θ).apply V = Wf 0) :
    ∃ (v : Word S.Gen) (G : Diagram P v), Nonempty (Stack S G (n + 1) (ncons V Wf) (ncons θ θf)) := by
  obtain ⟨vE, E, mE, σE, cE, ltE, rtE, BsE, TsE, LpE, TNE, RpE, BNE, hSE, hFE, hszE, haE, hRE,
    hTNE, hBNE, hE1, hE2, hE3, hE4⟩ := exists_prepBand hrels θ hθ
  rw [hW] at hFE hszE
  -- the pieces are not empty
  have hBt : st.Bt ≠ [] := ne_nil_of_map_eq st.bt (st.facts 0 (Nat.zero_le _)).2.2.2.2.1.ne_nil
  have hBNE0 : BNE ≠ [] := ne_nil_of_map_eq hBNE (invRev_ne_nil hFE.2.2.2.2.2.ne_nil)
  -- rotate the stack so that it starts with its bottom
  obtain ⟨v₁, D₁, ρ, hR₁, ha₁⟩ := exists_rotate st.rim st.Lp.length
  rw [List.append_assoc, List.append_assoc, List.rotate_append_length_eq] at hR₁
  -- put the band and the stack side by side
  obtain ⟨v₂, F, g₁, g₂, hRF, haF, -⟩ := exists_append hRE hR₁ (by simp [hBNE0])
    (by simp [hBt])
  -- glue the top of the band to the bottom of the stack
  have hoE : ∀ x ∈ LpE ++ TNE ++ RpE ++ BNE, x ∉ E.outside := fun x hx => hRE.not_mem hx
  have hoD : ∀ x ∈ st.Lp ++ st.Bt ++ st.Rp ++ st.Tp, x ∉ D.outside := fun x hx => st.rim.not_mem hx
  have hRF' : F.Rim ((LpE ++ TNE ++ RpE).map g₁.dart ++ BNE.map g₁.dart ++
      st.Bt.map (fun x => g₂.dart (ρ.dart x)) ++
        (st.Rp ++ st.Tp ++ st.Lp).map (fun x => g₂.dart (ρ.dart x))) := by
    simpa [List.map_map, Function.comp_def] using hRF
  obtain ⟨v₃, G₁, f, hRG₁, haG₁, hp₁, hp₂⟩ := exists_zip hFE.2.2.2.2.2
    (st.facts 0 (Nat.zero_le _)).2.2.2.2.1 F _ _ _ _ hRF'
    (by
      rw [List.map_map, ← hBNE]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply]
      rw [g₁.label_dart (hoE x (by simp [hx]))])
    (by
      rw [List.map_map, ← st.bt]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply]
      rw [g₂.label_dart (ρ.not_mem_outside (hoD x (by simp [hx]))),
        ρ.label_dart (hoD x (by simp [hx]))])
  -- rotate the result so that it starts with the left side of the stack
  have e₁ : ((LpE ++ TNE ++ RpE).map g₁.dart ++
      (st.Rp ++ st.Tp ++ st.Lp).map (fun x => g₂.dart (ρ.dart x))).map f.dart =
      ((LpE ++ TNE ++ RpE).map (fun x => f.dart (g₁.dart x)) ++
        (st.Rp ++ st.Tp).map (fun x => f.dart (g₂.dart (ρ.dart x)))) ++
        st.Lp.map (fun x => f.dart (g₂.dart (ρ.dart x))) := by
    simp [List.map_map, Function.comp_def]
  rw [e₁] at hRG₁
  obtain ⟨v₄, G, k, hRG, haG⟩ := exists_rotate hRG₁
    ((LpE ++ TNE ++ RpE).map (fun x => f.dart (g₁.dart x)) ++
      (st.Rp ++ st.Tp).map (fun x => f.dart (g₂.dart (ρ.dart x)))).length
  rw [List.rotate_append_length_eq] at hRG
  set φE : Emb E G := g₁.trans (f.trans k) with hφE
  set φD : Emb D G := ρ.trans (g₂.trans (f.trans k)) with hφD
  have eE : φE.dart = fun x => k.dart (f.dart (g₁.dart x)) := rfl
  have eD : φD.dart = fun x => k.dart (f.dart (g₂.dart (ρ.dart x))) := rfl
  -- the first and the last darts of the glued pieces
  obtain ⟨dL, hdL⟩ : ∃ d, BNE.getLast? = some d :=
    Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hBNE0)
  obtain ⟨dH, hdH⟩ : ∃ d, BNE.head? = some d := by
    cases h : BNE.head? with
    | none => exact absurd (List.head?_eq_none_iff.mp h) hBNE0
    | some d => exact ⟨d, rfl⟩
  obtain ⟨bH, hbH⟩ : ∃ d, st.Bt.head? = some d := by
    cases h : st.Bt.head? with
    | none => exact absurd (List.head?_eq_none_iff.mp h) hBt
    | some d => exact ⟨d, rfl⟩
  obtain ⟨bL, hbL⟩ : ∃ d, st.Bt.getLast? = some d :=
    Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hBt)
  have hdLo : dL ∉ E.outside := hoE dL (by simp [List.mem_of_mem_getLast? hdL])
  have hdHo : dH ∉ E.outside := hoE dH (by simp [List.mem_of_mem_head? hdH])
  have hbHo : bH ∉ D.outside := hoD bH (by simp [List.mem_of_mem_head? hbH])
  have hbLo : bL ∉ D.outside := hoD bL (by simp [List.mem_of_mem_getLast? hbL])
  have hleft : G.pairing.edge (φE.dart dL) = φD.dart bH := by
    have h := hp₁ (g₁.dart dL) (by rw [List.getLast?_map, hdL]; rfl)
      (g₂.dart (ρ.dart bH)) (by rw [List.head?_map, hbH]; rfl)
    exact k.edge_eq (f.not_mem_outside (g₁.not_mem_outside hdLo))
      (f.not_mem_outside (g₂.not_mem_outside (ρ.not_mem_outside hbHo))) h
  have hright : G.pairing.edge (φE.dart dH) = φD.dart bL := by
    have h := hp₂ (g₁.dart dH) (by rw [List.head?_map, hdH]; rfl)
      (g₂.dart (ρ.dart bL)) (by rw [List.getLast?_map, hbL]; rfl)
    exact k.edge_eq (f.not_mem_outside (g₁.not_mem_outside hdHo))
      (f.not_mem_outside (g₂.not_mem_outside (ρ.not_mem_outside hbLo))) h
  -- the inner darts of the old stack stay inner
  have hin : ∀ j ≤ n, ∀ i < st.m j + 1, ∀ x ∈ st.lt j i :: (st.Bs j i ++ st.rt j i :: st.Ts j i),
      x ∉ D.outside := fun j hj i hi x hx => IsStrip.not_mem_outside' (st.strip j hj) hi hx
  refine ⟨v₄, G, ⟨{
    m := ncons mE st.m
    σ := ncons σE st.σ
    c := ncons (fun i => φE.cell (cE i)) fun j i => φD.cell (st.c j i)
    lt := ncons (fun i => φE.dart (ltE i)) fun j i => φD.dart (st.lt j i)
    rt := ncons (fun i => φE.dart (rtE i)) fun j i => φD.dart (st.rt j i)
    Bs := ncons (fun i => (BsE i).map φE.dart) fun j i => (st.Bs j i).map φD.dart
    Ts := ncons (fun i => (TsE i).map φE.dart) fun j i => (st.Ts j i).map φD.dart
    strip := fun j hj => ?_
    facts := fun j hj => ?_
    size := fun j hj => ?_
    left := ncons (φE.dart dL) fun j => φD.dart (st.left j)
    right := ncons (φE.dart dH) fun j => φD.dart (st.right j)
    left_q := fun j hj => ?_
    left_bot := fun j hj => ?_
    left_top := fun j hj => ?_
    right_q := fun j hj => ?_
    right_bot := fun j hj => ?_
    right_top := fun j hj => ?_
    Lp := st.Lp.map φD.dart ++ LpE.map φE.dart
    Bt := TNE.map φE.dart
    Rp := RpE.map φE.dart ++ st.Rp.map φD.dart
    Tp := st.Tp.map φD.dart
    rim := ?_
    bt := ?_
    tp := ?_
    bt_head := ?_
    bt_last := ?_
    tp_last := ?_
    tp_head := ?_
    area := ?_ }⟩⟩
  · rcases j with _ | j
    · exact hSE.map φE
    · exact (st.strip j (by omega)).map φD
  · rcases j with _ | j
    · exact hFE
    · exact st.facts j (by omega)
  · rcases j with _ | j
    · exact hszE
    · exact st.size j (by omega)
  · rcases j with _ | j
    · change isQ S (G.label (φE.dart dL)).1 = true
      rw [φE.label_dart hdLo]
      exact (hE3 dL hdL).2
    · change isQ S (G.label (φD.dart (st.left j))).1 = true
      rw [φD.label_dart (hin j (by omega) 0 (by omega) _ (by simp [st.left_bot j (by omega)]))]
      exact st.left_q j (by omega)
  · rcases j with _ | j
    · exact List.mem_map_of_mem (hE3 dL hdL).1
    · exact List.mem_map_of_mem (st.left_bot j (by omega))
  · rcases j with _ | j
    · change G.pairing.edge (φE.dart dL) ∈ (st.Ts 0 0).map φD.dart
      rw [hleft]
      exact List.mem_map_of_mem (st.bt_head bH hbH)
    · change G.pairing.edge (φD.dart (st.left j)) ∈ (st.Ts (j + 1) 0).map φD.dart
      rw [φD.edge_eq (hin j (by omega) 0 (by omega) _ (by simp [st.left_bot j (by omega)]))
        (hin (j + 1) (by omega) 0 (by omega) _ (by simp [st.left_top j (by omega)])) rfl]
      exact List.mem_map_of_mem (st.left_top j (by omega))
  · rcases j with _ | j
    · change isQ S (G.label (φE.dart dH)).1 = true
      rw [φE.label_dart hdHo]
      exact (hE4 dH hdH).2
    · change isQ S (G.label (φD.dart (st.right j))).1 = true
      rw [φD.label_dart (hin j (by omega) (st.m j) (by omega) _
        (by simp [st.right_bot j (by omega)]))]
      exact st.right_q j (by omega)
  · rcases j with _ | j
    · exact List.mem_map_of_mem (hE4 dH hdH).1
    · exact List.mem_map_of_mem (st.right_bot j (by omega))
  · rcases j with _ | j
    · change G.pairing.edge (φE.dart dH) ∈ (st.Ts 0 (st.m 0)).map φD.dart
      rw [hright]
      exact List.mem_map_of_mem (st.bt_last bL hbL)
    · change G.pairing.edge (φD.dart (st.right j)) ∈
        (st.Ts (j + 1) (st.m (j + 1))).map φD.dart
      rw [φD.edge_eq (hin j (by omega) (st.m j) (by omega) _
        (by simp [st.right_bot j (by omega)]))
        (hin (j + 1) (by omega) (st.m (j + 1)) (by omega) _
          (by simp [st.right_top j (by omega)])) rfl]
      exact List.mem_map_of_mem (st.right_top j (by omega))
  · rw [eE, eD]
    simpa [List.map_map, Function.comp_def] using hRG
  · simp only [ncons_zero]
    rw [List.map_map, ← hTNE]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [φE.label_dart (hoE x (by simp [hx]))]
  · simp only [ncons_succ]
    rw [List.map_map, ← st.tp]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [φD.label_dart (hoD x (by simp [hx]))]
  · intro d hd
    rw [List.head?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    exact List.mem_map_of_mem (hE1 d' hd')
  · intro d hd
    rw [List.getLast?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    exact List.mem_map_of_mem (hE2 d' hd')
  · intro d hd
    rw [List.getLast?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    refine ⟨List.mem_map_of_mem (st.tp_last d' hd').1, ?_⟩
    rw [φD.label_dart (hoD d' (by simp [List.mem_of_mem_getLast? hd']))]
    exact (st.tp_last d' hd').2
  · intro d hd
    rw [List.head?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    refine ⟨List.mem_map_of_mem (st.tp_head d' hd').1, ?_⟩
    rw [φD.label_dart (hoD d' (by simp [List.mem_of_mem_head? hd']))]
    exact (st.tp_head d' hd').2
  · rw [haG, haG₁, haF, ha₁, haE, st.area, Finset.sum_range_succ' _ (n + 1)]
    simp only [ncons_succ, ncons_zero]
    omega


omit [DecidableEq Y] in
lemma IsStrip.arc_bot {w : Word S.Gen} {D : Diagram P w} {m : ℕ}
    {σ : ℕ → CellSpec S.Gen} {c : ℕ → D.Cell} {lt rt : ℕ → D.Dart} {Bs Ts : ℕ → List D.Dart}
    (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) (i : Fin (m + 1)) :
    arc (D.cellDarts (c i)) (D.pairing.edge (stripY D m lt rt i.castSucc))
      (stripY D m lt rt i.succ) = Bs i := by
  rw [hS.edge_stripY i]
  exact (arc_eq_of_isRotated (D.cellDarts_isBoundary _).nodup (hS.shape i i.2).rot).1

omit [DecidableEq Y] in
lemma IsStrip.arc_top {w : Word S.Gen} {D : Diagram P w} {m : ℕ}
    {σ : ℕ → CellSpec S.Gen} {c : ℕ → D.Cell} {lt rt : ℕ → D.Dart} {Bs Ts : ℕ → List D.Dart}
    (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) (i : Fin (m + 1)) :
    arc (D.cellDarts (c i)) (stripY D m lt rt i.succ)
      (D.pairing.edge (stripY D m lt rt i.castSucc)) = Ts i := by
  rw [hS.edge_stripY i]
  exact (arc_eq_of_isRotated (D.cellDarts_isBoundary _).nodup (hS.shape i i.2).rot).2

/-- **Every computation is a stack**, built from its last step down. -/
theorem exists_stack (hrels : mRels S ⊆ P.rels) : ∀ (h : List (R × Bool))
    (W W' : SMachineEmulation.Word Q Y), S.Comp W h W' → h ≠ [] →
    ∃ (v : Word S.Gen) (D : Diagram P v) (Wf : ℕ → SMachineEmulation.Word Q Y)
      (θf : ℕ → R × Bool), Nonempty (Stack S D (h.length - 1) Wf θf) ∧
        (∀ j ≤ h.length, Wf j = S.run W (h.take j)) ∧ ∀ j (hj : j < h.length), θf j = h[j]
  | [], _, _, _, hne => absurd rfl hne
  | [θ], W, W', hc, _ => by
    obtain ⟨hθ, -⟩ := SMachine.comp_singleton_iff.mp hc
    obtain ⟨v, D, ⟨st⟩⟩ := exists_stack_one hrels θ hθ
    refine ⟨v, D, _, _, ⟨st⟩, fun j hj => ?_, fun j hj => ?_⟩
    · rcases j with _ | j
      · rfl
      · obtain rfl : j = 0 := by simp at hj; omega
        rfl
    · obtain rfl : j = 0 := by simp at hj; omega
      rfl
  | θ :: θ' :: h, W, W', hc, _ => by
    obtain ⟨hθ, hc'⟩ := SMachine.comp_cons_iff.mp hc
    obtain ⟨v, D, Wf, θf, ⟨st⟩, hWf, hθf⟩ :=
      exists_stack hrels (θ' :: h) _ _ hc' (List.cons_ne_nil _ _)
    have hW0 : (S.rl θ).apply W = Wf 0 := by rw [hWf 0 (Nat.zero_le _)]; rfl
    obtain ⟨v', G, ⟨st'⟩⟩ := st.prepend hrels θ hθ hW0
    refine ⟨v', G, _, _, ⟨st'⟩, fun j hj => ?_, fun j hj => ?_⟩
    · rcases j with _ | j
      · rfl
      · rw [ncons_succ, hWf j (by simp at hj ⊢; omega)]
        rfl
    · rcases j with _ | j
      · rfl
      · rw [ncons_succ, hθf j (by simp at hj ⊢; omega)]
        rfl

/-- A stack of θ-bands is a trapezium (glued up to spelling). -/
def Stack.toSpTrapezium {w : Word S.Gen} {D : Diagram P w} {n : ℕ}
    {Wf : ℕ → SMachineEmulation.Word Q Y} {θf : ℕ → R × Bool} (st : Stack S D n Wf θf) :
    SpTrapezium S D where
  n := n
  len j := st.m j
  cell j i := st.c j i
  dart j := stripY D (st.m j) (st.lt j) (st.rt j)
  band j := by
    have hF := (st.facts j (Nat.lt_succ_iff.mp j.2)).1
    exact (st.strip j (Nat.lt_succ_iff.mp j.2)).isBand (fun i hi => (hF i hi).1)
      (fun i hi => (hF i hi).2.1)
      (fun i hi x hx hm => absurd ((hF i hi).2.2.1 x hx) (by rw [show isT S x.1 = true from hm]; decide))
      (fun i hi x hx hm => absurd ((hF i hi).2.2.2.1 x hx) (by rw [show isT S x.1 = true from hm]; decide))
      (fun i hi => (hF i hi).2.2.2.2)
  first_tq j := by
    obtain ⟨r, k, hr⟩ := (st.facts j (Nat.lt_succ_iff.mp j.2)).2.1
    exact ⟨r, k, ((st.strip j (Nat.lt_succ_iff.mp j.2)).shape 0 (Nat.succ_pos _)).rel.trans hr⟩
  last_tq j := by
    obtain ⟨r, k, hr⟩ := (st.facts j (Nat.lt_succ_iff.mp j.2)).2.2.1
    exact ⟨r, k, ((st.strip j (Nat.lt_succ_iff.mp j.2)).shape (st.m j) (Nat.lt_succ_self _)).rel.trans hr⟩
  glue j V hV := by
    rw [IsStrip.botLabel (st.strip (↑(Fin.castSucc j)) (by simp only [Fin.val_castSucc]; omega))]
      at hV
    rw [IsStrip.topLabel (st.strip (↑(Fin.succ j)) (by simp only [Fin.val_succ]; omega))]
    rw [hV.unique (st.facts j (by omega)).2.2.2.2.2]
    exact (st.facts (j + 1) (by omega)).2.2.2.2.1
  left j := st.left j
  left_q j := st.left_q j j.2
  left_bot j := by
    rw [IsStrip.arc_bot (st.strip (↑(Fin.castSucc j)) (by simp only [Fin.val_castSucc]; omega))]
    exact st.left_bot j j.2
  left_top j := by
    rw [IsStrip.arc_top (st.strip (↑(Fin.succ j)) (by simp only [Fin.val_succ]; omega))]
    exact st.left_top j j.2
  right j := st.right j
  right_q j := st.right_q j j.2
  right_bot j := by
    rw [IsStrip.arc_bot (st.strip (↑(Fin.castSucc j)) (by simp only [Fin.val_castSucc]; omega))]
    exact st.right_bot j j.2
  right_top j := by
    rw [IsStrip.arc_top (st.strip (↑(Fin.succ j)) (by simp only [Fin.val_succ]; omega))]
    exact st.right_top j j.2
  contour := by
    refine ⟨0, FreeGroup.invRev (st.Lp.map fun x => invLetter (D.label x)),
      st.Rp.map fun x => invLetter (D.label x), ?_⟩
    refine (List.rotate_zero w).trans (st.rim.word.trans ?_)
    rw [IsStrip.topLabel (st.strip (↑(0 : Fin (n + 1))) (Nat.zero_le _)),
      IsStrip.botLabel (st.strip (↑(Fin.last n)) le_rfl), FreeGroup.invRev_invRev]
    simp only [List.map_append]
    rw [st.bt, st.tp]
    rfl


section ToSp

variable {w : Word S.Gen} {D : Diagram P w} {n : ℕ} {Wf : ℕ → SMachineEmulation.Word Q Y}
  {θf : ℕ → R × Bool} (st : Stack S D n Wf θf)

lemma Stack.tbot_toSpTrapezium : st.toSpTrapezium.tbot =
    trimQ S (List.ofFn fun i : Fin (st.m 0 + 1) => (st.σ 0 i).T).flatten :=
  congrArg (trimQ S) (IsStrip.topLabel (st.strip 0 (Nat.zero_le _)) _)

lemma Stack.ttop_toSpTrapezium : st.toSpTrapezium.ttop =
    trimQ S (List.ofFn fun i : Fin (st.m n + 1) => (st.σ n i).B).flatten :=
  congrArg (trimQ S) (IsStrip.botLabel (st.strip n le_rfl) _)

lemma Stack.history_toSpTrapezium : st.toSpTrapezium.history =
    List.ofFn fun j : Fin (n + 1) => θf j := by
  unfold SpTrapezium.history thetaProj
  refine filterMap_ofFn _ _ fun j => ?_
  have hs := (st.strip j (Nat.lt_succ_iff.mp j.2)).shape (st.m j) (Nat.lt_succ_self _)
  change thetaOf S (D.label (D.pairing.edge (st.rt j (st.m j)))) = _
  rw [D.paired, hs.label_rt]
  exact (st.facts j (Nat.lt_succ_iff.mp j.2)).2.2.2.1

lemma Stack.height_toSpTrapezium : st.toSpTrapezium.height = n + 1 := rfl

end ToSp

/-- **Lemma 7.3 of W25** (Lemma 6.3 of W20). For a computation `W₀ → ⋯ → W_t` (`t ≥ 1`) of an
S-machine `S` with history `H`, there is a diagram over any presentation containing the relators
of `M(S)` with a trapezium (glued up to spelling) whose trimmed bottom spells `W₀`, whose
trimmed top spells `W_t`, whose history is `H` and whose height is `t`; the diagram has at most
`t · max(‖W₀‖, …, ‖W_t‖)` cells. The words of the computation are `S.run W₀ (H.take i)`. -/
theorem exists_spTrapezium (hrels : mRels S ⊆ P.rels) {W W' : SMachineEmulation.Word Q Y}
    {h : List (R × Bool)} (hc : S.Comp W h W') (hne : h ≠ []) :
    ∃ (w : Word S.Gen) (D : Diagram P w) (T : SpTrapezium S D),
      Spells S T.tbot W ∧ Spells S T.ttop W' ∧ T.history = h ∧ T.height = h.length ∧
        ∀ K : ℕ, (∀ i ≤ h.length, (S.run W (h.take i)).len ≤ K) → D.area ≤ h.length * K := by
  obtain ⟨v, D, Wf, θf, ⟨st⟩, hWf, hθf⟩ := exists_stack hrels h W W' hc hne
  have hlen : 0 < h.length := List.length_pos_iff.mpr hne
  obtain ⟨n, hn⟩ : ∃ n, h.length = n + 1 := ⟨h.length - 1, by omega⟩
  have hn' : h.length - 1 = n := by omega
  rw [hn'] at st
  refine ⟨v, D, st.toSpTrapezium, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := (st.facts 0 (Nat.zero_le _)).2.2.2.2.1
    rw [hWf 0 (Nat.zero_le _)] at h0
    rw [st.tbot_toSpTrapezium]
    exact h0
  · have h1 := (st.facts n le_rfl).2.2.2.2.2
    rw [hWf (n + 1) (by omega), ← hn, List.take_length, ← hc.eq_run] at h1
    rw [st.ttop_toSpTrapezium]
    exact h1
  · rw [st.history_toSpTrapezium]
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, hθf i h2]
  · rw [st.height_toSpTrapezium]
    omega
  · intro K hK
    rw [st.area, hn]
    calc ∑ j ∈ Finset.range (n + 1), (st.m j + 1) ≤ ∑ _j ∈ Finset.range (n + 1), K := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          refine (st.size j (by omega)).trans (max_le ?_ ?_)
          · rw [hWf j (by omega)]; exact hK j (by omega)
          · rw [hWf (j + 1) (by omega)]; exact hK (j + 1) (by omega)
      _ = (n + 1) * K := by simp

end Stack

end SDiagram

end

end BurnsideDehn
