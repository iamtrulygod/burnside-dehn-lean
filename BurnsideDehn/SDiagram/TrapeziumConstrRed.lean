/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrRedStack
import BurnsideDehn.SDiagram.TrapeziumConstrRedZip
import BurnsideDehn.SDiagram.TrapeziumConstrRedPrep

/-!
# Lemma 7.3 of W25 for reduced computations: the trapezium is dipole-free

The trapezia of W25 §7.3 are reduced diagrams. For a reduced computation (its history is a freely
reduced word) the diagram built in `SDiagram.exists_spTrapezium` has no dipoles: the construction
is repeated keeping track of the kinds of the inner edges (`SDiagram.RStack`), and
`SDiagram.RStack.noMirror` excludes mirror cells.

## Main results

* `SDiagram.exists_rstack`: every computation is a stack of the bands of its steps, with the
  kinds of the inner edges recorded.
* `SDiagram.exists_spTrapezium_dipoleFree`: Lemma 7.3 of W25 with a dipole-free diagram, for a
  reduced computation.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Helpers

variable {X : Type*} {P : Presentation X}

lemma flatMap_map_eq {α β : Type*} (g : α → β) (L : List ℕ) (h : ℕ → List α) :
    L.flatMap (fun i => (h i).map g) = (L.flatMap h).map g := by
  rw [List.map_flatMap]

lemma flatMap_map_rev_eq {α β : Type*} (g : α → β) (L : List ℕ) (h : ℕ → List α) :
    L.flatMap (fun i => ((h i).map g).reverse) = (L.flatMap fun i => (h i).reverse).map g := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.map_reverse]

/-- The darts of the cells of a strip with all the cells of the diagram, sorted by the pieces of
the contour of the band: the right and left darts of consecutive cells are glued to each other,
and every other dart lies on one of the four pieces. -/
lemma band_dart_cases {w : Word X} {E : Diagram P w} {m : ℕ} {σ : ℕ → CellSpec X}
    {c : ℕ → E.Cell} {lt rt : ℕ → E.Dart} {Bs Ts : ℕ → List E.Dart}
    (hS : IsStrip E (m + 1) σ c lt rt Bs Ts) (ha : E.area = m + 1)
    {BA BB TA TB Lp TN Rp BN : List E.Dart}
    (hB : (List.range (m + 1)).flatMap Bs = BA ++ BN.reverse ++ BB)
    (hT : (List.range (m + 1)).flatMap (fun i => (Ts i).reverse) = TA ++ TN ++ TB)
    (hLp : Lp = BA.reverse ++ lt 0 :: TA) (hRp : Rp = TB ++ rt m :: BB.reverse)
    {c' : E.Cell} {x : E.Dart} (hx : x ∈ E.cellDarts c') :
    (∃ i < m, (x = rt i ∧ E.pairing.edge x = lt (i + 1)) ∨
      (x = lt (i + 1) ∧ E.pairing.edge x = rt i)) ∨ x ∈ Lp ∨ x ∈ TN ∨ x ∈ Rp ∨ x ∈ BN := by
  have hbij : Function.Bijective fun i : Fin (m + 1) => c i := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => Fin.ext
      (hS.inj i i.2 j j.2 h), by simp [← ha, Diagram.area]⟩
  obtain ⟨i, rfl⟩ := hbij.2 c'
  have hx' := (hS.shape i i.2).rot.mem_iff.mp hx
  simp only [List.mem_cons, List.mem_append] at hx'
  rcases hx' with rfl | hx' | rfl | hx'
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · refine Or.inr (Or.inl ?_)
      rw [hLp, show (i : ℕ) = 0 from h0]
      simp
    · obtain ⟨i', hi'⟩ : ∃ i', (i : ℕ) = i' + 1 := ⟨i - 1, by omega⟩
      refine Or.inl ⟨i', by have := i.2; omega, Or.inr ⟨by rw [hi'], ?_⟩⟩
      rw [hi', ← hS.link i' (by have := i.2; omega), E.pairing.edge_edge]
  · have hm : x ∈ BA ++ BN.reverse ++ BB := by
      rw [← hB]
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr i.2, hx'⟩
    simp only [List.mem_append, List.mem_reverse] at hm
    rcases hm with (hm | hm) | hm
    · exact Or.inr (Or.inl (by rw [hLp]; simp [hm]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hRp]; simp [hm]))))
  · rcases Nat.lt_or_ge (i : ℕ) m with h0 | h0
    · exact Or.inl ⟨i, h0, Or.inl ⟨rfl, hS.link i (by omega)⟩⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      rw [hRp, show (i : ℕ) = m by have := i.2; omega]
      simp
  · have hm : x ∈ TA ++ TN ++ TB := by
      rw [← hT]
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr i.2, List.mem_reverse.mpr hx'⟩
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact Or.inr (Or.inl (by rw [hLp]; simp [hm]))
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hRp]; simp [hm]))))

lemma _root_.BurnsideDehn.Diagram.IsStrip.not_mem_outside_flatMap {w : Word X} {E : Diagram P w} {m : ℕ}
    {σ : ℕ → CellSpec X} {c : ℕ → E.Cell} {lt rt : ℕ → E.Dart} {Bs Ts : ℕ → List E.Dart}
    (hS : IsStrip E (m + 1) σ c lt rt Bs Ts) :
    (∀ x ∈ (List.range (m + 1)).flatMap Bs, x ∉ E.outside) ∧
      ∀ x ∈ (List.range (m + 1)).flatMap (fun i => (Ts i).reverse), x ∉ E.outside := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    exact E.not_mem_outside _ _ ((hS.shape i (List.mem_range.mp hi)).mem (by simp [hx]))
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    exact E.not_mem_outside _ _ ((hS.shape i (List.mem_range.mp hi)).mem
      (by simp [List.mem_reverse.mp hx]))

end Helpers

section Stack

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}

lemma RStack.not_mem_outside_bsAll {w : Word S.Gen} {D : Diagram P w} {n : ℕ}
    {Wf : ℕ → SMachineEmulation.Word Q Y} {θf : ℕ → R × Bool} (st : RStack S D n Wf θf)
    {j : ℕ} (hj : j ≤ n) {x : D.Dart} (hx : x ∈ bsAll st.m st.Bs j) : x ∉ D.outside :=
  ((st.strip j hj).not_mem_outside_flatMap).1 x hx

lemma RStack.not_mem_outside_tsAll {w : Word S.Gen} {D : Diagram P w} {n : ℕ}
    {Wf : ℕ → SMachineEmulation.Word Q Y} {θf : ℕ → R × Bool} (st : RStack S D n Wf θf)
    {j : ℕ} (hj : j ≤ n) {x : D.Dart} (hx : x ∈ tsAll st.m st.Ts j) : x ∉ D.outside :=
  ((st.strip j hj).not_mem_outside_flatMap).2 x hx

/-- **One band** is a stack of the bands of a computation. -/
theorem exists_rstack_one (hrels : mRels S ⊆ P.rels) (θ : R × Bool)
    {V : SMachineEmulation.Word Q Y} (hθ : (S.rl θ).Admits V) :
    ∃ (v : Word S.Gen) (D : Diagram P v),
      Nonempty (RStack S D 0 (ncons V fun _ => (S.rl θ).apply V) fun _ => θ) := by
  obtain ⟨v, D, m, σ, c, lt, rt, Bs, Ts, Lp, TN, Rp, BN, hS, hF, hsz, ha, hR, hTN, hBN, h1, h2,
    h3, h4, ⟨V₀, hV₀, hgl, hσ⟩, ⟨BA, BB, TA, TB, hBA, hTA, hLp, hRp⟩⟩ :=
    exists_prepBand' hrels θ hθ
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
    area := by simp [ha]
    V₀ := fun _ => V₀
    adm := fun _ _ => hV₀
    glen := fun _ _ => hgl
    σ_eq := fun _ _ => hσ
    bt_infix := ⟨TA, TB, hTA⟩
    cls := ?_ }⟩⟩
  · obtain rfl : j = 0 := by omega
    exact hF
  · obtain rfl : j = 0 := by omega
    exact hsz
  · intro c₀ x hx c' hx'
    have hout : ∀ p ∈ Lp ++ TN ++ Rp ++ BN, D.pairing.edge p ∉ D.cellDarts c' :=
      fun p hp h => D.not_mem_outside _ _ h (hR.edge_mem hp)
    rcases band_dart_cases hS ha hBA hTA hLp hRp hx with ⟨i, hi, h⟩ | h | h | h | h
    · exact Or.inl ⟨0, le_rfl, i, hi, h⟩
    all_goals exact absurd hx' (hout x (by simp [h]))

/-- **Adding a band at the bottom of a stack of the bands of a computation** (`Stack.prepend`,
keeping track of the kinds of the inner edges). -/
theorem RStack.prepend (hrels : mRels S ⊆ P.rels) (θ : R × Bool) {V : SMachineEmulation.Word Q Y}
    (hθ : (S.rl θ).Admits V) {w : Word S.Gen} {D : Diagram P w} {n : ℕ}
    {Wf : ℕ → SMachineEmulation.Word Q Y} {θf : ℕ → R × Bool} (st : RStack S D n Wf θf)
    (hW : (S.rl θ).apply V = Wf 0) :
    ∃ (v : Word S.Gen) (G : Diagram P v),
      Nonempty (RStack S G (n + 1) (ncons V Wf) (ncons θ θf)) := by
  obtain ⟨vE, E, mE, σE, cE, ltE, rtE, BsE, TsE, LpE, TNE, RpE, BNE, hSE, hFE, hszE, haE, hRE,
    hTNE, hBNE, hE1, hE2, hE3, hE4, ⟨V₀E, hV₀E, hglE, hσE⟩, ⟨BA, BB, TA, TB, hBA, hTA, hLpE, hRpE⟩⟩ :=
    exists_prepBand' hrels θ hθ
  rw [hW] at hFE hszE
  -- the pieces are not empty
  have hBt : st.Bt ≠ [] := ne_nil_of_map_eq st.bt (st.facts 0 (Nat.zero_le _)).2.2.2.2.1.ne_nil
  have hBNE0 : BNE ≠ [] := ne_nil_of_map_eq hBNE (invRev_ne_nil hFE.2.2.2.2.2.ne_nil)
  -- rotate the stack so that it starts with its bottom
  obtain ⟨v₁, D₁, ρ, hR₁, ha₁⟩ := exists_rotate st.rim st.Lp.length
  rw [List.append_assoc, List.append_assoc, List.rotate_append_length_eq] at hR₁
  -- put the band and the stack side by side
  obtain ⟨v₂, F, g₁, g₂, hRF, haF, hdisj⟩ := exists_append hRE hR₁ (by simp [hBNE0])
    (by simp [hBt])
  -- glue the top of the band to the bottom of the stack
  have hoE : ∀ x ∈ LpE ++ TNE ++ RpE ++ BNE, x ∉ E.outside := fun x hx => hRE.not_mem hx
  have hoD : ∀ x ∈ st.Lp ++ st.Bt ++ st.Rp ++ st.Tp, x ∉ D.outside := fun x hx => st.rim.not_mem hx
  have hRF' : F.Rim ((LpE ++ TNE ++ RpE).map g₁.dart ++ BNE.map g₁.dart ++
      st.Bt.map (fun x => g₂.dart (ρ.dart x)) ++
        (st.Rp ++ st.Tp ++ st.Lp).map (fun x => g₂.dart (ρ.dart x))) := by
    simpa [List.map_map, Function.comp_def] using hRF
  obtain ⟨v₃, G₁, f, hRG₁, haG₁, hp₁, hp₂, hp₃⟩ := exists_zip' hFE.2.2.2.2.2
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
  -- the rim of the result
  have hRG' : G.Rim ((st.Lp.map φD.dart ++ LpE.map φE.dart) ++ TNE.map φE.dart ++
      (RpE.map φE.dart ++ st.Rp.map φD.dart) ++ st.Tp.map φD.dart) := by
    rw [eE, eD]
    simpa [List.map_map, Function.comp_def] using hRG
  have hGout : ∀ p ∈ (st.Lp.map φD.dart ++ LpE.map φE.dart) ++ TNE.map φE.dart ++
      (RpE.map φE.dart ++ st.Rp.map φD.dart) ++ st.Tp.map φD.dart,
      ∀ c', G.pairing.edge p ∉ G.cellDarts c' :=
    fun p hp c' h => G.not_mem_outside _ _ h (hRG'.edge_mem hp)
  -- the cells of the result
  have hcellG : ∀ c : G.Cell, (∃ a, φE.cell a = c) ∨ ∃ b, φD.cell b = c :=
    Emb.cell_cases φE φD (fun a b h => hdisj a (ρ.cell b)
      (f.cell_injective (k.cell_injective h))) (by rw [haG, haG₁, haF, ha₁])
  -- the two glued pieces are disjoint
  have hTpTN : ∀ u ∈ BNE.map g₁.dart, u ∈ st.Bt.map (fun x => g₂.dart (ρ.dart x)) → False := by
    intro u h1 h2
    have h3 := (List.nodup_append.mp (List.nodup_append.mp hRF'.nodup).1).2.2
    exact h3 u (List.mem_append_right _ h1) u h2 rfl
  have hoBsE := hSE.not_mem_outside_flatMap
  -- the kinds of the inner edges of the result
  have hcls : ∀ (c : G.Cell) (x : G.Dart), x ∈ G.cellDarts c → ∀ c' : G.Cell,
      G.pairing.edge x ∈ G.cellDarts c' →
      EdgeCls G (n + 1) (ncons mE st.m)
        (ncons (fun i => φE.dart (ltE i)) fun j i => φD.dart (st.lt j i))
        (ncons (fun i => φE.dart (rtE i)) fun j i => φD.dart (st.rt j i))
        (ncons (fun i => (BsE i).map φE.dart) fun j i => (st.Bs j i).map φD.dart)
        (ncons (fun i => (TsE i).map φE.dart) fun j i => (st.Ts j i).map φD.dart) x := by
    intro c x hx c' hx'
    have eB0 : bsAll (ncons mE st.m)
        (ncons (fun i => (BsE i).map φE.dart) fun j i => (st.Bs j i).map φD.dart) 0 =
        ((List.range (mE + 1)).flatMap BsE).map φE.dart :=
      flatMap_map_eq φE.dart (List.range (mE + 1)) BsE
    have eBs : ∀ j, bsAll (ncons mE st.m)
        (ncons (fun i => (BsE i).map φE.dart) fun j i => (st.Bs j i).map φD.dart) (j + 1) =
        (bsAll st.m st.Bs j).map φD.dart := fun j =>
      flatMap_map_eq φD.dart (List.range (st.m j + 1)) (st.Bs j)
    have eTs : ∀ j, tsAll (ncons mE st.m)
        (ncons (fun i => (TsE i).map φE.dart) fun j i => (st.Ts j i).map φD.dart) (j + 1) =
        (tsAll st.m st.Ts j).map φD.dart := fun j =>
      flatMap_map_rev_eq φD.dart (List.range (st.m j + 1)) (st.Ts j)
    rcases hcellG c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · -- a cell of the new band
      obtain ⟨y, hy, rfl⟩ := φE.exists_dart hx
      have hyo : y ∉ E.outside := E.not_mem_outside _ _ hy
      rcases band_dart_cases hSE haE hBA hTA hLpE hRpE hy with ⟨i, hi, h⟩ | hL | hT | hR | hB
      · refine Or.inl ⟨0, Nat.zero_le _, i, hi, ?_⟩
        show (φE.dart y = φE.dart (rtE i) ∧ G.pairing.edge (φE.dart y) = φE.dart (ltE (i + 1))) ∨
          (φE.dart y = φE.dart (ltE (i + 1)) ∧ G.pairing.edge (φE.dart y) = φE.dart (rtE i))
        rcases h with ⟨rfl, he⟩ | ⟨rfl, he⟩
        · exact Or.inl ⟨rfl, φE.edge_eq hyo
            (IsStrip.not_mem_outside' hSE (i := i + 1) (by omega) (by simp)) he⟩
        · exact Or.inr ⟨rfl, φE.edge_eq hyo
            (IsStrip.not_mem_outside' hSE (i := i) (by omega) (by simp)) he⟩
      · exact absurd hx' (hGout _ (by
          simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hL))))) c')
      · exact absurd hx' (hGout _ (by
          simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hT)))) c')
      · exact absurd hx' (hGout _ (by
          simp only [List.mem_append]
          exact Or.inl (Or.inr (Or.inl (List.mem_map_of_mem hR)))) c')
      · -- glued to the old stack
        have hyF : g₁.dart y ∈ BNE.map g₁.dart ++ st.Bt.map (fun x => g₂.dart (ρ.dart x)) :=
          List.mem_append_left _ (List.mem_map_of_mem hB)
        obtain ⟨z, hz, hze, hzc⟩ := hp₃ _ hyF
        have hzo : z ∉ F.outside := hRF'.not_mem (by
          simp only [List.mem_append] at hz ⊢; tauto)
        have hedge : G.pairing.edge (φE.dart y) = k.dart (f.dart z) :=
          k.edge_eq (f.not_mem_outside (g₁.not_mem_outside hyo)) (f.not_mem_outside hzo) hze
        rcases hzc with ⟨-, hzN⟩ | ⟨hyN, -⟩ | hp | hp
        · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hzN
          have hedge' : G.pairing.edge (φE.dart y) = φD.dart b' := hedge
          obtain ⟨A, B, hAB⟩ := st.bt_infix
          refine Or.inr (Or.inl ⟨0, Nat.succ_pos _, Or.inl ⟨?_, ?_⟩⟩)
          · rw [eB0, hBA]
            have hm : y ∈ BA ++ BNE.reverse ++ BB := by simp [hB]
            exact List.mem_map_of_mem hm
          · rw [hedge', eTs, hAB]
            have hm : b' ∈ A ++ st.Bt ++ B := by simp [hb']
            exact List.mem_map_of_mem hm
        · exact (hTpTN _ (List.mem_map_of_mem hB) hyN).elim
        · obtain ⟨y'', hy'', rfl⟩ := List.mem_map.mp hp.mem.2
          have hp1 := RedPair.of_map (lab := fun x => invLetter (E.label x))
            (fun u hu u' hu' e => g₁.dart_inj u u' (hoE u (by simp [hu]))
              (hoE u' (by simp [hu'])) e)
            (fun u hu => congrArg invLetter (g₁.label_dart (hoE u (by simp [hu])))) hB hy'' hp
          have hp2 : RedPair E.label BNE.reverse y y'' :=
            hp1.reverse.congr fun u _ => (SDiagram.invLetter_invLetter _).symm
          have hp3 : RedPair E.label ((List.range (mE + 1)).flatMap BsE) y y'' := by
            rw [hBA]
            exact hp2.extend BA BB
          have hedge' : G.pairing.edge (φE.dart y) = φE.dart y'' := hedge
          refine Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_le _, ?_⟩))
          rw [hedge', eB0]
          exact hp3.map (g := φE.dart) fun u hu => φE.label_dart (hoBsE.1 u hu)
        · exact (hTpTN _ (List.mem_map_of_mem hB) hp.mem.1).elim
    · -- a cell of the old stack
      obtain ⟨y, hy, rfl⟩ := φD.exists_dart hx
      have hyo : y ∉ D.outside := D.not_mem_outside _ _ hy
      by_cases hye : D.pairing.edge y ∈ D.outside
      · have hyP : y ∈ st.Lp ∨ y ∈ st.Bt ∨ y ∈ st.Rp ∨ y ∈ st.Tp := by
          have hye' := hye
          rw [st.rim.1] at hye'
          obtain ⟨p, hp, hpy⟩ := List.mem_map.mp hye'
          rw [D.pairing.edge.injective hpy] at hp
          simpa [or_assoc] using hp
        rcases hyP with hL | hBt | hR | hT
        · exact absurd hx' (hGout _ (by
            simp only [List.mem_append]
            exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hL))))) c')
        · -- glued to the new band
          have hyF : g₂.dart (ρ.dart y) ∈
              BNE.map g₁.dart ++ st.Bt.map (fun x => g₂.dart (ρ.dart x)) :=
            List.mem_append_right _ (List.mem_map_of_mem (f := fun x => g₂.dart (ρ.dart x)) hBt)
          obtain ⟨z, hz, hze, hzc⟩ := hp₃ _ hyF
          have hzo : z ∉ F.outside := hRF'.not_mem (by
            simp only [List.mem_append] at hz ⊢; tauto)
          have hedge : G.pairing.edge (φD.dart y) = k.dart (f.dart z) :=
            k.edge_eq (f.not_mem_outside (g₂.not_mem_outside (ρ.not_mem_outside hyo)))
              (f.not_mem_outside hzo) hze
          rcases hzc with ⟨hyT, -⟩ | ⟨-, hzT⟩ | hp | hp
          · exact (hTpTN _ hyT
              (List.mem_map_of_mem (f := fun x => g₂.dart (ρ.dart x)) hBt)).elim
          · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hzT
            have hedge' : G.pairing.edge (φD.dart y) = φE.dart y' := hedge
            obtain ⟨A, B, hAB⟩ := st.bt_infix
            refine Or.inr (Or.inl ⟨0, Nat.succ_pos _, Or.inr ⟨?_, ?_⟩⟩)
            · rw [eTs, hAB]
              have hm : y ∈ A ++ st.Bt ++ B := by simp [hBt]
              exact List.mem_map_of_mem hm
            · rw [hedge', eB0, hBA]
              have hm : y' ∈ BA ++ BNE.reverse ++ BB := by simp [hy']
              exact List.mem_map_of_mem hm
          · exact (hTpTN _ hp.mem.1
              (List.mem_map_of_mem (f := fun x => g₂.dart (ρ.dart x)) hBt)).elim
          · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hp.mem.2
            have hpo : ∀ u ∈ st.Bt, u ∉ D.outside := fun u hu => hoD u (by simp [hu])
            have hp1 := RedPair.of_map (lab := fun x => invLetter (D.label x))
              (g := fun x => g₂.dart (ρ.dart x))
              (fun u hu u' hu' e => ρ.dart_inj u u' (hpo u hu) (hpo u' hu')
                (g₂.dart_inj _ _ (ρ.not_mem_outside (hpo u hu)) (ρ.not_mem_outside (hpo u' hu')) e))
              (fun u hu => congrArg invLetter
                ((g₂.label_dart (ρ.not_mem_outside (hpo u hu))).trans (ρ.label_dart (hpo u hu))))
              hBt hy' hp
            obtain ⟨A, B, hAB⟩ := st.bt_infix
            have hp3 : RedPair (fun x => invLetter (D.label x)) (tsAll st.m st.Ts 0) y y' := by
              rw [hAB]
              exact hp1.extend A B
            have hedge' : G.pairing.edge (φD.dart y) = φD.dart y' := hedge
            refine Or.inr (Or.inr (Or.inr ⟨0 + 1, by omega, ?_⟩))
            rw [hedge', eTs]
            exact hp3.map (g := φD.dart) fun u hu =>
              congrArg invLetter (φD.label_dart (st.not_mem_outside_tsAll (Nat.zero_le _) hu))
        · exact absurd hx' (hGout _ (by
            simp only [List.mem_append]
            exact Or.inl (Or.inr (Or.inr (List.mem_map_of_mem hR)))) c')
        · exact absurd hx' (hGout _ (by
            simp only [List.mem_append]
            exact Or.inr (List.mem_map_of_mem hT)) c')
      · -- an edge of the old stack
        have hedge : G.pairing.edge (φD.dart y) = φD.dart (D.pairing.edge y) :=
          φD.edge_dart y hyo hye
        obtain ⟨c'', hc''⟩ := D.exists_cell _ hye
        rcases st.cls _ y hy c'' hc'' with ⟨j, hj, i, hi, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, hp⟩ |
            ⟨j, hj, hp⟩
        · refine Or.inl ⟨j + 1, by omega, i, hi, ?_⟩
          rcases h with ⟨rfl, he⟩ | ⟨rfl, he⟩
          · exact Or.inl ⟨rfl, by rw [hedge, he]; rfl⟩
          · exact Or.inr ⟨rfl, by rw [hedge, he]; rfl⟩
        · refine Or.inr (Or.inl ⟨j + 1, by omega, ?_⟩)
          rw [eBs, eTs, hedge]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨List.mem_map_of_mem h1, List.mem_map_of_mem h2⟩
          · exact Or.inr ⟨List.mem_map_of_mem h1, List.mem_map_of_mem h2⟩
        · refine Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, ?_⟩))
          rw [eBs, hedge]
          exact hp.map fun u hu => φD.label_dart (st.not_mem_outside_bsAll hj hu)
        · refine Or.inr (Or.inr (Or.inr ⟨j + 1, by omega, ?_⟩))
          rw [eTs, hedge]
          exact hp.map fun u hu =>
            congrArg invLetter (φD.label_dart (st.not_mem_outside_tsAll hj hu))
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
    rim := hRG'
    bt := ?_
    tp := ?_
    bt_head := ?_
    bt_last := ?_
    tp_last := ?_
    tp_head := ?_
    area := ?_
    V₀ := ncons V₀E st.V₀
    adm := fun j hj => ?_
    glen := fun j hj => ?_
    σ_eq := fun j hj => ?_
    bt_infix := ?_
    cls := hcls }⟩⟩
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
  · rcases j with _ | j
    · exact hV₀E
    · exact st.adm j (by omega)
  · rcases j with _ | j
    · exact hglE
    · exact st.glen j (by omega)
  · rcases j with _ | j
    · exact hσE
    · exact st.σ_eq j (by omega)
  · refine ⟨TA.map φE.dart, TB.map φE.dart, ?_⟩
    show (List.range (mE + 1)).flatMap (fun i => ((TsE i).map φE.dart).reverse) = _
    rw [flatMap_map_rev_eq, hTA]
    simp


/-- **Every computation is a stack** (`exists_stack`), with the kinds of the inner edges. -/
theorem exists_rstack (hrels : mRels S ⊆ P.rels) : ∀ (h : List (R × Bool))
    (W W' : SMachineEmulation.Word Q Y), S.Comp W h W' → h ≠ [] →
    ∃ (v : Word S.Gen) (D : Diagram P v) (Wf : ℕ → SMachineEmulation.Word Q Y)
      (θf : ℕ → R × Bool), Nonempty (RStack S D (h.length - 1) Wf θf) ∧
        (∀ j ≤ h.length, Wf j = S.run W (h.take j)) ∧ ∀ j (hj : j < h.length), θf j = h[j]
  | [], _, _, _, hne => absurd rfl hne
  | [θ], W, W', hc, _ => by
    obtain ⟨hθ, -⟩ := SMachine.comp_singleton_iff.mp hc
    obtain ⟨v, D, ⟨st⟩⟩ := exists_rstack_one hrels θ hθ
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
      exists_rstack hrels (θ' :: h) _ _ hc' (List.cons_ne_nil _ _)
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

/-- **Lemma 7.3 of W25 for reduced computations.** For a reduced computation `W₀ → ⋯ → W_t`
(`t ≥ 1`) of an S-machine `S` with history `H`, the diagram of `exists_spTrapezium` can be taken
dipole-free: there is a dipole-free diagram over any presentation containing the relators of
`M(S)` with a trapezium (glued up to spelling) whose trimmed bottom spells `W₀`, whose trimmed top
spells `W_t`, whose history is `H` and whose height is `t`, with at most
`t · max(‖W₀‖, …, ‖W_t‖)` cells. -/
theorem exists_spTrapezium_dipoleFree (hrels : mRels S ⊆ P.rels)
    {W W' : SMachineEmulation.Word Q Y} {h : List (R × Bool)} (hc : S.ReducedComp W h W')
    (hne : h ≠ []) :
    ∃ (w : Word S.Gen) (D : Diagram P w) (T : SpTrapezium S D),
      Spells S T.tbot W ∧ Spells S T.ttop W' ∧ T.history = h ∧ T.height = h.length ∧
        (∀ K : ℕ, (∀ i ≤ h.length, (S.run W (h.take i)).len ≤ K) → D.area ≤ h.length * K) ∧
        D.DipoleFree := by
  obtain ⟨v, D, Wf, θf, ⟨st⟩, hWf, hθf⟩ := exists_rstack hrels h W W' hc.1 hne
  have hlen : 0 < h.length := List.length_pos_iff.mpr hne
  obtain ⟨n, hn⟩ : ∃ n, h.length = n + 1 := ⟨h.length - 1, by omega⟩
  have hn' : h.length - 1 = n := by omega
  rw [hn'] at st
  -- consecutive letters of the history are not inverse to each other
  have hred : ∀ j < n, θf (j + 1) ≠ ((θf j).1, !(θf j).2) := by
    intro j hj e
    have h2 : (h.drop j).take 2 = [h[j]'(by omega), h[j + 1]'(by omega)] := by
      refine List.ext_getElem (by simp; omega) fun k h1 h3 => ?_
      have hk : k < 2 := by simpa using h3
      interval_cases k <;> simp
    have hr : FreeGroup.IsReduced [h[j]'(by omega), h[j + 1]'(by omega)] := by
      rw [← h2]
      exact hc.2.infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    have hc' := (List.isChain_cons_cons.mp hr).1
    rw [hθf j (by omega), hθf (j + 1) (by omega)] at e
    rw [e] at hc'
    have := hc' rfl
    simp at this
  refine ⟨v, D, st.toStack.toSpTrapezium, ?_, ?_, ?_, ?_, ?_, (st.noMirror hred).dipoleFree⟩
  · have h0 := (st.facts 0 (Nat.zero_le _)).2.2.2.2.1
    rw [hWf 0 (Nat.zero_le _)] at h0
    rw [st.toStack.tbot_toSpTrapezium]
    exact h0
  · have h1 := (st.facts n le_rfl).2.2.2.2.2
    rw [hWf (n + 1) (by omega), ← hn, List.take_length, ← hc.1.eq_run] at h1
    rw [st.toStack.ttop_toSpTrapezium]
    exact h1
  · rw [st.toStack.history_toSpTrapezium]
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, hθf i h2]
  · rw [st.toStack.height_toSpTrapezium]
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
