/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrZip

/-!
# The θ-band of one step of a computation, ready for gluing

For a step `V → V · θ` of a computation (`θ` a positive or a negative rule), we build the θ-band of
W25 Lemma 7.3 (W20 Lemma 6.3) and cut its contour into four pieces `Lp`, `TN`, `Rp`, `BN`: `TN`
reads the trimmed bottom of the band, which spells `V`, and `BN` reads the inverse of its trimmed
top, which spells `V · θ`. (In the conventions of `IsBand` the paper's bottom of a band is its
`topLabel` and the paper's top is its `botLabel`.) We also record the cells containing the first
and the last darts of `TN` and `BN`; they give the `q`-edges of the sides of a trapezium.

## Main results

* `SDiagram.BandFacts`: what the data of the cells of the band say about its labels.
* `SDiagram.exists_prepBand`: the band.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Lists

lemma map_flatMap_range {α β : Type*} (g : ℕ → List α) (φ : α → β) (g' : ℕ → List β) :
    ∀ n, (∀ i < n, (g i).map φ = g' i) →
      ((List.range n).flatMap g).map φ = (List.ofFn fun i : Fin n => g' i).flatten
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.map_append,
      map_flatMap_range g φ g' n fun i hi => h i (by omega), List.ofFn_succ', List.concat_eq_append,
      List.flatten_append, List.flatMap_singleton, h n (by omega)]
    simp

lemma flatMap_range_succ_succ {α : Type*} (g : ℕ → List α) (k : ℕ) :
    (List.range (k + 2)).flatMap g =
      g 0 ++ ((List.range k).map (· + 1)).flatMap g ++ g (k + 1) := by
  rw [List.range_succ_eq_map, List.range_succ, List.map_append, List.flatMap_cons,
    List.flatMap_append]
  simp [List.append_assoc]

variable {S : SMachine Q Y R}

/-- Cutting a side of a band at its first and its last state letter. -/
lemma exists_trim_split {α : Type*} (φ : α → S.Gen × Bool) (m : ℕ) (Ds : ℕ → List α)
    {u u' v v' : List (Y × Bool)} {a z : S.Gen × Bool} (ha : isQ S a.1 = true)
    (hz : isQ S z.1 = true) (h0 : (Ds 0).map φ = aWordOf S u ++ a :: aWordOf S u')
    (hm : (Ds m).map φ = aWordOf S v ++ z :: aWordOf S v') :
    ∃ TA TN TB : List α, (List.range (m + 1)).flatMap Ds = TA ++ TN ++ TB ∧
      TA.map φ = aWordOf S u ∧ TB.map φ = aWordOf S v' ∧
      (∀ d ∈ TN.head?, d ∈ Ds 0 ∧ φ d = a) ∧ (∀ d ∈ TN.getLast?, d ∈ Ds m ∧ φ d = z) := by
  obtain ⟨P₀, R₀, hD0, hP₀, hR₀⟩ := List.map_eq_append_iff.mp h0
  obtain ⟨d₀, P₀', rfl, hd₀, hP₀'⟩ := List.map_eq_cons_iff.mp hR₀
  obtain ⟨Pm, Rm, hDm, hPm, hRm⟩ := List.map_eq_append_iff.mp hm
  obtain ⟨dm, Pm', rfl, hdm, hPm'⟩ := List.map_eq_cons_iff.mp hRm
  rcases m with _ | k
  · -- one cell
    have e : aWordOf S u ++ a :: aWordOf S u' = aWordOf S v ++ z :: aWordOf S v' := by
      rw [← h0, ← hm]
    have hq : ∀ (x : S.Gen × Bool) (L : List (S.Gen × Bool)), isQ S x.1 = true →
        ∀ p ∈ (x :: L).head?, isQ S p.1 = true := by
      intro x L hx p hp
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      rw [← hp]; exact hx
    obtain ⟨-, e2⟩ := aWordOf_append_inj (hq a _ ha) (hq z _ hz) e
    refine ⟨P₀, [d₀], P₀', by simp [hD0], hP₀, ?_, ?_, ?_⟩
    · rw [hP₀']
      exact (List.cons.inj e2).2
    · intro d hd
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
      subst hd
      exact ⟨by rw [hD0]; simp, hd₀⟩
    · intro d hd
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hd
      subst hd
      refine ⟨by rw [hD0]; simp, ?_⟩
      rw [hd₀]
      exact (List.cons.inj e2).1
  · refine ⟨P₀, d₀ :: (P₀' ++ ((List.range k).map (· + 1)).flatMap Ds ++ Pm ++ [dm]), Pm', ?_,
      hP₀, hPm', ?_, ?_⟩
    · rw [flatMap_range_succ_succ, hD0, hDm]
      simp
    · intro d hd
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
      subst hd
      exact ⟨by rw [hD0]; simp, hd₀⟩
    · intro d hd
      simp only [List.getLast?_cons, List.getLast?_append,
        Option.mem_def, Option.some_or, Option.some.injEq] at hd
      have e : d = dm := by
        rw [← hd]
        cases (P₀' ++ ((List.range k).map (· + 1)).flatMap Ds ++ Pm).getLast? <;> rfl
      subst e
      exact ⟨by rw [hDm]; simp, hdm⟩

end Lists

section Facts

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- What the data of the cells of a θ-band of the step `V → V'` by `θ` give: the cells have two
`θ`-letters of opposite signs and no other `θ`-letters, the first and the last cell are
`(θ, q)`-cells, the last right dart carries the rule `θ` (read from bottom to top), the trimmed
bottom spells `V` and the trimmed top spells `V'`. -/
def BandFacts (m : ℕ) (σ : ℕ → CellSpec S.Gen) (θ : R × Bool)
    (V V' : SMachineEmulation.Word Q Y) : Prop :=
  (∀ i < m + 1, isT S (σ i).tl.1 = true ∧ isT S (σ i).tr.1 = true ∧
    (∀ x ∈ (σ i).B, isT S x.1 = false) ∧ (∀ x ∈ (σ i).T, isT S x.1 = false) ∧
    (σ i).tr.2 = !(σ i).tl.2) ∧
  (∃ r k, (σ 0).rel = thetaQWord S r k) ∧ (∃ r k, (σ m).rel = thetaQWord S r k) ∧
  thetaOf S (invLetter (σ m).tr) = some θ ∧
  Spells S (trimQ S (List.ofFn fun i : Fin (m + 1) => (σ i).T).flatten) V ∧
  Spells S (trimQ S (List.ofFn fun i : Fin (m + 1) => (σ i).B).flatten) V'

end Facts

section Prep

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}

lemma isT_gSpell (V : SMachineEmulation.Word Q Y) :
    ∀ x ∈ gSpell S V, isT S x.1 = false := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y | y, b⟩ := y <;> rfl

lemma isT_decoLetter (ρ : Rule S.toHardware) {x : S.Gen × Bool} (hx : isT S x.1 = false) :
    ∀ y ∈ decoLetter S ρ x, isT S y.1 = false := by
  obtain ⟨g, b⟩ := x
  rcases g with q | a | t
  · intro y hy
    simp only [decoLetter, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · obtain ⟨a, ha⟩ := mem_aWordOf S hy
      rw [ha]; rfl
    · rfl
    · obtain ⟨a, ha⟩ := mem_aWordOf S hy
      rw [ha]; rfl
  · intro y hy
    simp only [decoLetter, List.mem_singleton] at hy
    subst hy; rfl
  · exact absurd hx (by simp [isT])

lemma decoLetter_stLetter (ρ : Rule S.toHardware) (l : Q × Bool) :
    decoLetter S ρ (stLetter S l) =
      aWordOf S (ρ.before l).toWord ++ stLetter S (ρ.move l) :: aWordOf S (ρ.after l).toWord := by
  obtain ⟨q, ε⟩ := l
  rfl

lemma len_pos (V : SMachineEmulation.Word Q Y) : 0 < V.len := by
  unfold SMachineEmulation.Word.len SMachineEmulation.Word.qLen
  omega

/-- **The θ-band of one step**, cut into the four pieces of its contour. -/
theorem exists_prepBand (hrels : mRels S ⊆ P.rels) (θ : R × Bool)
    {V : SMachineEmulation.Word Q Y} (hθ : (S.rl θ).Admits V) :
    ∃ (v : Word S.Gen) (D : Diagram P v) (m : ℕ) (σ : ℕ → CellSpec S.Gen) (c : ℕ → D.Cell)
      (lt rt : ℕ → D.Dart) (Bs Ts : ℕ → List D.Dart) (Lp TN Rp BN : List D.Dart),
      IsStrip D (m + 1) σ c lt rt Bs Ts ∧ BandFacts S m σ θ V ((S.rl θ).apply V) ∧
      m + 1 ≤ max V.len ((S.rl θ).apply V).len ∧ D.area = m + 1 ∧
      D.Rim (Lp ++ TN ++ Rp ++ BN) ∧
      TN.map (fun x => invLetter (D.label x)) =
        trimQ S (List.ofFn fun i : Fin (m + 1) => (σ i).T).flatten ∧
      BN.map (fun x => invLetter (D.label x)) =
        FreeGroup.invRev (trimQ S (List.ofFn fun i : Fin (m + 1) => (σ i).B).flatten) ∧
      (∀ d ∈ TN.head?, d ∈ Ts 0) ∧ (∀ d ∈ TN.getLast?, d ∈ Ts m) ∧
      (∀ d ∈ BN.getLast?, d ∈ Bs 0 ∧ isQ S (D.label d).1 = true) ∧
      (∀ d ∈ BN.head?, d ∈ Bs m ∧ isQ S (D.label d).1 = true) := by
  obtain ⟨r, b⟩ := θ
  -- the plain side and the sign
  obtain ⟨V₀, hV₀, hlen, hTop, hBot⟩ : ∃ V₀ : SMachineEmulation.Word Q Y, (S.rule r).Admits V₀ ∧
      V₀.len ≤ max V.len ((S.rl (r, b)).apply V).len ∧
      (b = true → V₀ = V) ∧ (b = false → V₀ = (S.rl (r, b)).apply V) := by
    cases b
    · refine ⟨(S.rl (r, false)).apply V, ?_, le_max_right _ _, by simp, fun _ => rfl⟩
      have h := hθ.apply
      simp only [SMachine.rl_false, inv_inv] at h
      exact h
    · exact ⟨V, hθ, le_max_left _ _, fun _ => rfl, by simp⟩
  obtain ⟨m, hm⟩ : ∃ m, (gSpell S V₀).length = m + 1 :=
    ⟨(gSpell S V₀).length - 1, by rw [length_gSpell]; have := len_pos V₀; omega⟩
  obtain ⟨M, hM, hdeco⟩ := flatMap_decoLetter_gSpell (S.rule r) V₀
  obtain ⟨v, D, c, lt, rt, Bs, Ts, hS, hR, ha⟩ :=
    exists_band hrels r (!b) hV₀ m hm (stLetter S (V₀.l 0))
  have hσ : ∀ i, bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i =
      bandSpec S r (!b) ((gSpell S V₀).getD i (stLetter S (V₀.l 0))) := fun i => rfl
  -- the first and the last letter of the plain side
  have hL0 : (gSpell S V₀).getD 0 (stLetter S (V₀.l 0)) = stLetter S (V₀.l 0) := by
    have h := (spells_gSpell S V₀).head?
    rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h]
    rfl
  have hLm : (gSpell S V₀).getD m (stLetter S (V₀.l 0)) =
      stLetter S (V₀.l (Fin.last V₀.s)) := by
    have h := (spells_gSpell S V₀).getLast?
    rw [List.getLast?_eq_getElem?, hm, Nat.add_sub_cancel] at h
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  -- the two sides
  have hTw : (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).T).flatten =
      cond (!b) ((gSpell S V₀).flatMap (decoLetter S (S.rule r))) (gSpell S V₀) := by
    simp only [hσ, bandSpec]
    rw [ofFn_getD_eq_map hm _ (fun x => cond (!b) (decoLetter S (S.rule r) x) [x])]
    cases b
    · rfl
    · exact List.flatMap_singleton' _
  have hBw : (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).B).flatten =
      cond (!b) (gSpell S V₀) ((gSpell S V₀).flatMap (decoLetter S (S.rule r))) := by
    simp only [hσ, bandSpec]
    rw [ofFn_getD_eq_map hm _ (fun x => cond (!b) [x] (decoLetter S (S.rule r) x))]
    cases b
    · exact List.flatMap_singleton' _
    · rfl
  have hnoq : ∀ (z : FreeGroup Y), ∀ p ∈ aWord S z, isQ S p.1 = false :=
    fun z p hp => isQ_aWordOf S hp
  have hTs : Spells S (trimQ S (cond (!b) ((gSpell S V₀).flatMap (decoLetter S (S.rule r)))
      (gSpell S V₀))) V := by
    cases b
    · rw [Bool.not_false, Bool.cond_true, hdeco, trimQ_eq_of_spells (hnoq _) (hnoq _) hM]
      have e : (S.rule r).apply V₀ = V := by
        rw [hBot rfl]
        simpa using hθ.inv_apply_apply
      rw [e] at hM
      exact hM
    · rw [Bool.not_true, Bool.cond_false, trimQ_of_spells (spells_gSpell S V₀), hTop rfl]
      exact spells_gSpell S V
  have hBs : Spells S (trimQ S (cond (!b) (gSpell S V₀)
      ((gSpell S V₀).flatMap (decoLetter S (S.rule r))))) ((S.rl (r, b)).apply V) := by
    cases b
    · rw [Bool.not_false, Bool.cond_true, trimQ_of_spells (spells_gSpell S V₀), ← hBot rfl]
      exact spells_gSpell S V₀
    · rw [Bool.not_true, Bool.cond_false, hdeco, trimQ_eq_of_spells (hnoq _) (hnoq _) hM]
      rw [hTop rfl] at hM
      exact hM
  -- the cells at the two ends
  have hends : ∀ l : Q × Bool,
      (∃ u a u', (bandSpec S r (!b) (stLetter S l)).T = aWordOf S u ++ a :: aWordOf S u' ∧
        isQ S a.1 = true) ∧
      (∃ u a u', (bandSpec S r (!b) (stLetter S l)).B = aWordOf S u ++ a :: aWordOf S u' ∧
        isQ S a.1 = true) := by
    intro l
    cases b
    · exact ⟨⟨_, _, _, decoLetter_stLetter _ l, rfl⟩, ⟨[], _, [], rfl, rfl⟩⟩
    · exact ⟨⟨[], _, [], rfl, rfl⟩, ⟨_, _, _, decoLetter_stLetter _ l, rfl⟩⟩
  obtain ⟨⟨u₀, a₀, u₀', hT0, ha₀⟩, ⟨w₀, b₀, w₀', hB0, hb₀⟩⟩ := hends (V₀.l 0)
  obtain ⟨⟨u₁, a₁, u₁', hT1, ha₁⟩, ⟨w₁, b₁, w₁', hB1, hb₁⟩⟩ := hends (V₀.l (Fin.last V₀.s))
  have hTi : ∀ i < m + 1, ((Ts i).reverse).map (fun x => invLetter (D.label x)) =
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).T := by
    intro i hi
    rw [← (hS.shape i hi).top, ← invRev_reverse_map, List.reverse_reverse]
  have hBi : ∀ i < m + 1, (Bs i).map D.label =
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).B :=
    fun i hi => (hS.shape i hi).bot
  obtain ⟨TA, TN, TB, hDt, hTA, hTB, hTNh, hTNl⟩ := exists_trim_split
    (fun x => invLetter (D.label x)) m (fun i => (Ts i).reverse) ha₀ ha₁
    (by rw [hTi 0 (by omega), hσ, hL0, hT0]) (by rw [hTi m (by omega), hσ, hLm, hT1])
  obtain ⟨BA, BN, BB, hDb, hBA, hBB, hBNh, hBNl⟩ := exists_trim_split
    D.label m Bs hb₀ hb₁
    (by rw [hBi 0 (by omega), hσ, hL0, hB0]) (by rw [hBi m (by omega), hσ, hLm, hB1])
  -- the trimmed sides
  have htrim : ∀ {α : Type _} (φ : α → S.Gen × Bool) (A N B : List α) (u v : List (Y × Bool))
      (x z : S.Gen × Bool), A.map φ = aWordOf S u → B.map φ = aWordOf S v → isQ S x.1 = true →
      isQ S z.1 = true → (∀ d ∈ N.head?, φ d = x) → (∀ d ∈ N.getLast?, φ d = z) →
      trimQ S ((A ++ N ++ B).map φ) = N.map φ := by
    intro α φ A N B u v x z hA hB hx hz hh hl
    rw [List.map_append, List.map_append, hA, hB]
    refine trimBy_append (fun p hp => isQ_aWordOf S hp) (fun p hp => isQ_aWordOf S hp) ?_ ?_
    · intro p hp
      rw [List.head?_map] at hp
      obtain ⟨d, hd, rfl⟩ := Option.mem_map.mp hp
      rw [hh d hd]; exact hx
    · intro p hp
      rw [List.getLast?_map] at hp
      obtain ⟨d, hd, rfl⟩ := Option.mem_map.mp hp
      rw [hl d hd]; exact hz
  have hTtrim : TN.map (fun x => invLetter (D.label x)) = trimQ S (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).T).flatten := by
    rw [← map_flatMap_range _ _ _ (m + 1) hTi, hDt]
    exact (htrim _ _ _ _ _ _ _ _ hTA hTB ha₀ ha₁ (fun d hd => (hTNh d hd).2)
      (fun d hd => (hTNl d hd).2)).symm
  have hBtrim : BN.map D.label = trimQ S (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).B).flatten := by
    rw [← map_flatMap_range _ _ _ (m + 1) hBi, hDb]
    exact (htrim _ _ _ _ _ _ _ _ hBA hBB hb₀ hb₁ (fun d hd => (hBNh d hd).2)
      (fun d hd => (hBNl d hd).2)).symm
  -- rotating the contour
  have hrim : stripRim (m + 1) lt rt Bs Ts =
      (lt 0 :: (TA ++ TN ++ TB ++ rt m :: (BB.reverse ++ BN.reverse))) ++ BA.reverse := by
    simp only [stripRim, Nat.add_sub_cancel, hDt, hDb, List.reverse_append, List.cons_append,
      List.append_assoc]
  rw [hrim] at hR
  obtain ⟨v₁, E, f, hRE, haE⟩ := exists_rotate hR
    (lt 0 :: (TA ++ TN ++ TB ++ rt m :: (BB.reverse ++ BN.reverse))).length
  rw [List.rotate_append_length_eq] at hRE
  have hout : ∀ x ∈ BA.reverse ++ lt 0 :: (TA ++ TN ++ TB ++ rt m :: (BB.reverse ++ BN.reverse)),
      x ∉ D.outside := fun x hx => hR.not_mem (by simp only [List.mem_append] at hx ⊢; tauto)
  refine ⟨v₁, E, m, bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)),
    fun i => f.cell (c i), fun i => f.dart (lt i), fun i => f.dart (rt i),
    fun i => (Bs i).map f.dart, fun i => (Ts i).map f.dart,
    (BA.reverse ++ lt 0 :: TA).map f.dart, TN.map f.dart,
    (TB ++ rt m :: BB.reverse).map f.dart, BN.reverse.map f.dart, hS.map f, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the facts about the cells
    refine ⟨fun i hi => ⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨r, _, by rw [hσ, hL0]; rfl⟩,
      ⟨r, _, by rw [hσ, hLm]; rfl⟩, by cases b <;> rfl, by rw [hTw]; exact hTs,
      by rw [hBw]; exact hBs⟩
    · have hx := isT_gSpell V₀ ((gSpell S V₀).getD i (stLetter S (V₀.l 0))) (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      intro y hy
      simp only [hσ, bandSpec] at hy
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] at hy
      · rw [List.mem_singleton.mp hy]; exact hx
      · exact isT_decoLetter _ hx y hy
    · have hx := isT_gSpell V₀ ((gSpell S V₀).getD i (stLetter S (V₀.l 0))) (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      intro y hy
      simp only [hσ, bandSpec] at hy
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] at hy
      · exact isT_decoLetter _ hx y hy
      · rw [List.mem_singleton.mp hy]; exact hx
    · simp [hσ, bandSpec, tLetter]
  · exact (le_of_eq (by rw [← hm, length_gSpell])).trans hlen
  · rw [haE, ha]
  · simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] using hRE
  · rw [List.map_map, ← hTtrim]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [f.label_dart (hout x (by simp [hx]))]
  · have e : FreeGroup.invRev (BN.map D.label) =
        BN.reverse.map (fun x => invLetter (D.label x)) := by
      rw [← invRev_reverse_map, List.reverse_reverse]
    rw [← hBtrim, e, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [f.label_dart (hout x (by simp [List.mem_reverse.mp hx]))]
  · intro d hd
    rw [List.head?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    exact List.mem_map_of_mem (List.mem_reverse.mp (hTNh d' hd').1)
  · intro d hd
    rw [List.getLast?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    exact List.mem_map_of_mem (List.mem_reverse.mp (hTNl d' hd').1)
  · intro d hd
    rw [List.getLast?_map, List.getLast?_reverse] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    refine ⟨List.mem_map_of_mem (hBNh d' hd').1, ?_⟩
    rw [f.label_dart (hout d' (by simp [List.mem_of_mem_head? hd'])), (hBNh d' hd').2]
    exact hb₀
  · intro d hd
    rw [List.head?_map, List.head?_reverse] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    refine ⟨List.mem_map_of_mem (hBNl d' hd').1, ?_⟩
    rw [f.label_dart (hout d' (by simp [List.mem_of_mem_getLast? hd'])), (hBNl d' hd').2]
    exact hb₁

end Prep

end SDiagram

end

end BurnsideDehn
