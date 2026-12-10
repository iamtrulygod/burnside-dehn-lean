/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliReduced

/-!
# q-annuli and a-annuli over `M_Ω(S)`, `G(S)`, `G_Ω(S)` and the disk presentations

W25 (Wagner, arXiv:2509.17841) §7.2 and Lemma 8.3(c),(d), W20 (Wagner, arXiv:2010.05381) §6.2 and
Lemma 8.1(3),(4), after Ol'shanskii (On subgroup distortion in finitely presented groups, 1997,
Lemma 6.1) and Ol'shanskii–Sapir: a dipole-free diagram over any of the presentations of the groups
associated with an S-machine has no q-annuli and no a-annuli.

Over `M(S)` these statements are in `AnnuliQ`, `AnnuliA` and `AnnuliReduced`, where the proofs use
that there are no θ-annuli. Over `M_Ω(S)` there can be θ-annuli (an a-cell surrounded by a ring of
`(θ, a)`-cells; W20 Lemma 8.3, W25 Lemma 9.1), so here the chords are found by walking along θ-bands
(`IsCellCycle.exists_walk`): a θ-band leaving a cycle of cells towards its inner side cannot close
up, cannot reach the contour, and so comes back to the cycle. This needs only that every cell with a
θ-edge is a θ-band cell.

## The presentations

`IsSPres S P`: every relator of `P` is a relator of `M(S)` or has no θ-letters and only positive
q-letters. This covers `M(S)`, `M_Ω(S)` (a-relators have neither), `G(S)`, `G_Ω(S)` (the hub has
positive q-letters) and the disk presentations of `DiskPres` (configurations have positive
q-letters). Under it, the cells with θ-edges are `(θ, q)`- and `(θ, a)`-cells, and the cells of a
q-band are `(θ, q)`-cells.

## Main results

* `Diagram.IsCellCycle.exists_innerSide'`: every cycle of cells has a side free of contour darts
  (no connectivity hypothesis).
* `Diagram.IsCellCycle.exists_walk`: walking along a band into the inner side of a cycle of cells.
* `IsSPres.no_qAnnulus`, `IsSPres.no_aAnnulus`: no q-annuli, no a-annuli in a dipole-free diagram
  over a presentation with `IsSPres S P`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}
  {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}

/-- Every cycle of cells has a side free of contour darts. If the component of the cycle contains
a contour dart, the contour lies on one side; otherwise neither side meets the contour. -/
theorem IsCellCycle.exists_innerSide' (hC : D.IsCellCycle K cell g) :
    ∃ s, ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o) := by
  by_cases hc : ∃ o ∈ D.outside, (dual D.pairing).components o (g ⟨0, hC.pos⟩)
  · obtain ⟨o, hom, hc⟩ := hc
    have hoff : ∀ o' ∈ D.outside, ∀ i, ¬ (dual D.pairing).vertex.SameCycle o' (g i) := by
      intro o' ho' i h
      rw [dual_vertex] at h
      have := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hC.mem i) h.symm
      exact D.not_mem_outside _ _ this ho'
    have hsame : ∀ o' ∈ D.outside, (cut hC.dualPath).components (Sum.inl o) (Sum.inl o') := by
      intro o' ho'
      apply cut_components_of_sameCycle hC.dualPath (hoff o hom)
      rw [dual_vertex]
      exact D.boundary.sameCycle hom ho'
    rcases side_or hC.dualPath hc with h | h
    · refine ⟨false, fun o' ho' h' => ?_⟩
      exact not_side_both hC.dualPath dual_genusZero'
        ((side_iff_of_components _ (hsame o' ho')).mp h) h'
    · refine ⟨true, fun o' ho' h' => ?_⟩
      exact not_side_both hC.dualPath dual_genusZero'
        ((side_iff_of_components _ (hsame o' ho')).mp h) h'
  · refine ⟨false, fun o ho h => hc ⟨o, ho, MapCut.components_of_side hC.dualPath h⟩⟩

/-- **Walking into a cycle of cells.** If every cell with a `Z`-edge is a band cell, the band
leaving the cell `cell a` of a cycle of cells through a `Z`-dart `x₀` on the inner side `s`, off the
cycle, runs through cells on side `s` and comes back to a cell `cell b` of the cycle, through a dart
on side `s` off the cycle. It can neither reach the contour nor close up. -/
theorem IsCellCycle.exists_walk (hC : D.IsCellCycle K cell g) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o)) {Z : Set X}
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    {a : Fin K} {x₀ : D.Dart} (hx₀ : x₀ ∈ D.cellDarts (cell a)) (hZ₀ : D.IsZDart Z x₀)
    (hside : Side hC.dualPath s (Sum.inl x₀)) (hg : ∀ j, g j ≠ x₀)
    (he : ∀ j, D.pairing.edge (g j) ≠ x₀) :
    ∃ (n : ℕ) (cI : Fin n → D.Cell) (yI : Fin (n + 1) → D.Dart) (b : Fin K),
      D.IsBand Z n cI yI ∧ yI 0 = x₀ ∧ (∀ i, CellInsideC hC s (cI i)) ∧
        D.pairing.edge (yI (Fin.last n)) ∈ D.cellDarts (cell b) ∧
        Side hC.dualPath s (Sum.inl (D.pairing.edge (yI (Fin.last n)))) ∧
        (∀ j, g j ≠ D.pairing.edge (yI (Fin.last n))) ∧
        ∀ j, D.pairing.edge (g j) ≠ D.pairing.edge (yI (Fin.last n)) := by
  classical
  let Sx : ℕ → Prop := fun n => ∃ (cI : Fin n → D.Cell) (yI : Fin (n + 1) → D.Dart),
    D.IsBand Z n cI yI ∧ yI 0 = x₀ ∧ (∀ i, CellInsideC hC s (cI i)) ∧
      Side hC.dualPath s (Sum.inl (yI (Fin.last n))) ∧ (∀ j, g j ≠ yI (Fin.last n)) ∧
        ∀ j, D.pairing.edge (g j) ≠ yI (Fin.last n)
  have hbound : ∀ n, Sx n → n ≤ Fintype.card D.Cell := by
    rintro n ⟨cI, yI, hB, -⟩
    simpa using Fintype.card_le_of_injective cI hB.injective
  have hS0 : Sx 0 := ⟨Fin.elim0, fun _ => x₀, ⟨fun _ => hZ₀, fun i => i.elim0,
    fun i => i.elim0⟩, rfl, fun i => i.elim0, hside, hg, he⟩
  set N := Nat.findGreatest Sx (Fintype.card D.Cell)
  have hN : Sx N := Nat.findGreatest_spec (Nat.zero_le _) hS0
  have hmax : ¬ Sx (N + 1) := fun h =>
    (Nat.lt_irrefl N) (Nat.le_findGreatest (hbound _ h) h)
  obtain ⟨cI, yI, hB, hy0, hin, hsl, hgl, hel⟩ := hN
  have hsz : Side hC.dualPath s (Sum.inl (D.pairing.edge (yI (Fin.last N)))) :=
    (side_iff_of_components _ (hC.components_edge hgl hel)).mp hsl
  obtain ⟨c', hc'⟩ := D.exists_cell _ (fun h => hs _ h hsz)
  by_cases hcyc : ∃ b, cell b = c'
  · obtain ⟨b, rfl⟩ := hcyc
    exact ⟨N, cI, yI, b, hB, hy0, hin, hc', hsz,
      fun j h => hel j (by rw [h, D.pairing.edge_edge]),
      fun j h => hgl j (D.pairing.edge.injective h)⟩
  exfalso
  push Not at hcyc
  have hcin : CellInsideC hC s c' := fun x hx =>
    (side_iff_of_components _ (hC.components_of_not_mem hcyc hc' hx)).mp hsz
  have hzZ : D.IsZDart Z (D.pairing.edge (yI (Fin.last N))) := isZDart_edge.mpr (hB.isZ _)
  obtain ⟨y', hst⟩ := (hZ c' _ hc' hzZ).exists_step hc' (hB.isZ _)
  by_cases hband : ∃ j, cI j = c'
  · obtain ⟨j, rfl⟩ := hband
    have hjN := j.isLt
    rcases (hB.step j).only _ hc' hzZ with h | h
    · have hy := D.pairing.edge.injective h
      have e : Fin.last N = Fin.succ (⟨N - 1, by omega⟩ : Fin N) := Fin.ext (by simp; omega)
      have hlast : yI (Fin.last N) ∈ D.cellDarts (cI ⟨N - 1, by omega⟩) := by
        rw [e]
        exact (hB.step _).mem'
      rw [hy] at hlast
      rcases Nat.eq_zero_or_pos j.val with hj | hj
      · have h0 : j.castSucc = 0 := Fin.ext (by simp [hj])
        rw [h0, hy0] at hlast
        have hca := D.cell_eq_of_mem _ _ _ hx₀ hlast
        exact hC.not_cellInside_cell s a (hca ▸ hin _)
      · have e' : j.castSucc = Fin.succ (⟨j.val - 1, by omega⟩ : Fin N) :=
          Fin.ext (by simp; omega)
        have hprev : yI j.castSucc ∈ D.cellDarts (cI ⟨j.val - 1, by omega⟩) := by
          rw [e']
          exact (hB.step _).mem'
        have h1 := congrArg Fin.val (hB.injective (D.cell_eq_of_mem _ _ _ hprev hlast))
        simp only at h1
        omega
    · exact hB.edge_ne _ _ h
  · push Not at hband
    apply hmax
    refine ⟨Fin.snoc (α := fun _ => D.Cell) cI c', Fin.snoc (α := fun _ => D.Dart) yI y',
      hB.snoc hst hband, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (N + 1 + 1)) = Fin.castSucc (0 : Fin (N + 1)) := Fin.ext (by simp)
      rw [h0, Fin.snoc_castSucc]
      exact hy0
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hcin
      | cast i => simpa using hin i
    · simp only [Fin.snoc_last]
      exact hcin _ hst.mem'
    · simp only [Fin.snoc_last]
      exact hC.not_path_of_not_mem hcyc hst.mem'

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen}

/-! ### The presentations -/

variable (S) in
/-- A presentation over the generators of `M(S)` whose relators are relators of `M(S)` or words
without θ-letters and with only positive q-letters: the canonical presentations of `M(S)`,
`M_Ω(S)`, `G(S)`, `G_Ω(S)` and the disk presentations of `G(S)`, `G_Ω(S)`. -/
def IsSPres (P : Presentation S.Gen) : Prop :=
  ∀ r ∈ P.rels, r ∈ mRels S ∨ (NoneOf (isT S) r ∧ ∀ p ∈ r, isQ S p.1 = true → p.2 = true)

/-- A presentation whose relators are relators of `M_Ω(S)` or words without θ-letters and with only
positive q-letters satisfies `IsSPres`. -/
lemma isSPres_of_forall {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
    (h : ∀ r ∈ P.rels, r ∈ mΩRels S Ω ∨
      (NoneOf (isT S) r ∧ ∀ p ∈ r, isQ S p.1 = true → p.2 = true)) : IsSPres S P := by
  intro r hr
  rcases h r hr with (h1 | ⟨x, -, rfl⟩) | h2
  · exact Or.inl h1
  · exact Or.inr ⟨omegaWord_noneOf_t S x, fun p hp hq =>
      absurd hq (by rw [omegaWord_noneOf_q S x p hp]; simp)⟩
  · exact Or.inr h2

/-- Presentations with the relators of `M(S)` or `M_Ω(S)`. -/
lemma isSPres_of_subset {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
    (h : P.rels ⊆ mΩRels S Ω) : IsSPres S P :=
  isSPres_of_forall (Ω := Ω) fun _ hr => Or.inl (h hr)

lemma isSPres_mPres : IsSPres S (mPres S) := isSPres_of_subset (mRels_subset ∅)

lemma isSPres_mΩPres (Ω : Set (FreeGroup Y)) : IsSPres S (mΩPres S Ω) :=
  isSPres_of_subset (mΩRels_subset Ω)

omit [DecidableEq Y] in
/-- The q-letters of the hub are positive. -/
lemma hubWord_q_pos (S : RecSMachine Q Y R) : ∀ p ∈ hubWord S, p.2 = true := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  rfl

lemma isSPres_gΩPres (S : RecSMachine Q Y R) (Ω : Set (FreeGroup Y)) :
    IsSPres S.toSMachine (gΩPres S Ω) :=
  isSPres_of_forall (Ω := Ω) fun r hr => by
    rcases hr with h | h
    · exact Or.inl h
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact Or.inr ⟨hubWord_noneOf_t S, fun p hp _ => hubWord_q_pos S p hp⟩

lemma isSPres_gPres (S : RecSMachine Q Y R) : IsSPres S.toSMachine (gPres S) :=
  isSPres_of_forall (Ω := ∅) fun r hr => by
    rcases hr with h | h
    · exact Or.inl (Or.inl h)
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact Or.inr ⟨hubWord_noneOf_t S, fun p hp _ => hubWord_q_pos S p hp⟩

variable {P : Presentation S.Gen} {D : Diagram P w}

/-- A relator of `M(S)` is a `(θ, q)`- or a `(θ, a)`-relator. -/
lemma relator_cases_of_mem_mRels {c : D.Cell} (h : D.relator c ∈ mRels S) :
    IsTQCell D c ∨ IsTACell D c := by
  rcases h with ⟨⟨r, i⟩, h⟩ | ⟨r, i, a, ha, h⟩
  · exact Or.inl ⟨r, i, h.symm⟩
  · exact Or.inr ⟨r, i, a, ha, h⟩

/-- A cell with a θ-edge has a relator of `M(S)`. -/
lemma IsSPres.mem_mRels_of_t (hP : IsSPres S P) {c : D.Cell} {x : D.Dart}
    (hx : x ∈ D.cellDarts c) (ht : D.IsZDart (tLetters S) x) : D.relator c ∈ mRels S := by
  rcases hP _ (D.relator_mem c) with h | ⟨h, -⟩
  · exact h
  · exact absurd ht (not_isZDart_of_noneOf h hx)

/-- A q-band cell has a relator of `M(S)`: the q-letters of the other relators all have the same
sign. -/
lemma IsSPres.mem_mRels_of_isBandCell_q (hP : IsSPres S P) {c : D.Cell}
    (hc : D.IsBandCell (qLetters S) c) : D.relator c ∈ mRels S := by
  rcases hP _ (D.relator_mem c) with h | ⟨-, hpos⟩
  · exact h
  · exfalso
    obtain ⟨u, hu, v, hv, -, hZu, hZv, hs, -⟩ := hc
    have key : ∀ z ∈ D.cellDarts c, D.IsZDart (qLetters S) z → (D.label z).2 = D.inverted c := by
      intro z hz hZ
      have hm : D.label z ∈ signedWord (D.relator c) (!D.inverted c) := by
        rw [← D.cellDarts_label c]
        exact List.mem_map_of_mem hz
      change isQ S (D.label z).1 = true at hZ
      cases hinv : D.inverted c
      · rw [hinv] at hm
        simp only [Bool.not_false, signedWord_true, FreeGroup.invRev, List.mem_reverse,
          List.mem_map] at hm
        obtain ⟨p, hp, hpz⟩ := hm
        rw [← hpz] at hZ ⊢
        simp [hpos p hp hZ]
      · rw [hinv] at hm
        simp only [Bool.not_true, signedWord_false] at hm
        exact hpos _ hm hZ
    exact hs ((key u hu hZu).trans (key v hv hZv).symm)

/-- Every cell with a θ-edge is a θ-band cell. -/
theorem IsSPres.forall_isBandCell_t (hP : IsSPres S P) :
    ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart (tLetters S) x → D.IsBandCell (tLetters S) c :=
  fun _ _ hx ht => isBandCell_of_twoOf (mRels_twoOf_t S (hP.mem_mRels_of_t hx ht))

/-- The cells of q-bands are `(θ, q)`-cells. -/
lemma IsSPres.isTQCell_of_isBandCell_q (hP : IsSPres S P) {c : D.Cell}
    (hc : D.IsBandCell (qLetters S) c) : IsTQCell D c := by
  rcases relator_cases_of_mem_mRels (hP.mem_mRels_of_isBandCell_q hc) with h | ⟨r, i, a, -, h⟩
  · exact h
  · exfalso
    obtain ⟨u, hu, -, -, -, hZu, -⟩ := hc
    exact not_isZDart_of_noneOf (h ▸ thetaAWord_noneOf_q S r i a) hu hZu

/-- The two θ-letters of a cell belong to the same rule. -/
lemma IsSPres.ruleOf_eq_of_mem (hP : IsSPres S P) {c : D.Cell} {x x' : D.Dart}
    (hx : x ∈ D.cellDarts c) (hx' : x' ∈ D.cellDarts c) (ht : D.IsZDart (tLetters S) x)
    (ht' : D.IsZDart (tLetters S) x') :
    ruleOf S (D.label x).1 = ruleOf S (D.label x').1 := by
  rcases relator_cases_of_mem_mRels (hP.mem_mRels_of_t hx ht) with ⟨r, i, h⟩ | ⟨r, i, a, -, h⟩
  · rw [ruleOf_of_relator_eq_thetaQWord h hx ht, ruleOf_of_relator_eq_thetaQWord h hx' ht']
  · rw [ruleOf_of_relator_eq_thetaAWord h hx ht, ruleOf_of_relator_eq_thetaAWord h hx' ht']

section MBands

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- All the θ-edges of a θ-band belong to the same rule. -/
theorem IsSPres.rule_eq (hP : IsSPres S P) (hB : IsTBand D m cell y) (i : Fin (m + 1)) :
    ruleOf S (D.label (y i)).1 = ruleOf S (D.label (y 0)).1 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have hs := hB.step i
    have h := hP.ruleOf_eq_of_mem hs.mem' hs.mem hs.isZ' (isZDart_edge.mpr hs.isZ)
    rw [h, D.paired]
    rfl

/-! ### Sides of q-bands and a-bands -/

/-- Each side of a cell of a q-band carries exactly one θ-letter. -/
lemma IsSPres.qBand_oneOf_t (hP : IsSPres S P) (hB : IsQBand D m cell y) (s : Bool) (i : Fin m) :
    OneOf (isT S) ((sideArc D cell y s i).map D.label) := by
  have hB' : D.IsBand {x | isQ S x = true} m cell y := hB
  obtain ⟨r, k, hrk⟩ := hP.isTQCell_of_isBandCell_q (hB.step i).isBandCell
  have hsplit : Split (isQ S) (D.relator (cell i)) (qLetter S ((S.rule r).src k) true)
      (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹)
      (qLetter S ((S.rule r).tgt k) false)
      (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
    rw [hrk]
    exact split_thetaQWord_q S r k
  exact hB'.oneOf_sideArc i hsplit (oneOf_t_split_thetaQWord₁ r k)
    (oneOf_t_split_thetaQWord₂ r k) s

/-- **Neighbouring cells of a q-band** cannot carry, on the same side, θ-edges of the same rule and
of opposite signs, in a dipole-free diagram. Here the band enters `cell j` from `cell i`. -/
theorem IsSPres.not_adjacent_q (hP : IsSPres S P) (hD : D.DipoleFree) (hB : IsQBand D m cell y)
    {s : Bool} {i j : Fin m} (hij : i ≠ j) (hxb : D.pairing.edge (y i.succ) ∈ D.cellDarts (cell j))
    {d₀ d₁ : D.Dart} (h₀ : d₀ ∈ sideArc D cell y s i) (ht₀ : isT S (D.label d₀).1 = true)
    (h₁ : d₁ ∈ sideArc D cell y s j) (ht₁ : isT S (D.label d₁).1 = true)
    (hrule : ruleOf S (D.label d₀).1 = ruleOf S (D.label d₁).1)
    (hsign : (D.label d₀).2 ≠ (D.label d₁).2) : False := by
  have hB' : D.IsBand {x | isQ S x = true} m cell y := hB
  have hab : cell i ≠ cell j := fun h => hij (hB.injective h)
  set x := y i.succ with hx
  have hxa : x ∈ D.cellDarts (cell i) := (hB.step i).mem'
  have hxq : D.IsZDart (qLetters S) x := hB.isZ _
  obtain ⟨r, k, hrk⟩ := hP.isTQCell_of_isBandCell_q (hB.step i).isBandCell
  obtain ⟨r', k', hrk'⟩ := hP.isTQCell_of_isBandCell_q (hB.step j).isBandCell
  have hkk : k = k' := by
    have h1 := partOf_of_relator_eq_thetaQWord hrk hxa hxq
    have h2 := partOf_of_relator_eq_thetaQWord hrk' hxb (isZDart_edge.mpr hxq)
    rw [D.paired] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have hrr : r = r' := by
    have h1 := ruleOf_of_relator_eq_thetaQWord hrk (hB.mem_sideArc h₀).1 ht₀
    have h2 := ruleOf_of_relator_eq_thetaQWord hrk' (hB.mem_sideArc h₁).1 ht₁
    rw [h1, h2] at hrule
    exact Option.some.inj hrule
  subst hkk hrr
  have hrel : D.relator (cell i) = D.relator (cell j) := hrk.trans hrk'.symm
  have hsplit : Split (isQ S) (D.relator (cell i)) (qLetter S ((S.rule r).src k) true)
      (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹)
      (qLetter S ((S.rule r).tgt k) false)
      (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
    rw [hrk]
    exact split_thetaQWord_q S r k
  by_cases hinv : D.inverted (cell i) = D.inverted (cell j)
  · obtain ⟨z₁, P₁, z₂, P₂, hs, hz⟩ := hsplit.signedWord (by simp [qLetter]) (!D.inverted (cell i))
    have heq := hB'.sideArc_label_eq hs hz hrel hinv s
    have h1 : D.label d₀ ∈ (sideArc D cell y s i).map D.label := List.mem_map_of_mem h₀
    have h2 : D.label d₁ ∈ (sideArc D cell y s i).map D.label := by
      rw [heq]
      exact List.mem_map_of_mem h₁
    exact hsign (congrArg Prod.snd ((hP.qBand_oneOf_t hB s i).eq h1 h2 ht₀ ht₁))
  · have htwo : TwoOf (isQ S) (signedWord (D.relator (cell i)) (!D.inverted (cell i))) := by
      rw [hrk]
      exact (thetaQWord_twoOf_q S r k).signedWord _
    exact hD (cell i) (cell j) x (isDipole_of_relator_eq hab hxa hxb hrel hinv
      (fun z hz hl => eq_of_label_eq_of_twoOf htwo hxa hz hxq hl))

/-! ### a-bands over any presentation -/

/-- The cells of an a-band of the letter `a` are `(θ, a)`-cells of the letter `a`. -/
lemma IsABand.relator_eq' {a : Y} (hB : IsABand D a m cell y) (i : Fin m) :
    ∃ r k, a ∈ (S.rule r).dom ∩ S.Ys k ∧ D.relator (cell i) = thetaAWord S r k a := by
  obtain ⟨r, k, a', ha', hrk⟩ := hB.2 i
  have hxa : (D.label (y i.succ)).1 = aGen S a := (mem_aLetters S).mp (hB.1.isZ _)
  have h1 := gen_of_relator_eq_thetaAWord hrk (hB.1.step i).mem' (not_isZDart_a_t (hB.1.isZ _))
  rw [hxa] at h1
  obtain rfl := aGen_injective S h1
  exact ⟨r, k, ha', hrk⟩

/-- Each side of a cell of an a-band over any presentation carries exactly one θ-letter. -/
lemma IsABand.oneOf_t' {a : Y} (hB : IsABand D a m cell y) (s : Bool) (i : Fin m) :
    OneOf (isT S) ((sideArc D cell y s i).map D.label) := by
  have hB' : D.IsBand {x | isLetter S a x = true} m cell y := hB.1
  obtain ⟨r, k, -, hrk⟩ := hB.relator_eq' i
  have hsplit : Split (isLetter S a) (D.relator (cell i)) (aLetter S a true)
      [tLetter S r k false] (aLetter S a false) [tLetter S r k true] := by
    rw [hrk]
    exact split_thetaAWord_a S r k a
  exact hB'.oneOf_sideArc i hsplit ⟨tLetter S r k false, by simp [tLetter, isT]⟩
    ⟨tLetter S r k true, by simp [tLetter, isT]⟩ s

/-- **Neighbouring cells of an a-band** cannot carry, on the same side, θ-edges of the same rule
and of opposite signs, in a dipole-free diagram over any presentation. Here the band enters
`cell j` from `cell i`. -/
theorem not_adjacent_a' (hD : D.DipoleFree) {a : Y} (hB : IsABand D a m cell y) {s : Bool}
    {i j : Fin m} (hij : i ≠ j) (hx : D.pairing.edge (y i.succ) ∈ D.cellDarts (cell j))
    {d₀ d₁ : D.Dart} (h₀ : d₀ ∈ sideArc D cell y s i) (ht₀ : isT S (D.label d₀).1 = true)
    (h₁ : d₁ ∈ sideArc D cell y s j) (ht₁ : isT S (D.label d₁).1 = true)
    (hrule : ruleOf S (D.label d₀).1 = ruleOf S (D.label d₁).1)
    (hsign : (D.label d₀).2 ≠ (D.label d₁).2) : False := by
  have hB' : D.IsBand {x | isLetter S a x = true} m cell y := hB.1
  have hab : cell i ≠ cell j := fun h => hij (hB.1.injective h)
  have hxa : y i.succ ∈ D.cellDarts (cell i) := (hB.1.step i).mem'
  have hxq : D.IsZDart (aLetters S a) (y i.succ) := hB.1.isZ _
  obtain ⟨r, k, hak, hrk⟩ := hB.relator_eq' i
  obtain ⟨r', k', hak', hrk'⟩ := hB.relator_eq' j
  have hkk : k = k' := by
    have h1 : S.sec a = k := hak.2
    have h2 : S.sec a = k' := hak'.2
    exact h1.symm.trans h2
  have hrr : r = r' := by
    have h1 := ruleOf_of_relator_eq_thetaAWord hrk (hB.1.mem_sideArc h₀).1 ht₀
    have h2 := ruleOf_of_relator_eq_thetaAWord hrk' (hB.1.mem_sideArc h₁).1 ht₁
    rw [h1, h2] at hrule
    exact Option.some.inj hrule
  subst hkk hrr
  have hrel : D.relator (cell i) = D.relator (cell j) := hrk.trans hrk'.symm
  have hsplit : Split (isLetter S a) (D.relator (cell i)) (aLetter S a true)
      [tLetter S r k false] (aLetter S a false) [tLetter S r k true] := by
    rw [hrk]
    exact split_thetaAWord_a S r k a
  by_cases hinv : D.inverted (cell i) = D.inverted (cell j)
  · obtain ⟨z₁, P₁, z₂, P₂, hs, hz⟩ :=
      hsplit.signedWord (by simp [aLetter]) (!D.inverted (cell i))
    have heq := hB'.sideArc_label_eq hs hz hrel hinv s
    have h1 : D.label d₀ ∈ (sideArc D cell y s i).map D.label := List.mem_map_of_mem h₀
    have h2 : D.label d₁ ∈ (sideArc D cell y s i).map D.label := by
      rw [heq]
      exact List.mem_map_of_mem h₁
    exact hsign (congrArg Prod.snd ((IsABand.oneOf_t' hB s i).eq h1 h2 ht₀ ht₁))
  · have htwo : TwoOf (isLetter S a)
        (signedWord (D.relator (cell i)) (!D.inverted (cell i))) := by
      rw [hrk]
      exact (thetaAWord_twoOf_a S r k a).signedWord _
    exact hD (cell i) (cell j) (y i.succ) (isDipole_of_relator_eq hab hxa hx hrel hinv
      (fun z hz hl => eq_of_label_eq_of_twoOf htwo hxa hz hxq hl))

end MBands

/-! ### Chords of a cycle of cells -/

section Fin

variable {α : Type*} {n : ℕ}

lemma snoc_cons_zero (a b : α) (f : Fin n → α) :
    (Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) a f) b : Fin (n + 2) → α) 0 = a := by
  have e : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := Fin.ext (by simp)
  rw [e, Fin.snoc_castSucc, Fin.cons_zero]

lemma snoc_cons_mid (a b : α) (f : Fin n → α) {p : ℕ} (hp : p < n) (h : p + 1 < n + 2) :
    (Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) a f) b : Fin (n + 2) → α)
      ⟨p + 1, h⟩ = f ⟨p, hp⟩ := by
  have e : (⟨p + 1, h⟩ : Fin (n + 2)) = Fin.castSucc (Fin.succ (⟨p, hp⟩ : Fin n)) :=
    Fin.ext (by simp)
  rw [e, Fin.snoc_castSucc, Fin.cons_succ]

lemma snoc_cons_last (a b : α) (f : Fin n → α) :
    (Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) a f) b : Fin (n + 2) → α)
      (Fin.last (n + 1)) = b :=
  Fin.snoc_last _ _

lemma snoc_cons_succ_last (a b : α) (f : Fin (n + 1) → α) (h : n + 1 < n + 3) :
    (Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) a f) b : Fin (n + 3) → α)
      ⟨n + 1, h⟩ = f (Fin.last n) := by
  have e : (⟨n + 1, h⟩ : Fin (n + 3)) = Fin.castSucc (Fin.succ (Fin.last n)) :=
    Fin.ext (by simp)
  rw [e, Fin.snoc_castSucc, Fin.cons_succ]

lemma snoc_cons_one (a b : α) (f : Fin (n + 1) → α) (h : 1 < n + 3) :
    (Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) a f) b : Fin (n + 3) → α)
      ⟨1, h⟩ = f 0 := by
  have e : (⟨1, h⟩ : Fin (n + 3)) = Fin.castSucc (Fin.succ (0 : Fin (n + 1))) :=
    Fin.ext (by simp)
  rw [e, Fin.snoc_castSucc, Fin.cons_succ]

end Fin

variable {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}

/-- A chord of a cycle of cells: a θ-band from the θ-edge `d a` of `cell a` to the θ-edge `d b` of
`cell b`, through cells on side `s` of the cycle (as `IsChordC`, for any presentation). -/
def IsChordS (hC : D.IsCellCycle K cell g) (s : Bool) (d : Fin K → D.Dart) (a b : Fin K) :
    Prop :=
  ∃ (n : ℕ) (cT : Fin (n + 2) → D.Cell) (yT : Fin (n + 3) → D.Dart),
    IsTBand D (n + 2) cT yT ∧ cT 0 = cell a ∧ cT (Fin.last _) = cell b ∧
      yT ⟨1, by omega⟩ = d a ∧ D.pairing.edge (yT ⟨n + 1, by omega⟩) = d b ∧
        ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → CellInsideC hC s (cT ⟨p, hp⟩)

section ChordS

variable {hC : D.IsCellCycle K cell g} {s : Bool} {d : Fin K → D.Dart} {a b : Fin K}

omit [DecidableEq Y] in
lemma IsChordS.ne (h : IsChordS hC s d a b) : a ≠ b := by
  rintro rfl
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  exact hT.edge_ne _ _ (h2.trans h1.symm)

lemma IsChordS.rule (hP : IsSPres S P) (h : IsChordS hC s d a b) :
    ruleOf S (D.label (d a)).1 = ruleOf S (D.label (d b)).1 := by
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  rw [← h1, ← h2, D.paired]
  exact (hP.rule_eq hT _).trans (hP.rule_eq hT _).symm

omit [DecidableEq Y] in
lemma IsChordS.sign (h : IsChordS hC s d a b) : (D.label (d a)).2 ≠ (D.label (d b)).2 := by
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  rw [← h1, ← h2, sign_edge, hT.sign_eq ⟨1, by omega⟩, hT.sign_eq ⟨n + 1, by omega⟩]
  cases (D.label (yT 0)).2 <;> simp

end ChordS

/-- **Chords exist**, without any hypothesis on θ-annuli. If the inner sides of the cells of a
cycle carry no θ-edges other than the darts `d i` of the cells `i` satisfying `good`, the θ-band
through `d a` comes back to the cycle at some `d b` (`IsCellCycle.exists_walk`). -/
theorem exists_chordS (hP : IsSPres S P) (hC : D.IsCellCycle K cell g) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o)) {d : Fin K → D.Dart}
    {good : Fin K → Prop}
    (hbad : ∀ i, ∀ x ∈ cycleArc D cell g s i, isT S (D.label x).1 = true → good i ∧ x = d i)
    {a : Fin K} (hda : d a ∈ cycleArc D cell g s a) (hta : isT S (D.label (d a)).1 = true) :
    ∃ b, good b ∧ IsChordS hC s d a b := by
  have hZt := hP.forall_isBandCell_t (D := D)
  have hdt : D.IsZDart (tLetters S) (d a) := hta
  obtain ⟨hdm, hdu, hdv⟩ := hC.mem_cycleArc hda
  obtain ⟨hdg, hde⟩ := hC.not_path hdm hdu hdv
  obtain ⟨n, cI, yI, b, hB, hy0, hin, hb, hsb, hgb, heb⟩ :=
    hC.exists_walk hs hZt hdm hdt (hC.side_cycleArc s a hda) hdg hde
  have hzZ : D.IsZDart (tLetters S) (D.pairing.edge (yI (Fin.last n))) :=
    isZDart_edge.mpr (hB.isZ _)
  have hzu : D.pairing.edge (yI (Fin.last n)) ≠ inDart D g b := fun h => heb _ h.symm
  have hzv : D.pairing.edge (yI (Fin.last n)) ≠ g b := fun h => hgb _ h.symm
  obtain ⟨hgood, hzd⟩ := hbad b _ (hC.mem_cycleArc_of_side hb hzu hzv hsb) hzZ
  have hba : b ≠ a := by
    rintro rfl
    exact hB.edge_ne _ _ (hzd.trans hy0.symm)
  obtain ⟨y₀, hst₀⟩ := (hZt _ _ hdm hdt).exists_step_left hdm hdt
  have hcons : IsTBand D (n + 1) (Fin.cons (α := fun _ => D.Cell) (cell a) cI)
      (Fin.cons (α := fun _ => D.Dart) y₀ yI) :=
    hB.cons (by rw [hy0]; exact hst₀) (fun i h => hC.not_cellInside_cell s a (h ▸ hin i))
  obtain ⟨y', hst'⟩ := (hZt _ _ hb hzZ).exists_step hb (hB.isZ _)
  have hlast : (Fin.cons (α := fun _ => D.Dart) y₀ yI : Fin (n + 2) → D.Dart) (Fin.last (n + 1)) =
      yI (Fin.last n) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hc : ∀ i, (Fin.cons (α := fun _ => D.Cell) (cell a) cI : Fin (n + 1) → D.Cell) i ≠
      cell b := by
    intro i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact fun h => hba (hC.injective h).symm
    | succ i => rw [Fin.cons_succ]; exact fun h => hC.not_cellInside_cell s b (h ▸ hin i)
  have hsnoc := hcons.snoc (by rw [hlast]; exact hst') hc
  refine ⟨b, hgood, n, _, _, hsnoc, snoc_cons_zero _ _ _, snoc_cons_last _ _ _, ?_, ?_, ?_⟩
  · rw [snoc_cons_one]
    exact hy0
  · rw [snoc_cons_succ_last]
    exact hzd
  · intro p hp hp0 hp1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [snoc_cons_mid _ _ _ (by omega)]
    exact hin _

omit [DecidableEq Y] in
/-- **Chords do not cross.** If a chord joins `a` and `a + L` along a path of the cycle without
θ-edges, the chord starting at `a + i`, `0 < i < L`, ends at some `a + j` with `0 < j < L`. -/
theorem IsChordS.inside (hC : D.IsCellCycle K cell g) {s : Bool} {d : Fin K → D.Dart}
    (hdall : ∀ j, d j ∈ D.cellDarts (cell j)) {a : Fin K} {L : ℕ} (hL : 1 ≤ L) (hLK : L < K)
    (hq : ∀ i < L, ¬ D.IsZDart (tLetters S) (g ((finRotate K ^ i) a)))
    (hab : IsChordS hC s d a ((finRotate K ^ L) a))
    (hdL : d ((finRotate K ^ L) a) ∈ cycleArc D cell g s ((finRotate K ^ L) a))
    {i : ℕ} (hi : 0 < i) (hiL : i < L)
    (hdi : d ((finRotate K ^ i) a) ∈ cycleArc D cell g s ((finRotate K ^ i) a))
    {e : Fin K} (hce : IsChordS hC s d ((finRotate K ^ i) a) e) :
    ∃ j, 0 < j ∧ j < L ∧ e = (finRotate K ^ j) a := by
  obtain ⟨n, cT, yT, hT, hT0, hTl, hT1, hTn, hTmid⟩ := hab
  obtain ⟨n', cT', yT', hT', -, -, hT'1, hT'n, hT'mid⟩ := hce
  have hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, cT ⟨p, hp⟩ ≠ cell j :=
    fun p hp h1 h2 j he => hC.not_cellInside_cell s j (he ▸ hTmid p hp h1 h2)
  have hB := pathBigon_isCellCycle (Z := tLetters S)
    (f := fun j => cell ((finRotate K ^ j) a)) (gf := fun j => g ((finRotate K ^ j) a)) hL
    (fun j _ => hC.mem _) (fun j _ => hC.edge_mem_pow a j)
    (fun i j hi hj h => finRotate_pow_injOn a (by omega) (by omega) (hC.injective h))
    (fun i j _ _ => hC.edge_ne _ _) hq hT
    (by rw [pow_zero, Perm.one_apply]; exact hT0) hTl
    (fun p hp h1 h2 j _ => hmid p hp h1 h2 _)
  set gB := pathBigonDart D (fun j => g ((finRotate K ^ j) a)) L yT with hgB
  set cellB := pathBigonCell D (fun j => cell ((finRotate K ^ j) a)) L cT with hcellB
  set b := (finRotate K ^ L) a with hb
  -- the cells of the cycle at index `L` and beyond
  have hcellL : cellB ⟨L, by omega⟩ = cell b := by
    rw [hcellB, pathBigonCell_of_ge _ (by simp), show L + n + 1 - L = n + 1 by omega,
      bandCellN_eq _ (by omega)]
    exact hTl
  have hgL : gB ⟨L, by omega⟩ = d b := by
    rw [hgB, pathBigonDart_of_ge _ (by simp), show L + n + 1 - L = n + 1 by omega,
      bandDartN_eq _ (by omega)]
    exact hTn
  have hgLast : D.pairing.edge (gB ⟨L + n, by omega⟩) = d a := by
    rw [hgB, pathBigonDart_of_ge _ (by simp), show L + n + 1 - (L + n) = 1 by omega,
      bandDartN_eq _ (by omega), D.pairing.edge_edge]
    exact hT1
  have hinL : inDart D gB ⟨L, by omega⟩ = inDart D g b := by
    have h1 : inDart D gB ⟨L, by omega⟩ = D.pairing.edge (g ((finRotate K ^ (L - 1)) a)) :=
      pathBigon_inDart _ (by simp only; omega) (by simp only; omega)
    rw [h1, hb, inDart_pow a hL]
  -- the cells of the cycle are cells of `C` or middle cells of the chord
  have hcell_cases : ∀ t : Fin (L + n + 1), (∃ j, cellB t = cell j) ∨
      ∃ q : ℕ, ∃ hq : q < n + 2, 0 < q ∧ q < n + 1 ∧ cellB t = cT ⟨q, hq⟩ ∧
        t.val = L + n + 1 - q := by
    intro t
    by_cases ht : t.val < L
    · exact Or.inl ⟨_, pathBigonCell_of_lt t ht⟩
    · by_cases ht' : t.val = L
      · left
        refine ⟨b, ?_⟩
        rw [← hcellL]
        exact congrArg cellB (Fin.ext ht')
      · right
        refine ⟨L + n + 1 - t.val, by omega, by omega, by omega, ?_, by omega⟩
        rw [hcellB, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
  -- **Step A**: the θ-edge `d (a + i)` is on side `s` of the cycle
  set c := (finRotate K ^ i) a with hc
  have hdC : d c ∈ cycleArc D cellB gB s ⟨i, by omega⟩ := by
    rw [hcellB, hgB, pathBigon_cycleArc _ hi hiL s]
    have h := hdi
    rw [cycleArc_pow a hi s] at h
    exact h
  -- **Step B**: the cells of `C` beyond `a + L` lie on side `!s`
  have hoffA : ∀ j, L < j → j < K → ∀ t, cellB t ≠ cell ((finRotate K ^ j) a) := by
    intro j hj hjm t ht
    rcases hcell_cases t with ⟨j', hj'⟩ | ⟨q, hq, hq0, hq1, hq', -⟩
    · by_cases htL : t.val < L
      · rw [hcellB, pathBigonCell_of_lt t htL] at ht
        have := finRotate_pow_injOn a (by omega) hjm (hC.injective ht)
        omega
      · by_cases htL' : t.val = L
        · have h1 : cellB t = cellB ⟨L, by omega⟩ := congrArg cellB (Fin.ext htL')
          rw [h1, hcellL, hb] at ht
          have := finRotate_pow_injOn a hLK hjm (hC.injective ht)
          omega
        · rw [hcellB, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)] at ht
          exact hmid _ _ (by omega) (by omega) _ ht
    · rw [hq'] at ht
      exact hmid _ _ hq0 hq1 _ ht
  have hcorner : g b ∈ cycleArc D cellB gB (!s) ⟨L, by omega⟩ := by
    have hn := (D.cellDarts_isBoundary (cell b)).nodup
    have hu := hC.mem_inDart b
    have hv := hC.mem b
    have huv : inDart D g b ≠ g b := hC.edge_ne _ _
    cases s
    · have hdL' : d b ∈ arc (D.cellDarts (cell b)) (inDart D g b) (g b) := hdL
      have h := (arc_cyclic hn hu hv huv hdL').1
      simp only [Bool.not_false, cycleArc_true]
      rw [hcellL, hgL, hinL]
      exact h
    · have hdL' : d b ∈ arc (D.cellDarts (cell b)) (g b) (inDart D g b) := hdL
      have h := (arc_cyclic hn hv hu huv.symm hdL').2
      simp only [Bool.not_true, cycleArc_false]
      rw [hcellL, hgL, hinL]
      exact h
  have hbeyond : ∀ t j, j = L + 1 + t → j < K →
      ∀ x ∈ D.cellDarts (cell ((finRotate K ^ j) a)), Side hB.dualPath (!s) (Sum.inl x) := by
    intro t
    induction t with
    | zero =>
      intro j hj hjm x hx
      subst hj
      obtain ⟨h1, h2, h3⟩ := hB.mem_cycleArc hcorner
      obtain ⟨hg, he⟩ := hB.not_path h1 h2 h3
      have hs1 := hB.side_cycleArc (!s) _ hcorner
      have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
      have hm := hC.edge_mem_pow a L
      exact (side_iff_of_components _
        (hB.components_of_not_mem (hoffA _ (by omega) hjm) hm hx)).mp hs2
    | succ t ih =>
      intro j hj hjm x hx
      subst hj
      have hm' := hC.mem ((finRotate K ^ (L + 1 + t)) a)
      have hs1 := ih _ rfl (by omega) _ hm'
      obtain ⟨hg, he⟩ := hB.not_path_of_not_mem (hoffA _ (by omega) (by omega)) hm'
      have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
      have hm := hC.edge_mem_pow a (L + 1 + t)
      rw [show L + 1 + t + 1 = L + 1 + (t + 1) by omega] at hm
      exact (side_iff_of_components _
        (hB.components_of_not_mem (hoffA _ (by omega) hjm) hm hx)).mp hs2
  -- **Step C**: the chord from `a + i` stays on side `s`
  have hwalk : ∀ p, 1 ≤ p → ∀ hp : p ≤ n' + 1,
      Side hB.dualPath s (Sum.inl (yT' ⟨p, by omega⟩)) ∧
        (∀ j, gB j ≠ yT' ⟨p, by omega⟩) ∧ ∀ j, D.pairing.edge (gB j) ≠ yT' ⟨p, by omega⟩ := by
    intro p hp1
    induction p with
    | zero => omega
    | succ p ih =>
      intro hp
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        have h1 : yT' ⟨0 + 1, by omega⟩ = d c := hT'1
        rw [h1]
        obtain ⟨h2, h3, h4⟩ := hB.mem_cycleArc hdC
        exact ⟨hB.side_cycleArc s _ hdC, hB.not_path h2 h3 h4⟩
      · obtain ⟨hs1, hg, he⟩ := ih hp0 (by omega)
        have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
        have hst := hT'.step ⟨p, by omega⟩
        have hin := hT'mid p (by omega) hp0 (by omega)
        have hem : D.pairing.edge (yT' ⟨p, by omega⟩) ∈ D.cellDarts (cT' ⟨p, by omega⟩) := hst.mem
        have hoff : ∀ t, cellB t ≠ cT' ⟨p, by omega⟩ := by
          intro t ht
          rcases hcell_cases t with ⟨j', hj'⟩ | ⟨q, hq, hq0, hq1, hq', htq⟩
          · rw [hj'] at ht
            exact hC.not_cellInside_cell s j' (ht ▸ hin)
          · rw [hq'] at ht
            have hstq := hT.step ⟨q, hq⟩
            rw [ht] at hstq
            rcases hstq.only _ hem (isZDart_edge.mpr (hT'.isZ _)) with h | h
            · -- `yT' p = yT q`, the reverse of a dart of the cycle
              apply he t
              have h' : gB t = D.pairing.edge (yT ⟨q, by omega⟩) := by
                rw [hgB, pathBigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
                exact congrArg (fun z => D.pairing.edge (yT z)) (Fin.ext (by
                  show L + n + 1 - t.val = q
                  omega))
              have hy := congrArg D.pairing.edge h
              rw [D.pairing.edge_edge, D.pairing.edge_edge] at hy
              rw [h', D.pairing.edge_edge, hy]
              rfl
            · -- `yT' p = edge (yT (q + 1))`, a dart of the cycle
              set t₂ : Fin (L + n + 1) := ⟨L + n - q, by omega⟩ with ht₂
              have ht₂v : t₂.val = L + n - q := rfl
              apply hg t₂
              have h' : gB t₂ = D.pairing.edge (yT ⟨q + 1, by omega⟩) := by
                rw [hgB, pathBigonDart_of_ge t₂ (by omega), bandDartN_eq _ (by omega)]
                exact congrArg (fun z => D.pairing.edge (yT z)) (Fin.ext (by
                  show L + n + 1 - t₂.val = q + 1
                  omega))
              have hy := congrArg D.pairing.edge h
              rw [D.pairing.edge_edge] at hy
              rw [h', hy]
              rfl
        have hnext : yT' ⟨p + 1, by omega⟩ ∈ D.cellDarts (cT' ⟨p, by omega⟩) := hst.mem'
        refine ⟨(side_iff_of_components _ (hB.components_of_not_mem hoff hem hnext)).mp hs2,
          hB.not_path_of_not_mem hoff hnext⟩
  -- **Step D**: where the chord from `a + i` ends
  obtain ⟨hs1, hg, he⟩ := hwalk (n' + 1) (by omega) le_rfl
  have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
  rw [hT'n] at hs2
  obtain ⟨j, hjm, rfl⟩ := exists_finRotate_pow_eq a e
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    exfalso
    apply hg ⟨L + n, by omega⟩
    rw [← D.pairing.edge_edge (yT' _), hT'n, pow_zero, Perm.one_apply, ← hgLast,
      D.pairing.edge_edge]
  by_cases hjL : j < L
  · exact ⟨j, hj0, hjL, rfl⟩
  by_cases hjL' : j = L
  · subst hjL'
    exfalso
    apply he ⟨j, by omega⟩
    rw [hgL, ← hT'n, D.pairing.edge_edge]
  · exfalso
    have h3 := hbeyond (j - L - 1) j (by omega) hjm _ (hdall _)
    cases s
    · exact not_side_both hB.dualPath dual_genusZero' hs2 h3
    · exact not_side_both hB.dualPath dual_genusZero' hs2 h3

/-! ### No q-annuli, no a-annuli -/

/-- **No q-annuli** (W25 Lemma 8.3(d), W20 Lemma 8.1(4); over `M(S)` W25 Lemma 7.1(4), W20
Lemma 6.1(4)): a dipole-free diagram over a presentation with `IsSPres S P` (e.g. `M_Ω(S)`,
`G_Ω(S)` or its disk presentation) has no q-annulus. No connectivity hypothesis is needed. -/
theorem IsSPres.no_qAnnulus (hP : IsSPres S P) (hD : D.DipoleFree) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsQAnnulus D m cell y := by
  intro hA
  have hB : IsQBand D m cell y := hA.1
  have hC := Diagram.IsAnnulus.isCellCycle hA
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
  have hex : ∀ i : Fin m, ∃ z, z ∈ sideArc D cell y s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (hP.qBand_oneOf_t hB s i)
  choose d hd using hex
  have hcyc := Diagram.IsAnnulus.cycleArc_eq hA s
  have hdc : ∀ i, d i ∈ cycleArc D cell (fun i => y i.succ) s i := fun i => by
    rw [hcyc]
    exact (hd i).1
  have hdall : ∀ i, d i ∈ D.cellDarts (cell i) := fun i => (hB.mem_sideArc (hd i).1).1
  have hbad : ∀ i, ∀ x ∈ cycleArc D cell (fun i => y i.succ) s i, isT S (D.label x).1 = true →
      True ∧ x = d i := by
    intro i x hx hxt
    rw [hcyc] at hx
    exact ⟨trivial, OneOf.eq_of_mem (hP.qBand_oneOf_t hB s i) hx (hd i).1 hxt (hd i).2⟩
  -- a chord of least length
  let G : ℕ → Prop := fun L => L < m ∧ ∃ b : Fin m, IsChordS hC s d b ((finRotate m ^ L) b)
  have hG : ∃ L, G L := by
    obtain ⟨e, -, he⟩ := exists_chordS hP hC hs hbad (hdc ⟨0, hA.2.1⟩) (hd _).2
    obtain ⟨L, hL, hLe⟩ := exists_finRotate_pow_eq (⟨0, hA.2.1⟩ : Fin m) e
    refine ⟨L, hL, ⟨0, hA.2.1⟩, ?_⟩
    rw [hLe]
    exact he
  classical
  obtain ⟨L, ⟨hLm, b, hch⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · interval_cases L
    · exact hch.ne (by rw [pow_zero, Perm.one_apply])
    · -- two neighbouring cells joined by a chord
      have he : (finRotate m ^ 1) b = finRotate m b := by rw [pow_one]
      have hrule := hch.rule hP
      have hsign := hch.sign
      have hne := hch.ne
      rw [he] at hrule hsign hne
      have hx : D.pairing.edge (y b.succ) ∈ D.cellDarts (cell (finRotate m b)) := by
        rw [Diagram.IsAnnulus.y_succ_eq hA]
        exact (hA.1.step _).mem
      exact hP.not_adjacent_q hD hB hne hx (hd b).1 (hd b).2 (hd _).1 (hd _).2 hrule hsign
  · obtain ⟨e, -, hce⟩ := exists_chordS hP hC hs hbad (hdc ((finRotate m ^ 1) b)) (hd _).2
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordS.inside hC hdall (by omega : 1 ≤ L) hLm
      (fun i _ => not_isZDart_q_t (hB.isZ _)) hch (hdc _) (i := 1) one_pos (by omega)
      (hdc _) hce
    have hGj : G (j - 1) := by
      refine ⟨by omega, (finRotate m ^ 1) b, ?_⟩
      have he : (finRotate m ^ (j - 1)) ((finRotate m ^ 1) b) = (finRotate m ^ j) b := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **No a-annuli** (W25 Lemma 8.3(c), W20 Lemma 8.1(3); over `M(S)` W25 Lemma 7.1(3), W20
Lemma 6.1(3)): a dipole-free diagram over a presentation with `IsSPres S P` has no a-annulus (an
`{a}`-annulus of `(θ, a)`-cells, as in W25 §7.2). No connectivity hypothesis is needed. -/
theorem IsSPres.no_aAnnulus (hP : IsSPres S P) (hD : D.DipoleFree) (a : Y) (m : ℕ)
    (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsAAnnulus D a m cell y := by
  intro hA
  have hB : IsABand D a m cell y := ⟨hA.1.1, hA.2⟩
  have hC := hA.1.isCellCycle
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
  have hex : ∀ i : Fin m, ∃ z, z ∈ sideArc D cell y s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (IsABand.oneOf_t' hB s i)
  choose d hd using hex
  have hcyc := hA.1.cycleArc_eq s
  have hdc : ∀ i, d i ∈ cycleArc D cell (fun i => y i.succ) s i := fun i => by
    rw [hcyc]
    exact (hd i).1
  have hdall : ∀ i, d i ∈ D.cellDarts (cell i) := fun i => (hB.1.mem_sideArc (hd i).1).1
  have hbad : ∀ i, ∀ x ∈ cycleArc D cell (fun i => y i.succ) s i, isT S (D.label x).1 = true →
      True ∧ x = d i := by
    intro i x hx hxt
    rw [hcyc] at hx
    exact ⟨trivial, OneOf.eq_of_mem (IsABand.oneOf_t' hB s i) hx (hd i).1 hxt (hd i).2⟩
  let G : ℕ → Prop := fun L => L < m ∧ ∃ b : Fin m, IsChordS hC s d b ((finRotate m ^ L) b)
  have hG : ∃ L, G L := by
    obtain ⟨e, -, he⟩ := exists_chordS hP hC hs hbad (hdc ⟨0, hA.1.2.1⟩) (hd _).2
    obtain ⟨L, hL, hLe⟩ := exists_finRotate_pow_eq (⟨0, hA.1.2.1⟩ : Fin m) e
    refine ⟨L, hL, ⟨0, hA.1.2.1⟩, ?_⟩
    rw [hLe]
    exact he
  classical
  obtain ⟨L, ⟨hLm, b, hch⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · interval_cases L
    · exact hch.ne (by rw [pow_zero, Perm.one_apply])
    · have he : (finRotate m ^ 1) b = finRotate m b := by rw [pow_one]
      have hrule := hch.rule hP
      have hsign := hch.sign
      have hne := hch.ne
      rw [he] at hrule hsign hne
      have hx : D.pairing.edge (y b.succ) ∈ D.cellDarts (cell (finRotate m b)) := by
        rw [hA.1.y_succ_eq]
        exact (hA.1.1.step _).mem
      exact not_adjacent_a' hD hB hne hx (hd b).1 (hd b).2 (hd _).1 (hd _).2 hrule hsign
  · obtain ⟨e, -, hce⟩ := exists_chordS hP hC hs hbad (hdc ((finRotate m ^ 1) b)) (hd _).2
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordS.inside hC hdall (by omega : 1 ≤ L) hLm
      (fun i _ => not_isZDart_a_t (hB.1.isZ _)) hch (hdc _) (i := 1) one_pos (by omega)
      (hdc _) hce
    have hGj : G (j - 1) := by
      refine ⟨by omega, (finRotate m ^ 1) b, ?_⟩
      have he : (finRotate m ^ (j - 1)) ((finRotate m ^ 1) b) = (finRotate m ^ j) b := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **No q-annuli over `M_Ω(S)`** (dipole-free diagrams). -/
theorem no_qAnnulus_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w} (hD : D.DipoleFree)
    (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsQAnnulus D m cell y :=
  (isSPres_mΩPres Ω).no_qAnnulus hD m cell y

/-- **No a-annuli over `M_Ω(S)`** (dipole-free diagrams). -/
theorem no_aAnnulus_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w} (hD : D.DipoleFree)
    (a : Y) (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) :
    ¬ IsAAnnulus D a m cell y :=
  (isSPres_mΩPres Ω).no_aAnnulus hD a m cell y

end SDiagram

end

end BurnsideDehn
