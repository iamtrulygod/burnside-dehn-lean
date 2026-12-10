/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliOmegaAnnulus

/-!
# The region bounded by a θ-annulus

W25 (Wagner, arXiv:2509.17841) Lemma 9.1(1) and W20 (Wagner, arXiv:2010.05381) Lemma 8.3(1): in a
reduced diagram over `M_Ω(S)`, the subdiagram `Δ_S` bounded by the outer contour of a θ-annulus `S`
contains no (θ, q)-cells. Here `Δ_S` is described by the cells of `S` and the cells on the inner side
`s` of `S`, seen as a cycle of cells (`IsAnnulus.isCellCycle`, `CellInsideC`); the inner side is the
side without darts of the contour (`IsCellCycle.exists_innerSide'`).

The argument is the papers': a maximal q-band through a q-edge in `Δ_S` runs from the contour to the
contour (there are no q-annuli), so it leaves `Δ_S` in both directions, and then it crosses `S`
twice, against `IsSPres.tAnnulus_qBand_cross_at_most_once`. In particular every cell of `S` is a
(θ, a)-cell, so the contour of `Δ_S` consists of a-edges.

The rest of W25 Lemma 9.1(1) (the contour label of `Δ_S` is a word over the tape alphabet of the
special input sector) depends on which sectors of the papers' machine have a-cells, and is not
formalized.

## Main results

* `BurnsideDehn.SDiagram.not_qDart_cycleArc_tAnnulus`: no q-edge of a cell of a θ-annulus lies on
  its inner side.
* `BurnsideDehn.SDiagram.not_qDart_tAnnulus`: the cells of a θ-annulus have no q-edges, and they are
  (θ, a)-cells (`isTACell_tAnnulus`).
* `BurnsideDehn.SDiagram.not_qDart_inside_tAnnulus`: the cells inside a θ-annulus have no q-edges.
* `BurnsideDehn.SDiagram.lemma_9_1_one`: the subdiagram bounded by a θ-annulus contains no
  (θ, q)-cells.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w} {Ω : Set (FreeGroup Y)}

/-- A maximal q-band through a q-edge `z` of a diagram over `M_Ω(S)` that lies on the side `s` of a
θ-annulus `T`, off `T`, meets `T` after `z`. -/
lemma exists_hit_qBand_tAnnulus (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    {z : D.Dart} (hzq : D.IsZDart (qLetters S) z) (hzo : z ∉ D.outside)
    (hside : Side hTA.isCellCycle.dualPath s (Sum.inl z))
    (hg : ∀ j : Fin M, yT j.succ ≠ z) (he : ∀ j : Fin M, D.pairing.edge (yT j.succ) ≠ z) :
    ∃ (m : ℕ) (cQ : Fin m → D.Cell) (yQ : Fin (m + 1) → D.Dart) (k : ℕ) (hk : k < m),
      IsQBand D m cQ yQ ∧ yQ 0 ∈ D.outside ∧ yQ ⟨k + 1, by omega⟩ = z ∧
        ∃ q, ∃ hq : q < m, k < q ∧ ∃ j, cT j = cQ ⟨q, hq⟩ := by
  have hSP : IsSPres S P := isSPres_of_subset hP
  have hC := hTA.isCellCycle
  obtain ⟨m, cQ, yQ, i, hMx, hyi, h0, hl⟩ :=
    exists_maximal_qBand hP (fun m c y => hSP.no_qAnnulus hD m c y) hzq
  have hQ : IsQBand D m cQ yQ := hMx.1
  have hi0 : i.val ≠ 0 := by
    intro h
    have : i = 0 := Fin.ext h
    rw [this] at hyi
    exact hzo (hyi ▸ h0)
  have hk : i.val - 1 < m := by
    have := i.isLt
    omega
  have hyi' : yQ ⟨i.val - 1 + 1, by omega⟩ = z :=
    (congrArg yQ (Fin.ext (by show i.val - 1 + 1 = i.val; omega))).trans hyi
  obtain ⟨q, hq, hiq, ⟨j1, hj1⟩, -⟩ := hC.exists_hit hs hQ hl (p := i.val - 1 + 1) (by omega)
    (by rw [hyi']; exact hside) (by rw [hyi']; exact hg) (by rw [hyi']; exact he)
  exact ⟨m, cQ, yQ, i.val - 1, hk, hQ, h0, hyi', q, hq, by omega, j1, hj1⟩

/-- **No q-edge of a cell of a θ-annulus lies on its inner side** (over `M_Ω(S)`). -/
theorem not_qDart_cycleArc_tAnnulus (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o)) (j : Fin M)
    {z : D.Dart} (hz : z ∈ cycleArc D cT (fun i => yT i.succ) s j) :
    ¬ D.IsZDart (qLetters S) z := by
  intro hzq
  have hSP : IsSPres S P := isSPres_of_subset hP
  have hC := hTA.isCellCycle
  obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc hz
  obtain ⟨hg, he⟩ := hC.not_path m1 m2 m3
  obtain ⟨m, cQ, yQ, k, hk, hQ, -, hyk, q, hq, hkq, j1, hj1⟩ :=
    exists_hit_qBand_tAnnulus hP hD hTA hs hzq (D.not_mem_outside _ _ m1)
      (hC.side_cycleArc s j hz) hg he
  have hcj : cT j = cQ ⟨k, hk⟩ := by
    have := (hQ.step ⟨k, hk⟩).mem'
    rw [show (Fin.succ (⟨k, hk⟩ : Fin m)) = ⟨k + 1, by omega⟩ from Fin.ext rfl, hyk] at this
    exact D.cell_eq_of_mem _ _ _ m1 this
  have h1 := hSP.tAnnulus_qBand_cross_at_most_once hD hTA hQ hj1 hcj
  rw [h1] at hj1
  have h2 := congrArg Fin.val (hQ.injective (hj1.symm.trans hcj))
  simp only at h2
  omega

/-- **The cells of a θ-annulus are (θ, a)-cells** (over `M_Ω(S)`, in a dipole-free diagram): they
have no q-edges. -/
theorem not_qDart_tAnnulus (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) (j : Fin M) {x : D.Dart}
    (hx : x ∈ D.cellDarts (cT j)) : ¬ D.IsZDart (qLetters S) x := by
  intro hxq
  have hSP : IsSPres S P := isSPres_of_subset hP
  obtain ⟨s, hs⟩ := hTA.isCellCycle.exists_innerSide'
  have hTQ : IsTQCell D (cT j) :=
    hSP.isTQCell_of_isBandCell_q (forall_isBandCell_q hP _ _ hx hxq)
  obtain ⟨z, hz, hzq⟩ := OneOf.exists_mem (IsTBand.oneOf_q_of_isTQCell hTA.1 hTQ s)
  rw [← IsAnnulus.cycleArc_eq hTA s j] at hz
  exact not_qDart_cycleArc_tAnnulus hP hD hTA hs j hz hzq

/-- The cells of a θ-annulus over `M_Ω(S)` (in a dipole-free diagram) are (θ, a)-cells. -/
theorem isTACell_tAnnulus (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) (j : Fin M) : IsTACell D (cT j) := by
  have hSP : IsSPres S P := isSPres_of_subset hP
  have hst := hTA.1.step j
  rcases relator_cases_of_mem_mRels (hSP.mem_mRels_of_t hst.mem' hst.isZ') with h | h
  · exfalso
    obtain ⟨z, hz, hzq⟩ := OneOf.exists_mem (IsTBand.oneOf_q_of_isTQCell hTA.1 h true)
    have hz' : z ∈ D.cellDarts (cT j) := by
      rw [← IsAnnulus.cycleArc_eq hTA true j] at hz
      exact (hTA.isCellCycle.mem_cycleArc hz).1
    exact not_qDart_tAnnulus hP hD hTA j hz' hzq
  · exact h

/-- **The cells inside a θ-annulus have no q-edges** (over `M_Ω(S)`, in a dipole-free diagram):
a maximal q-band through such a q-edge would cross the annulus twice. -/
theorem not_qDart_inside_tAnnulus (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o)) {c : D.Cell}
    (hc : CellInsideC hTA.isCellCycle s c) {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    ¬ D.IsZDart (qLetters S) x := by
  intro hxq
  have hSP : IsSPres S P := isSPres_of_subset hP
  have hC := hTA.isCellCycle
  have hoff : ∀ z ∈ D.cellDarts c,
      (∀ j : Fin M, yT j.succ ≠ z) ∧ ∀ j : Fin M, D.pairing.edge (yT j.succ) ≠ z := by
    intro z hz
    constructor
    · intro j h
      have h1 : z ∈ D.cellDarts (cT j) := h ▸ hC.mem j
      have heq : cT j = c := D.cell_eq_of_mem _ _ _ h1 hz
      rw [← heq] at hc
      exact hC.not_cellInside_cell s j hc
    · intro j h
      have h1 : z ∈ D.cellDarts (cT (finRotate M j)) := h ▸ hC.mem_edge j
      have heq : cT (finRotate M j) = c := D.cell_eq_of_mem _ _ _ h1 hz
      rw [← heq] at hc
      exact hC.not_cellInside_cell s _ hc
  -- forwards from `x`
  obtain ⟨hg, he⟩ := hoff x hx
  obtain ⟨m, cQ, yQ, k, hk, hQ, h0, hyk, q, hq, hkq, j1, hj1⟩ :=
    exists_hit_qBand_tAnnulus hP hD hTA hs hxq (D.not_mem_outside _ _ hx) (hc x hx) hg he
  have hck : c = cQ ⟨k, hk⟩ := by
    have := (hQ.step ⟨k, hk⟩).mem'
    rw [show (Fin.succ (⟨k, hk⟩ : Fin m)) = ⟨k + 1, by omega⟩ from Fin.ext rfl, hyk] at this
    exact D.cell_eq_of_mem _ _ _ hx this
  -- backwards from the other q-edge of `c` on the band
  have hR := hQ.reverse
  have hz : D.pairing.edge (yQ ⟨k, by omega⟩) ∈ D.cellDarts c := by
    rw [hck]
    exact (hQ.step ⟨k, hk⟩).mem
  obtain ⟨hg', he'⟩ := hoff _ hz
  have hRk : D.pairing.edge (yQ (Fin.rev (⟨m - k, by omega⟩ : Fin (m + 1)))) =
      D.pairing.edge (yQ ⟨k, by omega⟩) :=
    congrArg (fun i => D.pairing.edge (yQ i)) (Fin.ext (by simp only [Fin.val_rev]; omega))
  have hRl : D.pairing.edge (D.pairing.edge (yQ (Fin.rev (Fin.last m)))) ∈ D.outside := by
    rw [D.pairing.edge_edge, Fin.rev_last]
    exact h0
  obtain ⟨q', hq', hkq', ⟨j2, hj2⟩, -⟩ := hC.exists_hit hs hR hRl (p := m - k) (by omega)
    (by rw [hRk]; exact hc _ hz) (by rw [hRk]; exact hg') (by rw [hRk]; exact he')
  have h1 := hSP.tAnnulus_qBand_cross_at_most_once hD hTA hQ hj1 hj2
  rw [h1] at hj1
  have h2 := congrArg Fin.val (hQ.injective (hj1.symm.trans hj2))
  simp only [Fin.val_rev] at h2
  omega

/-- **W25 Lemma 9.1(1), W20 Lemma 8.3(1)** (first part): in a dipole-free diagram over `M_Ω(S)`,
the subdiagram bounded by the outer contour of a θ-annulus (the cells of the annulus and the cells
on its inner side) contains no (θ, q)-cells. -/
theorem lemma_9_1_one (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o)) {c : D.Cell}
    (hc : (∃ j, cT j = c) ∨ CellInsideC hTA.isCellCycle s c) : ¬ IsTQCell D c := by
  rintro ⟨r, i, hri⟩
  obtain ⟨z, hz, -, -, -, hzq, -⟩ := isBandCell_of_twoOf (D := D) (κ := isQ S) (c := c)
    (by rw [hri]; exact thetaQWord_twoOf_q S r i)
  rcases hc with ⟨j, rfl⟩ | hc
  · exact not_qDart_tAnnulus hP hD hTA j hz hzq
  · exact not_qDart_inside_tAnnulus hP hD hTA hs hc hz hzq

end SDiagram

end

end BurnsideDehn
