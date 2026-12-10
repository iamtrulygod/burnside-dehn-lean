/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Signature
import BurnsideDehn.SDiagram.ThetaAnnulusMMinimal

/-!
# Diminished diagrams without θ-annuli (W25 Lemma 10.1, W20 Lemma 9.1)

W25 (Wagner, arXiv:2509.17841) Lemma 10.1 = W20 (Wagner, arXiv:2010.05381) Lemma 9.1: *a word
represents `1` in `M_Ω(M)` if and only if it labels a diminished diagram over `M_Ω(M)` without
θ-annuli.* The proof takes a diminished diagram, an innermost θ-annulus `S` and the subdiagram `Δ_S`
formed by `S` and the cells inside it; `Δ_S` has no (θ, q)-cells (Lemma 9.1(1)), the cells inside `S`
are a-cells, and `Δ_S` is replaced by a single a-cell, which removes `S` without raising the signature.

Here the argument is run on a diminished diagram of **least area** among the diminished diagrams with
its contour label (instead of counting θ-annuli): the replacement keeps the diagram diminished and
lowers the area (`IsDiminished.false_of_tAnnulusRegion`). The general facts used are proved in this
library: the inside of an innermost θ-annulus is nonempty (`false_of_tAnnulus_empty`) and consists of
a-cells (`isACell_inside_of_innermost`), the cells of the annulus are (θ, a)-cells, and the excision
and pasting (`IsDiminished.false_of_paste_area`). Two inputs are hypotheses:

* **geometric**: the region `Δ_S` is the side of a simple closed path (`TAnnulusRegion`), as the
  papers take for granted; it is not derived here from the annulus;
* **machine-specific**: the contour label of `Δ_S` labels a diagram with at most one cell, an a-cell.
  In the papers this holds because, by the machine-specific part of Lemma 9.1(1), that label is a
  word over the alphabet `A` of the special input sector, trivial in `B(A, n)` (it bounds the a-cells
  inside `S`), and `Ω` is the set of all relations of `B(A, n)`.

The theorem `lemma_10_1` assembles these for every word.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation MapCut

universe u v w

noncomputable section

namespace SDiagram

open Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w} {Ω : Set (FreeGroup Y)}
  {Dk : Set (Word S.Gen)} {tP : Set (Fin (S.N + 1))}

/-- An a-relator is not a (θ, q)-relator. -/
lemma omegaWord_ne_thetaQWord (x : FreeGroup Y) (r : R) (i : Fin (S.N + 1)) :
    omegaWord S x ≠ thetaQWord S r i := by
  intro h
  have h1 := thetaQWord_twoOf_q S r i
  rw [← h] at h1
  obtain ⟨a, b, hab, -⟩ := h1
  rw [(omegaWord_noneOf_q S x).filter_eq_nil] at hab
  simp at hab

variable (D) in
/-- **The region of a θ-annulus as a subdiagram**: the side `side` (without the exterior face) of a
simple closed path whose cells are the cells of the annulus and the cells inside it (on the side `s`
of the annulus without contour darts). This is the subdiagram `Δ_S` bounded by the outer contour of
the annulus in W20 Lemmas 8.3 and 9.1. -/
structure TAnnulusRegion {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) (s : Bool) where
  k : ℕ
  path : Fin k → D.Dart
  simple : SimpleClosedPath D.pairing k path
  side : Bool
  ext : ∀ x ∈ D.outside, ¬ OnSide simple side (Sum.inl x)
  cells_iff : ∀ c, CellOnSide simple side c ↔ (∃ j, cT j = c) ∨ CellInsideC hTA.isCellCycle s c

/-- **The surgery of W25 Lemma 10.1 (W20 Lemma 9.1).** Let `D` be a diminished diagram over a
presentation with relators in `M_Ω(S)`, of least area among the diminished diagrams with its contour
label, in which a-relators are not disk relators. Let `T` be an innermost θ-annulus of `D` (no cell
with a θ-edge on its side `s`, which is free of contour darts) whose region `Δ_S` is the side of a
simple closed path. Then the contour label of `Δ_S` labels no diagram with at most one cell, an
a-cell. -/
theorem IsDiminished.false_of_tAnnulusRegion (hP : P.rels ⊆ mΩRels S Ω)
    (hDkA : ∀ x ∈ Ω, omegaWord S x ∉ Dk) (hD : IsDiminished Dk tP Ω D)
    (hmin : ∀ E : Diagram P w, IsDiminished Dk tP Ω E → D.area ≤ E.area)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    (hinner : ∀ c, CellInsideC hTA.isCellCycle s c → ∀ x ∈ D.cellDarts c,
      ¬ D.IsZDart (tLetters S) x)
    (G : TAnnulusRegion D hTA s) (E : Diagram P (D.sideWord G.path G.side)) (hEa : E.area ≤ 1)
    (hEc : ∀ c, IsACell (Ω := Ω) E c) : False := by
  classical
  -- a cell inside `T`; it is an a-cell
  obtain ⟨π, hπ⟩ : ∃ π, CellInsideC hTA.isCellCycle s π := by
    by_contra h
    push Not at h
    exact false_of_tAnnulus_empty hP hD.1 hTA hs h
  have hπa : IsACell (Ω := Ω) D π := isACell_inside_of_innermost hP hD.1 hTA hs hinner hπ
  have hπs : CellOnSide G.simple G.side π := (G.cells_iff π).mpr (Or.inr hπ)
  set j₀ : Fin M := ⟨0, hTA.2.1⟩
  have hTs : CellOnSide G.simple G.side (cT j₀) := (G.cells_iff _).mpr (Or.inl ⟨j₀, rfl⟩)
  have hne : cT j₀ ≠ π := fun h => hTA.isCellCycle.not_cellInside_cell s j₀ (h ▸ hπ)
  -- the region has at least two cells and at least one a-cell
  have harea : 2 ≤ (subdiagram G.simple G.side G.ext).area := by
    rw [area_subdiagram, ← Nat.card_eq_fintype_card]
    have hf : Function.Injective (fun i : Fin 2 =>
        (if i = 0 then ⟨cT j₀, hTs⟩ else ⟨π, hπs⟩ : {c : D.Cell // CellOnSide G.simple G.side c})) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, eq_comm]
    simpa using Nat.card_le_card_of_injective _ hf
  have ha : 1 ≤ (subdiagram G.simple G.side G.ext).cellCount (IsARel S Ω) := by
    rw [cellCount_subdiagram]
    have : Nonempty {c : D.Cell // CellOnSide G.simple G.side c ∧ IsARel S Ω (D.relator c)} :=
      ⟨⟨π, hπs, hπa⟩⟩
    exact Nat.card_pos
  -- the counts of `E`
  have hEq : ∀ c, ¬ IsTQRel S (E.relator c) := by
    rintro c ⟨r, i, hr⟩
    obtain ⟨x, -, hx⟩ := hEc c
    exact omegaWord_ne_thetaQWord x r i (hx.symm.trans hr)
  have hE1 : E.cellCount (· ∈ Dk) = 0 := by
    rw [cellCount_eq_zero]
    intro c hc
    obtain ⟨x, hx, hrx⟩ := hEc c
    exact hDkA x hx (hrx ▸ hc)
  have hE2 : E.cellCount (IsTTRel S tP) = 0 :=
    (E.cellCount_eq_zero).mpr fun c hc => hEq c hc.isTQRel
  have hE3 : E.cellCount (IsTQRel S) = 0 := (E.cellCount_eq_zero).mpr hEq
  have hE4 : E.cellCount (IsARel S Ω) ≤ 1 := (E.cellCount_le_area _).trans hEa
  have hsig : sig Dk tP Ω E ≤ sig Dk tP Ω (subdiagram G.simple G.side G.ext) := by
    simp only [sig]
    rw [hE1, hE2, hE3]
    exact lex4_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (hE4.trans ha)
  exact hD.false_of_paste_area G.simple G.side G.ext hmin E hsig (by omega)

/-- **W25 Lemma 10.1 (W20 Lemma 9.1), general part.** Over a presentation `P` with relators in
`M_Ω(S)` in which a-relators are not disk relators, a word `W` is equal to `1` if and only if it labels
a diminished diagram without θ-annuli, provided that in every diminished diagram for `W` the region of
every innermost θ-annulus (on its side `s` without contour darts) is the side of a simple closed path
(geometric input) whose contour label labels a diagram with at most one cell, an a-cell
(machine-specific input; see the module docstring). -/
theorem lemma_10_1 (Dk tP) (hP : P.rels ⊆ mΩRels S Ω) (hDkA : ∀ x ∈ Ω, omegaWord S x ∉ Dk)
    (hreg : ∀ D : Diagram P w, IsDiminished Dk tP Ω D →
      ∀ (M : ℕ) (cT : Fin M → D.Cell) (yT : Fin (M + 1) → D.Dart)
        (hTA : D.IsAnnulus (tLetters S) M cT yT) (s : Bool),
        (∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o)) →
        (∀ c, CellInsideC hTA.isCellCycle s c → ∀ x ∈ D.cellDarts c,
          ¬ D.IsZDart (tLetters S) x) →
        ∃ G : TAnnulusRegion D hTA s, ∃ E : Diagram P (D.sideWord G.path G.side),
          E.area ≤ 1 ∧ ∀ c, IsACell (Ω := Ω) E c) :
    P.IsNull w ↔ ∃ D : Diagram P w, IsDiminished Dk tP Ω D ∧
      ∀ (M : ℕ) (cT : Fin M → D.Cell) (yT : Fin (M + 1) → D.Dart),
        ¬ D.IsAnnulus (tLetters S) M cT yT := by
  constructor
  · intro h
    obtain ⟨D, hD, hmin⟩ := exists_isDiminished_area_min Dk tP Ω h
    refine ⟨D, hD, fun M cT yT hTA0 => ?_⟩
    obtain ⟨s0, hs0⟩ := hTA0.isCellCycle.exists_innerSide'
    obtain ⟨N, cA, yA, hTA, s, hs, hinner⟩ :=
      exists_innermost_tAnnulus (isSPres_of_subset hP) hTA0 hs0
    obtain ⟨G, E, hEa, hEc⟩ := hreg D hD N cA yA hTA s hs hinner
    exact hD.false_of_tAnnulusRegion hP hDkA hmin hTA hs hinner G E hEa hEc
  · rintro ⟨D, -, -⟩
    exact D.isNull

end SDiagram

end

end BurnsideDehn
