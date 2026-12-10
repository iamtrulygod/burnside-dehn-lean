/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Bands
import BurnsideDehn.Diagram.Dipole

/-!
# Minimal diagrams and annuli over the groups of an S-machine

Towards Lemma 7.1 of W25 (Wagner, arXiv:2509.17841) and Lemma 6.1 of W20 (Wagner,
arXiv:2010.05381): a reduced diagram over `M(S)` has no q-, θ- or a-annuli, and a θ-band and a
q-band cross at most once.

## Minimal diagrams

The papers work with reduced diagrams (no cancellable pairs of cells, W20 §2.1). Here a diagram is
*minimal* (`Diagram.IsMinimal`) if it has the least area among all diagrams with the same contour
label. Every word equal to `1` is the contour label of a minimal diagram (`exists_isMinimal`), and a
minimal diagram

* has no dipole (`IsMinimal.dipoleFree`), and
* is connected if its contour is nonempty (`IsMinimal.components`): the components not containing
  the contour can be discarded (`exists_area_lt_of_not_components`).

## Annuli

* `no_tAnnulus_of_innermost`, `no_qAnnulus_of_innermost`: over `M(S)` or `M_Ω(S)`, in a connected
  diagram with nonempty contour, there are no θ-annuli (q-annuli) as soon as no θ-annulus
  (q-annulus) has an inner side free of θ-edges (q-edges). This discharges the hypothesis
  "every cell with a `Z`-edge is a band cell" of the generic argument (`Diagram.exists_innermost`).
* `no_tAnnulus_mPres`: over `M(S)` every cell has two θ-edges, so it is enough that no θ-annulus
  has an inner side without cells; `no_tAnnulus_mPres_of_isMinimal` is the version for minimal
  diagrams, where connectivity is automatic.
* `exists_maximal_tBand`, `exists_maximal_qBand`: without θ-annuli (q-annuli), every θ-edge
  (q-edge) lies on a maximal θ-band (q-band) that starts and ends on the contour.
* `tBand_qBand_cross_at_most_once`: without `(θ, q)`-annuli, a θ-band and a q-band have at most
  one common cell.

## The presentation-specific step

The theorems above keep the presentation-specific step of Lemma 7.1 as a hypothesis (`hpres`,
`hno`). For minimal diagrams over `M(S)` it is proved in the following files, which give
Lemma 7.1 without hypotheses: `AnnuliTheta` (no θ-annuli), `AnnuliQ` (no q-annuli),
`AnnuliCross` (no `(θ, q)`-annuli; a θ-band and a q-band cross at most once) and `AnnuliA`
(no a-annuli, no `(θ, a)`-annuli; a θ-band and an a-band cross at most once; maximal θ- and
q-bands end on the contour).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

namespace Diagram

variable {X : Type u} {P : Presentation X} {w : Word X}

/-- A minimal diagram: one of least area among the diagrams over `P` with the same contour label
(the papers use reduced diagrams, W20 §2.1, W25 §7.1; a minimal diagram has no dipoles). -/
def IsMinimal (D : Diagram P w) : Prop := ∀ E : Diagram P w, D.area ≤ E.area

/-- Every word equal to `1` is the contour label of a minimal diagram. -/
theorem exists_isMinimal (h : P.IsNull w) : ∃ D : Diagram P w, D.IsMinimal ∧ D.area = P.area w := by
  obtain ⟨D, hD⟩ := Presentation.exists_diagram_area_eq h
  refine ⟨D, fun E => ?_, hD⟩
  rw [hD]
  exact Presentation.area_le E

/-- A minimal diagram has no dipole. -/
theorem IsMinimal.dipoleFree {D : Diagram P w} (hD : D.IsMinimal) : D.DipoleFree :=
  dipoleFree_of_area_le hD

variable (D : Diagram P w)

/-- **Discarding components.** If some dart `b` is not in the component of a dart `x₀` whose
component contains the contour, the cells outside that component can be removed: there is a
diagram with the same contour label and smaller area. -/
theorem exists_area_lt_of_not_components {x₀ : D.Dart}
    (hx₀ : ∀ x ∈ D.outside, D.pairing.components x₀ x) {b : D.Dart}
    (hb : ¬ D.pairing.components x₀ b) : ∃ E : Diagram P w, E.area < D.area := by
  classical
  let Q : D.Dart → Prop := fun x => D.pairing.components x₀ x
  have hfc : ∀ x, D.pairing.components x (D.pairing.face x) := fun x =>
    D.pairing.face_le_components (SameCycle.refl _ x).apply_right
  have hec : ∀ x, D.pairing.components x (D.pairing.edge x) := fun x =>
    D.pairing.edge_le_components (SameCycle.refl _ x).apply_right
  have hQf : ∀ x, Q (D.pairing.face x) ↔ Q x := fun x =>
    ⟨fun h => D.pairing.components.trans' h (D.pairing.components.symm' (hfc x)),
      fun h => D.pairing.components.trans' h (hfc x)⟩
  have hQe : ∀ x, Q (D.pairing.edge x) ↔ Q x := fun x =>
    ⟨fun h => D.pairing.components.trans' h (D.pairing.components.symm' (hec x)),
      fun h => D.pairing.components.trans' h (hec x)⟩
  have hout : ∀ x ∈ D.outside, Q x := hx₀
  let M := D.pairing.restrict Q hQf hQe
  have hMf : ∀ (zs : List D.Dart) (hz : ∀ x ∈ zs, Q x), IsBoundary D.pairing.face zs →
      IsBoundary M.face (zs.attachWith Q hz) := fun zs hz hzb =>
    hzb.lift hz M.face (fun _ _ => rfl)
  let C := {c : D.Cell // ∀ x ∈ D.cellDarts c, Q x}
  have hcov : ∀ x : {x // Q x}, x ∉ D.outside.attachWith Q hout →
      ∃ c : C, x ∈ (D.cellDarts c.1).attachWith Q c.2 := by
    intro x hx
    have hxo : x.val ∉ D.outside := fun hm => hx ((List.mem_attachWith _ x).mpr hm)
    obtain ⟨c, hc⟩ := D.exists_cell x.val hxo
    refine ⟨⟨c, fun z hz => D.pairing.components.trans' x.2
      (D.pairing.face_le_components ((D.cellDarts_isBoundary c).sameCycle hc hz))⟩, ?_⟩
    exact (List.mem_attachWith _ x).mpr hc
  let E : Diagram P w :=
    { Dart := {x // Q x}
      pairing := M
      genusZero := by convert D.pairing.restrict_genusZero Q D.genusZero hQf hQe
      label := D.label ∘ Subtype.val
      paired := fun x => D.paired x.val
      outside := D.outside.attachWith Q hout
      boundary := hMf _ hout D.boundary
      word := (List.attachWith_map_val hout).trans D.contour_label
      interior := interior_of_cells (P := P)
        (fun c : C => (D.cellDarts c.1).attachWith Q c.2)
        (fun c => hMf _ _ (D.cellDarts_isBoundary c.1)) hcov
        (fun c => D.relator c.1) (fun c => D.relator_mem c.1) (fun c => D.inverted c.1)
        (fun c => by
          simpa only [Function.comp_def, List.attachWith_map_val] using D.cellLabel_eq' c.1)
      Cell := C
      cellDarts := fun c => (D.cellDarts c.1).attachWith Q c.2
      cellDarts_isBoundary := fun c => hMf _ _ (D.cellDarts_isBoundary c.1)
      cellDarts_ne_nil := fun c hc => by
        apply D.cellDarts_ne_nil c.1
        have h' := congrArg List.length hc
        simp only [List.length_attachWith, List.length_nil] at h'
        exact List.eq_nil_of_length_eq_zero h'
      not_mem_outside := fun c x hx ho =>
        D.not_mem_outside c.1 x.val ((List.mem_attachWith _ x).mp hx)
          ((List.mem_attachWith _ x).mp ho)
      exists_cell := hcov
      cell_eq_of_mem := fun c c' x hx hx' => Subtype.ext (D.cell_eq_of_mem c.1 c'.1 x.val
        ((List.mem_attachWith _ x).mp hx) ((List.mem_attachWith _ x).mp hx'))
      relator := fun c => D.relator c.1
      relator_mem := fun c => D.relator_mem c.1
      inverted := fun c => D.inverted c.1
      cellLabel_eq' := fun c => by
        simpa only [Function.comp_def, List.attachWith_map_val] using D.cellLabel_eq' c.1 }
  refine ⟨E, ?_⟩
  change Fintype.card C < Fintype.card D.Cell
  have hbo : b ∉ D.outside := fun h => hb (hx₀ b h)
  obtain ⟨c, hc⟩ := D.exists_cell b hbo
  exact Fintype.card_subtype_lt (p := fun c => ∀ x ∈ D.cellDarts c, Q x) (x := c)
    fun h => hb (h b hc)

variable {D}

/-- A minimal diagram with nonempty contour is connected. -/
theorem IsMinimal.components (hD : D.IsMinimal) (ho : D.outside ≠ []) (a b : D.Dart) :
    D.pairing.components a b := by
  obtain ⟨o, hom⟩ := List.exists_mem_of_ne_nil _ ho
  have hx₀ : ∀ x ∈ D.outside, D.pairing.components o x := fun x hx =>
    D.pairing.face_le_components (D.boundary.sameCycle hom hx)
  have key : ∀ z, D.pairing.components o z := by
    intro z
    by_contra hz
    obtain ⟨E, hE⟩ := D.exists_area_lt_of_not_components hx₀ hz
    exact absurd (hD E) (not_le.mpr hE)
  exact D.pairing.components.trans' (D.pairing.components.symm' (key a)) (key b)

end Diagram

namespace SDiagram

open Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen} {w : Word S.Gen} {D : Diagram P w}

/-- **No θ-annuli** (W25 Lemma 7.1, W20 Lemma 6.1), reduced to the presentation-specific step
`hpres`: over `M(S)` or `M_Ω(S)`, a connected diagram with nonempty contour has no θ-annulus if no
θ-annulus has an inner side whose cells have no θ-edges. -/
theorem no_tAnnulus_of_innermost (hP : P.rels ⊆ mΩRels S Ω)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ [])
    (hpres : ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : IsTAnnulus D m cell y) (s : Bool), InnerSide hA s →
        ¬ ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart (tLetters S) x)
    (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsTAnnulus D m cell y :=
  no_annulus_of_innermost hconn ho (forall_isBandCell_t hP) hpres m cell y

/-- **No q-annuli** (W25 Lemma 7.1, W20 Lemma 6.1), reduced to the presentation-specific step
`hpres`, over `M(S)` or `M_Ω(S)`. -/
theorem no_qAnnulus_of_innermost (hP : P.rels ⊆ mΩRels S Ω)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ [])
    (hpres : ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : IsQAnnulus D m cell y) (s : Bool), InnerSide hA s →
        ¬ ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart (qLetters S) x)
    (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsQAnnulus D m cell y :=
  no_annulus_of_innermost hconn ho (forall_isBandCell_q hP) hpres m cell y

/-- **No θ-annuli over `M(S)`**, reduced to the case of annuli without cells inside: every cell of a
diagram over `M(S)` has θ-edges, so an innermost θ-annulus has no cells at all on its inner side. -/
theorem no_tAnnulus_mPres {D : Diagram (mPres S) w} (hconn : ∀ a b, D.pairing.components a b)
    (ho : D.outside ≠ [])
    (hpres : ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : IsTAnnulus D m cell y) (s : Bool), InnerSide hA s → ∃ c, CellInside hA s c)
    (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsTAnnulus D m cell y := by
  refine no_tAnnulus_of_innermost (mRels_subset ∅) hconn ho ?_ m cell y
  intro m cell y hA s hs hfree
  obtain ⟨c, hc⟩ := hpres m cell y hA s hs
  obtain ⟨u, hu, -, -, -, huZ, -⟩ := isBandCell_t_of_mPres (S := S) c
  exact hfree c hc u hu huZ

/-- **No θ-annuli in minimal diagrams over `M(S)`**, reduced to the case of annuli without cells
inside. -/
theorem no_tAnnulus_mPres_of_isMinimal {D : Diagram (mPres S) w} (hD : D.IsMinimal)
    (ho : D.outside ≠ [])
    (hpres : ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : IsTAnnulus D m cell y) (s : Bool), InnerSide hA s → ∃ c, CellInside hA s c)
    (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsTAnnulus D m cell y :=
  no_tAnnulus_mPres (hD.components ho) ho hpres m cell y

/-- **Maximal θ-bands** (W25 §7.2): without θ-annuli, every θ-edge of a diagram over `M(S)` or
`M_Ω(S)` lies on a maximal θ-band, which starts and ends on the contour. -/
theorem exists_maximal_tBand (hP : P.rels ⊆ mΩRels S Ω)
    (hno : ∀ m cell y, ¬ IsTAnnulus D m cell y) {x : D.Dart} (hx : D.IsZDart (tLetters S) x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal (tLetters S) m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside :=
  exists_maximal (forall_isBandCell_t hP) hno hx

/-- **Maximal q-bands** (W25 §7.2): without q-annuli, every q-edge of a diagram over `M(S)` or
`M_Ω(S)` lies on a maximal q-band, which starts and ends on the contour. -/
theorem exists_maximal_qBand (hP : P.rels ⊆ mΩRels S Ω)
    (hno : ∀ m cell y, ¬ IsQAnnulus D m cell y) {x : D.Dart} (hx : D.IsZDart (qLetters S) x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal (qLetters S) m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside :=
  exists_maximal (forall_isBandCell_q hP) hno hx

omit [DecidableEq Y] in
/-- **A θ-band and a q-band cross at most once** (W25 Lemma 7.1, W20 Lemma 6.1): without
`(θ, q)`-annuli (in the combinatorial sense of `Diagram.IsCrossAnnulus`), a θ-band and a q-band
have at most one common cell. -/
theorem tBand_qBand_cross_at_most_once
    (hno : ∀ m₁ cell₁ y₁ m₂ cell₂ y₂,
      ¬ D.IsCrossAnnulus (tLetters S) (qLetters S) m₁ cell₁ y₁ m₂ cell₂ y₂)
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : IsTBand D m₁ cell₁ y₁) (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' :=
  cross_at_most_once hno hB₁ hB₂ h h'

end SDiagram

end BurnsideDehn
