/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Presentation
import OAI.Geometry.HyperbolicGroups.WordPictureArea

/-!
# Van Kampen diagrams

A van Kampen diagram over a presentation `P = ⟨X | R⟩` with contour label `w` (Wagner,
arXiv:2010.05381, §2.1), built on openai/math's combinatorial maps (`PictureMap`) and word pictures
(`WordPicture`, vendored under `OAI/`).

## The model

A `WordPicture P.rels w` is a finite oriented polygonal side-pairing: a finite set of darts, a
permutation `face` whose cycles are the faces, and a fixed-point-free involution `edge` pairing
each dart with the oppositely oriented side of the same edge; vertices are the cycles of
`face * edge`. Every connected component has Euler characteristic `2` (`GenusZero`), so the map is
a disjoint union of spheres. Darts carry letters with `label (edge x) = (label x)⁻¹`. One face,
`outside` (possibly empty), is the exterior; reading it along `face` gives `w`. Every other face
reads a relator or the inverse of a relator.

`Diagram P w` extends this with explicit cells: a finite type `Cell`, and for each cell the list
of darts of its face starting at a chosen base dart, the relator `R ∈ P.rels` of the cell and an
orientation bit, such that the cells are exactly the faces other than the exterior, each once.
The label of the boundary of a cell, read in the same rotational sense as the contour of the
diagram and starting at the start vertex of the base dart, is `R` or `R⁻¹` letter for letter
(`Diagram.cellLabel_eq`). Since `face` runs around an interior face in the sense opposite to the
contour, this label is the formal inverse of the word read along `face`.

## Differences from W20 §2.1

* There are no `0`-cells and no `0`-edges. Free cancellation in the contour is represented by
  edges with both sides on the exterior face, so the exterior face can be a non-simple closed
  walk (singular disk diagrams in the sense of Lyndon and Schupp).
* Components other than the one carrying the contour (closed spheres made of cells) are allowed.
  They only add cells, so they do not change the area of a word.

## Main definitions

* `BurnsideDehn.Diagram`: van Kampen diagrams with stored cell data.
* `BurnsideDehn.Diagram.area`: the number of cells, `Area(Δ)` of W20 §2.1.
* `BurnsideDehn.Diagram.cellLabel`: the label `Lab(∂Π)` of the contour of a cell.

## Main results

* `BurnsideDehn.Diagram.cycles_face`: the faces of the map are the cells and, unless the
  contour is empty, the exterior face.
* `BurnsideDehn.Diagram.exists_isConjProduct`: the contour label of a diagram with `k` cells is a
  product of at most `k` conjugates of relators or their inverses in `F(X)`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

/-- A van Kampen diagram over the presentation `P` with contour label `w` (W20 §2.1, with the
differences listed in the module docstring). The underlying `WordPicture P.rels w` is a finite
genus-zero combinatorial map whose exterior face `outside` reads `w`; the cells are the other
faces, and for each of them the diagram stores the dart list of its boundary (starting at a base
dart), its relator and its orientation. -/
structure Diagram (P : Presentation X) (w : Word X) extends WordPicture P.rels w where
  /-- The cells of the diagram (the `R`-cells of W20 §2.1). -/
  Cell : Type
  [cellFintype : Fintype Cell]
  /-- The darts of the face of a cell, in the order of `face`, starting at the base dart. -/
  cellDarts : Cell → List Dart
  /-- The dart list of a cell enumerates one whole cycle of `face`. -/
  cellDarts_isBoundary : ∀ c, IsBoundary pairing.face (cellDarts c)
  cellDarts_ne_nil : ∀ c, cellDarts c ≠ []
  /-- No cell is the exterior face. -/
  not_mem_outside : ∀ c, ∀ x ∈ cellDarts c, x ∉ outside
  /-- Every face other than the exterior face is a cell. -/
  exists_cell : ∀ x, x ∉ outside → ∃ c, x ∈ cellDarts c
  /-- Distinct cells are distinct faces. -/
  cell_eq_of_mem : ∀ c c' x, x ∈ cellDarts c → x ∈ cellDarts c' → c = c'
  /-- The relator `R ∈ P.rels` of a cell. -/
  relator : Cell → Word X
  relator_mem : ∀ c, relator c ∈ P.rels
  /-- The orientation of a cell: `false` if its boundary label is `R`, `true` if it is `R⁻¹`. -/
  inverted : Cell → Bool
  /-- The boundary of a cell, read in the sense of the contour of the diagram from the start of
  the base dart, is `R^{±1}` letter for letter. -/
  cellLabel_eq' : ∀ c, FreeGroup.invRev ((cellDarts c).map label) =
    signedWord (relator c) (inverted c)

attribute [instance] Diagram.cellFintype

namespace Diagram
variable {P : Presentation X} {w : Word X} (D : Diagram P w)

/-- The area `Area(Δ)` of a diagram: its number of cells (W20 §2.1). -/
def area : ℕ := Fintype.card D.Cell

/-- The label `Lab(∂Π)` of the contour of a cell `Π` (W20 §2.1), read in the same rotational sense
as the contour of the diagram (counterclockwise in the convention of W20 §6.2), starting at the
start vertex of the base dart. -/
def cellLabel (c : D.Cell) : Word X := FreeGroup.invRev ((D.cellDarts c).map D.label)

lemma cellLabel_eq (c : D.Cell) : D.cellLabel c = signedWord (D.relator c) (D.inverted c) :=
  D.cellLabel_eq' c

lemma cellDarts_label (c : D.Cell) :
    (D.cellDarts c).map D.label = signedWord (D.relator c) (!D.inverted c) := by
  rw [← invRev_signedWord, ← D.cellLabel_eq' c, FreeGroup.invRev_invRev]

lemma contour_label : D.outside.map D.label = w := D.word

lemma face_mem_cellDarts {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    D.pairing.face x ∈ D.cellDarts c :=
  (D.cellDarts_isBoundary c).invariant hx

lemma mem_cellDarts_of_sameCycle {c : D.Cell} {x y : D.Dart} (hx : x ∈ D.cellDarts c)
    (h : D.pairing.face.SameCycle x y) : y ∈ D.cellDarts c :=
  (D.cellDarts_isBoundary c).mem_of_sameCycle hx h

/-- The cell whose face contains a dart off the exterior face. -/
noncomputable def cellOf (x : D.Dart) (hx : x ∉ D.outside) : D.Cell :=
  (D.exists_cell x hx).choose

lemma mem_cellOf (x : D.Dart) (hx : x ∉ D.outside) : x ∈ D.cellDarts (D.cellOf x hx) :=
  (D.exists_cell x hx).choose_spec

lemma cellOf_eq {x : D.Dart} (hx : x ∉ D.outside) {c : D.Cell} (hc : x ∈ D.cellDarts c) :
    D.cellOf x hx = c :=
  D.cell_eq_of_mem _ _ x (D.mem_cellOf x hx) hc

/-- The faces of the map are the cells and, unless the contour is empty, the exterior face. -/
theorem cycles_face :
    cycles D.pairing.face = (D.area : ℤ) + if D.outside = [] then 0 else 1 := by
  classical
  let φ : D.Dart → Option D.Cell := fun x => if h : x ∈ D.outside then none else
    some (D.cellOf x h)
  have hφ : ∀ x y, D.pairing.face.SameCycle x y ↔ φ x = φ y := by
    intro x y
    by_cases hx : x ∈ D.outside <;> by_cases hy : y ∈ D.outside
    · simp only [φ, dite_eq_left hx, dite_eq_left hy, iff_true]
      exact D.boundary.sameCycle hx hy
    · simp only [φ, dite_eq_left hx, dite_eq_right hy, reduceCtorEq, iff_false]
      exact fun h => hy (D.boundary.mem_of_sameCycle hx h)
    · simp only [φ, dite_eq_right hx, dite_eq_left hy, reduceCtorEq, iff_false]
      exact fun h => hx (D.boundary.mem_of_sameCycle hy h.symm)
    · simp only [φ, dite_eq_right hx, dite_eq_right hy, Option.some.injEq]
      constructor
      · intro h
        exact (D.cellOf_eq hy (D.mem_cellDarts_of_sameCycle (D.mem_cellOf x hx) h)).symm
      · intro he
        have hy' := D.mem_cellOf y hy
        rw [← he] at hy'
        exact (D.cellDarts_isBoundary _).sameCycle (D.mem_cellOf x hx) hy'
  have hsome : ∀ c : D.Cell, ∃ x : D.Dart, ∃ hx : x ∉ D.outside, D.cellOf x hx = c := by
    intro c
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (D.cellDarts_ne_nil c)
    exact ⟨x, D.not_mem_outside c x hx, D.cellOf_eq _ hx⟩
  by_cases ho : D.outside = []
  · rw [ite_eq_left ho, add_zero]
    have hno : ∀ x : D.Dart, x ∉ D.outside := by simp [ho]
    have hj : ∀ x y, D.pairing.face.SameCycle x y ↔ D.cellOf x (hno x) = D.cellOf y (hno y) := by
      intro x y
      rw [hφ x y]
      simp only [φ, dite_eq_right (hno x), dite_eq_right (hno y), Option.some.injEq]
    have hs : Function.Surjective fun x => D.cellOf x (hno x) := by
      intro c
      obtain ⟨x, hx, rfl⟩ := hsome c
      exact ⟨x, rfl⟩
    rw [cycles_of_classifier D.pairing.face _ hj hs]
    rfl
  · rw [ite_eq_right ho]
    have hs : Function.Surjective φ := by
      intro o
      cases o with
      | none =>
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ho
        exact ⟨x, by simp [φ, hx]⟩
      | some c =>
        obtain ⟨x, hx, rfl⟩ := hsome c
        exact ⟨x, by simp [φ, hx]⟩
    rw [cycles_of_classifier D.pairing.face φ hφ hs, Fintype.card_option]
    push_cast
    rfl

/-- The contour label of a diagram with `k` cells is connected to the empty word by an
area-counted word homotopy (openai/math's `Homotopy`) of cost at most `k`. -/
theorem exists_homotopy : ∃ n ≤ D.area, Homotopy P.rels w [] n := by
  by_cases ho : D.outside = []
  · have hw : w = [] := by rw [← D.contour_label, ho, List.map_nil]
    subst hw
    exact ⟨0, Nat.zero_le _, OAI.HyperbolicObstruction.WordPictures.Homotopy.refl _⟩
  · obtain ⟨n, hn, -, hc⟩ := WordPicture.filling_interior D.toWordPicture ho
    refine ⟨n, ?_, hn⟩
    have h := D.cycles_face
    rw [ite_eq_right ho] at h
    -- `filling_interior` may count face cycles with another `DecidableEq` instance
    have hc' : (n : ℤ) + 1 ≤ cycles D.pairing.face := by convert hc
    omega

/-- Van Kampen's lemma, diagram-to-algebra direction (W20 §1 and §2.1): the contour label of a
diagram with `k` cells is equal in `F(X)` to a product of at most `k` conjugates of relators or
their inverses. -/
theorem exists_isConjProduct : ∃ k ≤ D.area, P.IsConjProduct (FreeGroup.mk w) k := by
  obtain ⟨n, hn, h⟩ := D.exists_homotopy
  exact ⟨n, hn, (Presentation.IsConjProduct.of_homotopy h).of_eq (by simp)⟩

/-- The contour label of every diagram represents the identity of `G` (W20 §2.1). -/
theorem isNull (D : Diagram P w) : P.IsNull w := by
  obtain ⟨k, -, h⟩ := D.exists_isConjProduct
  exact Presentation.isNull_iff_exists_isConjProduct.mpr ⟨k, h⟩

end Diagram

end BurnsideDehn
