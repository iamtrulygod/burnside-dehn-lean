/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.ThetaAnnulusRegion

/-!
# M-minimal diagrams

W20 (Wagner, arXiv:2010.05381) §8.1, W25 (Wagner, arXiv:2509.17841) §9.1. A reduced diagram over
`M_Ω(S)` is **M-minimal** if

* (MM1) for any a-cell `π` and any θ-band `T`, at most half of the edges of `∂π` start an a-band
  that crosses `T`, and
* (MM2) no maximal a-band ends on two different a-cells.

`IsMMinimal` states both conditions for diagrams over any presentation of S-machine letters; a-bands
of length `0` (an a-edge shared by two cells) count, so (MM2) says in particular that two different
a-cells share no edge (`IsMMinimal.eq_of_edge_mem`).

W20 Lemma 8.3(2) (W25 Lemma 9.1(2)) states that M-minimal diagrams have no θ-annuli. Its proof takes
a θ-annulus `T` that is minimal for containment, so that the region inside `T` consists of a-cells
(by part (1) and minimality), and finds an a-cell `π` inside `T` all of whose edges start a-bands
that cross `T`, against (MM1). `IsMMinimal.false_of_aCell_inside` is this last step: if every cell
inside a θ-annulus is an a-cell, an a-cell inside it that shares no edge with itself contradicts
(MM1) and (MM2). The other steps (the containment order on θ-annuli, the case of an empty inside,
and the case of an a-cell inside `T` that shares an edge with itself) and the lemma itself,
`IsMMinimal.no_tAnnulus`, are in `ThetaAnnulusMMinimal`. The papers exclude the last case by
Lemma 8.2 (W25 Lemma 8.4), which is false for a-bands of length `0` (`ACellSelfGlue`).

## Main definitions

* `BurnsideDehn.SDiagram.StartsCrossing`: the a-band starting at a dart crosses a θ-band.
* `BurnsideDehn.SDiagram.IsMMinimal`: M-minimal diagrams.

## Main results

* `BurnsideDehn.SDiagram.IsMMinimal.eq_of_edge_mem`: in an M-minimal diagram two a-cells that share
  an edge are equal.
* `BurnsideDehn.SDiagram.IsMMinimal.false_of_aCell_inside`: the (MM1) step of W20 Lemma 8.3(2).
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

variable (D) in
/-- The dart `x` starts an a-band (of any length, possibly `0`) that crosses the θ-band with cells
`cT`. -/
def StartsCrossing (x : D.Dart) {L : ℕ} (cT : Fin L → D.Cell) : Prop :=
  ∃ (a : Y) (n : ℕ) (cB : Fin n → D.Cell) (yB : Fin (n + 1) → D.Dart),
    IsABand D a n cB yB ∧ yB 0 = x ∧ ∃ i j, cB i = cT j

open Classical in
/-- **M-minimal diagrams** (W20 §8.1, W25 §9.1): dipole-free diagrams satisfying (MM1) and (MM2). An
a-band ending on two a-cells is maximal, since a-cells are not (θ, a)-cells. -/
def IsMMinimal (Ω : Set (FreeGroup Y)) (D : Diagram P w) : Prop :=
  D.DipoleFree ∧
  (∀ π, IsACell (Ω := Ω) D π → ∀ (L : ℕ) (cT : Fin L → D.Cell) (yT : Fin (L + 1) → D.Dart),
    IsTBand D L cT yT →
      2 * ((D.cellDarts π).filter fun x => decide (StartsCrossing D x cT)).length ≤
        (D.cellDarts π).length) ∧
  ∀ (a : Y) (n : ℕ) (cB : Fin n → D.Cell) (yB : Fin (n + 1) → D.Dart), IsABand D a n cB yB →
    ∀ π π', IsACell (Ω := Ω) D π → IsACell (Ω := Ω) D π' → yB 0 ∈ D.cellDarts π →
      D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π' → π = π'

/-- The edges of an a-cell are labelled by tape letters. -/
lemma exists_aGen_of_isACell {π : D.Cell} (hπ : IsACell (Ω := Ω) D π) {x : D.Dart}
    (hx : x ∈ D.cellDarts π) : ∃ a, (D.label x).1 = aGen S a := by
  obtain ⟨z, -, hz⟩ := hπ
  have hq := not_isZDart_of_noneOf (κ := isQ S) (by rw [hz]; exact omegaWord_noneOf_q S z) hx
  have ht := not_isZDart_of_noneOf (κ := isT S) (by rw [hz]; exact omegaWord_noneOf_t S z) hx
  rcases hl : (D.label x).1 with q | b | t
  · exact absurd (show isQ S (D.label x).1 = true by rw [hl]; rfl) hq
  · exact ⟨b, rfl⟩
  · exact absurd (show isT S (D.label x).1 = true by rw [hl]; rfl) ht

/-- An a-band of length `0`: a single a-dart. -/
lemma isABand_zero {a : Y} {x : D.Dart} (hx : D.IsZDart (aLetters S a) x) :
    IsABand D a 0 Fin.elim0 (fun _ => x) :=
  ⟨⟨fun _ => hx, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩

/-- **(MM2) for a-bands of length `0`**: in an M-minimal diagram, two a-cells sharing an edge are
equal. -/
theorem IsMMinimal.eq_of_edge_mem (hM : IsMMinimal Ω D) {π π' : D.Cell}
    (hπ : IsACell (Ω := Ω) D π) (hπ' : IsACell (Ω := Ω) D π') {x : D.Dart}
    (hx : x ∈ D.cellDarts π) (hx' : D.pairing.edge x ∈ D.cellDarts π') : π = π' := by
  obtain ⟨a, ha⟩ := exists_aGen_of_isACell hπ hx
  have hxa : D.IsZDart (aLetters S a) x := by
    show (D.label x).1 ∈ aLetters S a
    rw [ha]
    exact (mem_aLetters (S := S)).mpr rfl
  exact hM.2.2 a 0 _ _ (isABand_zero hxa) π π' hπ hπ' hx hx'

/-- **The (MM1) step of W20 Lemma 8.3(2)** (W25 Lemma 9.1(2)). In an M-minimal diagram over
`M_Ω(S)`, let `T` be a θ-annulus whose inside (side `s`) contains only a-cells. Then every a-cell
inside `T` shares an edge with itself. Otherwise every edge of the cell would start an a-band
crossing `T`, against (MM1): an a-edge towards another a-cell contradicts (MM2), and the region
inside `T` holds only a-cells and the (θ, a)-cells of `T`. -/
theorem IsMMinimal.false_of_aCell_inside (hP : P.rels ⊆ mΩRels S Ω) (hM : IsMMinimal Ω D)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    (hin : ∀ c, CellInsideC hTA.isCellCycle s c → IsACell (Ω := Ω) D c)
    {π : D.Cell} (hπ : CellInsideC hTA.isCellCycle s π)
    (hglue : ∀ x ∈ D.cellDarts π, D.pairing.edge x ∉ D.cellDarts π) : False := by
  have hC := hTA.isCellCycle
  have hπa := hin π hπ
  have hall : ∀ x ∈ D.cellDarts π, StartsCrossing D x cT := by
    intro x hx
    have hg : ∀ j : Fin M, yT j.succ ≠ x := by
      intro j h
      have heq : cT j = π := D.cell_eq_of_mem _ _ _ (h ▸ hC.mem j) hx
      rw [← heq] at hπ
      exact hC.not_cellInside_cell s j hπ
    have he : ∀ j : Fin M, D.pairing.edge (yT j.succ) ≠ x := by
      intro j h
      have heq : cT (finRotate M j) = π := D.cell_eq_of_mem _ _ _ (h ▸ hC.mem_edge j) hx
      rw [← heq] at hπ
      exact hC.not_cellInside_cell s _ hπ
    obtain ⟨h1, -, -⟩ := hC.side_edge (hπ x hx) hg he
    have hno : D.pairing.edge x ∉ D.outside := fun ho => hs _ ho h1
    obtain ⟨c', hc'⟩ := D.exists_cell _ hno
    obtain ⟨a, ha⟩ := exists_aGen_of_isACell hπa hx
    have hxa : D.IsZDart (aLetters S a) x := by
      show (D.label x).1 ∈ aLetters S a
      rw [ha]
      exact (mem_aLetters (S := S)).mpr rfl
    by_cases hcyc : ∃ j, cT j = c'
    · obtain ⟨j, rfl⟩ := hcyc
      obtain ⟨r, i, b, hb, hrel⟩ := isTACell_tAnnulus hP hM.1 hTA j
      have hab : b = a := by
        by_contra hne
        exact not_isZDart_of_noneOf (κ := isLetter S a)
          (by rw [hrel]; exact thetaAWord_noneOf_a S r i hne) hc' (isZDart_edge.mpr hxa)
      subst hab
      have hbc : D.IsBandCell (aLetters S b) (cT j) :=
        isBandCell_of_twoOf (κ := isLetter S b) (by rw [hrel]; exact thetaAWord_twoOf_a S r i b)
      obtain ⟨y', hy'⟩ := hbc.exists_step hc' hxa
      refine ⟨b, 1, fun _ => cT j, ![x, y'], ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl, 0, j, rfl⟩
      · intro k
        fin_cases k
        · exact hxa
        · exact hy'.isZ'
      · intro k
        fin_cases k
        simpa using hy'
      · intro k k' _
        exact Subsingleton.elim k k'
      · intro _
        exact ⟨r, i, b, hb, hrel⟩
    · exfalso
      push Not at hcyc
      have hc'in : CellInsideC hC s c' := fun z hz =>
        (side_iff_of_components _ (hC.components_of_not_mem hcyc hc' hz)).mp h1
      have := hM.eq_of_edge_mem hπa (hin c' hc'in) hx hc'
      subst this
      exact hglue x hx hc'
  have h1 := hM.2.1 π hπa M cT yT hTA.1
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using hall x hx)] at h1
  have := List.length_pos_of_ne_nil (D.cellDarts_ne_nil π)
  omega

end SDiagram

end

end BurnsideDehn
