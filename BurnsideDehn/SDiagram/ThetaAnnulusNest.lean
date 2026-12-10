/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.MMinimal

/-!
# θ-annuli inside θ-annuli

W20 (Wagner, arXiv:2010.05381) Lemma 8.3(2), W25 (Wagner, arXiv:2509.17841) Lemma 9.1(2). The
proof orders the θ-annuli of a diagram by containment and takes a minimal one, `T`. A (θ, a)-cell
inside `T` lies on a maximal θ-band that cannot cross `T`, so it is a θ-annulus inside `T`
(`exists_tAnnulus_inside_tAnnulus`): a θ-band that enters a cell of `T` through a θ-edge is a
segment of `T`. Hence, for an innermost `T` (no cell with a θ-edge inside), every cell inside `T` is
an a-cell (`isACell_inside_of_innermost`, using part (1)), and the (MM1) step applies
(`IsMMinimal.false_of_innermost`).

## Main results

* `BurnsideDehn.SDiagram.exists_tAnnulus_inside_tAnnulus`: a cell with a θ-edge inside a θ-annulus
  lies on a θ-annulus all of whose cells are inside the first one.
* `BurnsideDehn.SDiagram.isACell_inside_of_innermost`: inside an innermost θ-annulus all cells are
  a-cells.
* `BurnsideDehn.SDiagram.IsMMinimal.false_of_innermost`: W20 Lemma 8.3(2) for an innermost
  θ-annulus with a cell inside that shares no edge with itself.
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

omit [DecidableEq Y] in
/-- The θ-edges of a cell of a θ-annulus are edges of the annulus. -/
lemma tAnnulus_tDart_path {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) (j : Fin M) {z : D.Dart}
    (hz : z ∈ D.cellDarts (cT j)) (hzt : D.IsZDart (tLetters S) z) :
    (∃ j' : Fin M, yT j'.succ = z) ∨ ∃ j' : Fin M, D.pairing.edge (yT j'.succ) = z := by
  rcases (hTA.1.step j).only z hz hzt with h | h
  · right
    refine ⟨(finRotate M).symm j, ?_⟩
    rw [h, hTA.edge_castSucc_eq]
  · exact Or.inl ⟨j, h.symm⟩

omit [DecidableEq Y] in
/-- A θ-band that leaves a cell inside a θ-annulus through an edge off the annulus never enters a
cell of the annulus. -/
lemma not_enter_tAnnulus {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {N : ℕ} {cA : Fin N → D.Cell}
    {yA : Fin (N + 1) → D.Dart} (hB : D.IsBand (tLetters S) N cA yA) {q : ℕ} (hq : q < N)
    (hg : ∀ j : Fin M, yT j.succ ≠ yA ⟨q, by omega⟩)
    (he : ∀ j : Fin M, D.pairing.edge (yT j.succ) ≠ yA ⟨q, by omega⟩) (j : Fin M) :
    cT j ≠ cA ⟨q, hq⟩ := by
  intro hj
  have hz : D.pairing.edge (yA ⟨q, by omega⟩) ∈ D.cellDarts (cT j) := hj ▸ (hB.step ⟨q, hq⟩).mem
  rcases tAnnulus_tDart_path hTA j hz (isZDart_edge.mpr (hB.isZ _)) with ⟨j', h⟩ | ⟨j', h⟩
  · exact he j' (by rw [h, D.pairing.edge_edge])
  · exact hg j' (D.pairing.edge.injective h)

omit [DecidableEq Y] in
/-- A θ-annulus whose first cell is inside a θ-annulus `T` has all its cells inside `T`. -/
lemma tAnnulus_inside_of_first {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool} {N : ℕ} {cA : Fin N → D.Cell}
    {yA : Fin (N + 1) → D.Dart} (hA : D.IsAnnulus (tLetters S) N cA yA)
    (h0 : CellInsideC hTA.isCellCycle s (cA ⟨0, hA.2.1⟩)) :
    ∀ i, CellInsideC hTA.isCellCycle s (cA i) := by
  have hC := hTA.isCellCycle
  have hB := hA.1
  have hN := hA.2.1
  have hy1 : yA ⟨0 + 1, by omega⟩ ∈ D.cellDarts (cA ⟨0, hN⟩) := (hB.step ⟨0, hN⟩).mem'
  have hoff0 : ∀ j, cT j ≠ cA ⟨0, hN⟩ := fun j h => hC.not_cellInside_cell s j (h ▸ h0)
  obtain ⟨hg1, he1⟩ := hC.not_path_of_not_mem hoff0 hy1
  have hside1 := h0 _ hy1
  have hnoT : ∀ r (hr : r < N) j, cT j ≠ cA ⟨r, hr⟩ := by
    by_contra hcon
    push Not at hcon
    classical
    obtain ⟨q, ⟨hq, j, hj⟩, hmin⟩ : ∃ q, (∃ hq : q < N, ∃ j, cT j = cA ⟨q, hq⟩) ∧
        ∀ q' < q, ¬ ∃ hq' : q' < N, ∃ j, cT j = cA ⟨q', hq'⟩ :=
      ⟨Nat.find hcon, Nat.find_spec hcon, fun q' h => Nat.find_min hcon h⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hoff0 j hj
    obtain ⟨-, h2, h3⟩ := hC.walk_side hB (p := 0 + 1) (by omega) hside1 hg1 he1 q (by omega)
      (by omega) (fun r' h' _ hr' j' hj' => hmin r' hr' ⟨h', j', hj'⟩)
    exact not_enter_tAnnulus hTA hB hq h2 h3 j hj
  intro i
  obtain ⟨h1, -, -⟩ := hC.walk_side hB (p := 0 + 1) (by omega) hside1 hg1 he1 (i.val + 1)
    (by omega) (by omega) (fun r' h' _ _ => hnoT r' h')
  have hmem : yA ⟨i.val + 1, by omega⟩ ∈ D.cellDarts (cA i) := (hB.step i).mem'
  exact fun z hz =>
    (side_iff_of_components _ (hC.components_of_not_mem (fun j => hnoT i.val i.isLt j) hmem hz)).mp h1

/-- **A cell with a θ-edge inside a θ-annulus lies on a θ-annulus inside it** (from the proof of
W20 Lemma 8.3(2)): if `c` lies inside the θ-annulus `T` (on a side `s` free of contour darts) and
has a θ-edge, then the θ-band through `c` is a θ-annulus all of whose cells are inside `T`. -/
theorem exists_tAnnulus_inside_tAnnulus (hP : IsSPres S P) {M : ℕ} {cT : Fin M → D.Cell}
    {yT : Fin (M + 1) → D.Dart} (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    {c : D.Cell} (hc : CellInsideC hTA.isCellCycle s c) {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hxt : D.IsZDart (tLetters S) x) :
    ∃ (N : ℕ) (cA : Fin N → D.Cell) (yA : Fin (N + 1) → D.Dart),
      D.IsAnnulus (tLetters S) N cA yA ∧ (∃ i, cA i = c) ∧
        ∀ i, CellInsideC hTA.isCellCycle s (cA i) := by
  have hC := hTA.isCellCycle
  have hbc := hP.forall_isBandCell_t c x hx hxt
  obtain ⟨y', hy'⟩ := hbc.exists_step (y := D.pairing.edge x)
    (by rw [D.pairing.edge_edge]; exact hx) (isZDart_edge.mpr hxt)
  have hB1 : D.IsBand (tLetters S) 1 (fun _ => c) ![D.pairing.edge x, y'] := by
    refine ⟨fun k => ?_, fun k => ?_, fun k k' _ => Subsingleton.elim k k'⟩
    · fin_cases k
      · exact isZDart_edge.mpr hxt
      · exact hy'.isZ'
    · fin_cases k
      simpa using hy'
  obtain ⟨N, cA, yA, off, hoff, hMA, hcA⟩ := IsBand.exists_maximal_or_annulus hB1
  have hc0 : c = cA ⟨off, by omega⟩ := by simpa using hcA 0
  have hB : D.IsBand (tLetters S) N cA yA := hMA.elim (fun h => h.1) (fun h => h.1)
  rcases hMA with hM | hA
  · exfalso
    have hy1 : yA ⟨off + 1, by omega⟩ ∈ D.cellDarts c := by
      rw [hc0]
      exact (hB.step ⟨off, by omega⟩).mem'
    have hoffc : ∀ j, cT j ≠ c := fun j h => hC.not_cellInside_cell s j (h ▸ hc)
    obtain ⟨hg1, he1⟩ := hC.not_path_of_not_mem hoffc hy1
    obtain ⟨-, hl⟩ := hM.ends_on_contour hP.forall_isBandCell_t
    obtain ⟨q, hq, -, ⟨j, hj⟩, -, -, hg, he⟩ :=
      hC.exists_hit hs hB hl (p := off + 1) (by omega) (hc _ hy1) hg1 he1
    refine not_enter_tAnnulus hTA hB hq (fun j' h => he j' ?_) (fun j' h => hg j' ?_) j hj
    · rw [h]
    · rw [← h, D.pairing.edge_edge]
  · have hR := hA.rotate off
    have hR0 : cA ⟨(0 + off) % N, Nat.mod_lt _ hA.2.1⟩ = c := by
      rw [hc0]
      exact congrArg cA (Fin.ext (by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)))
    refine ⟨N, _, _, hR, ⟨⟨0, hA.2.1⟩, hR0⟩, tAnnulus_inside_of_first hTA hR ?_⟩
    show CellInsideC hTA.isCellCycle s (cA ⟨(0 + off) % N, Nat.mod_lt _ hA.2.1⟩)
    rw [hR0]
    exact hc

/-- **Inside an innermost θ-annulus all cells are a-cells** (W20 Lemma 8.3(2), first step): over
`M_Ω(S)`, in a dipole-free diagram, if no cell inside the θ-annulus `T` has a θ-edge, then every
cell inside `T` is an a-cell. If some cell inside `T` has a θ-edge, `exists_tAnnulus_inside_tAnnulus`
gives a θ-annulus inside `T`. -/
theorem isACell_inside_of_innermost (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    (hinner : ∀ c, CellInsideC hTA.isCellCycle s c → ∀ x ∈ D.cellDarts c,
      ¬ D.IsZDart (tLetters S) x)
    {c : D.Cell} (hc : CellInsideC hTA.isCellCycle s c) : IsACell (Ω := Ω) D c := by
  rcases cell_cases hP c with h | ⟨r, i, a, -, h⟩ | h
  · exact absurd h (lemma_9_1_one hP hD hTA hs (Or.inr hc))
  · exfalso
    obtain ⟨u, hu, -, -, -, hut, -⟩ := isBandCell_of_twoOf (D := D) (κ := isT S) (c := c)
      (by rw [h]; exact thetaAWord_twoOf_t S r i a)
    exact hinner c hc u hu hut
  · exact h

/-- **W20 Lemma 8.3(2) (W25 Lemma 9.1(2)) for an innermost θ-annulus**: in an M-minimal diagram
over `M_Ω(S)`, a θ-annulus `T` with no cell with a θ-edge inside it (on a side `s` free of contour
darts) has no cell inside it that shares no edge with itself. -/
theorem IsMMinimal.false_of_innermost (hP : P.rels ⊆ mΩRels S Ω) (hM : IsMMinimal Ω D)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    (hinner : ∀ c, CellInsideC hTA.isCellCycle s c → ∀ x ∈ D.cellDarts c,
      ¬ D.IsZDart (tLetters S) x)
    {π : D.Cell} (hπ : CellInsideC hTA.isCellCycle s π)
    (hglue : ∀ x ∈ D.cellDarts π, D.pairing.edge x ∉ D.cellDarts π) : False :=
  hM.false_of_aCell_inside hP hTA hs
    (fun _ hc => isACell_inside_of_innermost hP hM.1 hTA hs hinner hc) hπ hglue

end SDiagram

end

end BurnsideDehn
