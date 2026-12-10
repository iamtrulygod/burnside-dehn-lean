/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliCycle

/-!
# Bigons of cells and walks along bands

Tools for the `(θ, q)`-annuli of W25 Lemma 7.1 and W20 Lemma 6.1, for a general cycle of cells
`IsCellCycle` (a simple closed path in the dual map):

* `pathBigon_isCellCycle`: a path of cells (for instance a segment of a band, or a segment of a
  cycle of cells) closed up by a band from its last cell back to its first cell is a cycle of cells;
* `IsCellCycle.exists_innerSide`: a cycle of cells in a connected diagram has a side free of
  contour darts;
* `IsCellCycle.exists_hit`: a band leaving a dart on the inner side of a cycle of cells and ending
  on the contour meets a cell of the cycle, and the dart by which it does so lies on the inner side;
* `IsBand.reverse`, `IsBand.exists_extension`: the reverse of a band, and a band ending on the
  contour at both ends containing a given band (if there are no annuli);
* `corner_start`, `corner_end`: the position of a third dart of a band cell relative to the two
  sides of the band, used at the corners of a bigon made of two bands.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u

noncomputable section

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-! ### Sub-arcs and corners -/

/-- If `u` lies strictly between `a` and `b`, the arcs from `u` to `b` and from `a` to `u` are
contained in the arc from `a` to `b`. -/
lemma arc_sub {xs : List D.Dart} (hn : xs.Nodup) {a b u : D.Dart} (ha : a ∈ xs) (hb : b ∈ xs)
    (hab : a ≠ b) (hu : u ∈ arc xs a b) : arc xs u b ⊆ arc xs a b ∧ arc xs a u ⊆ arc xs a b := by
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hu
  have hr := rotate_idxOf_eq_arc hn ha hb hab
  rw [hA] at hr
  constructor
  · have h1 : xs.rotate (xs.idxOf a + (A₁.length + 1)) =
        u :: (A₂ ++ b :: (arc xs b a ++ a :: A₁)) := by
      rw [← List.rotate_rotate, hr]
      have e : a :: (A₁ ++ u :: A₂ ++ b :: arc xs b a) =
          (a :: A₁) ++ (u :: (A₂ ++ b :: arc xs b a)) := by simp
      rw [e, show A₁.length + 1 = (a :: A₁).length from rfl, List.rotate_append_length_eq]
      simp
    rw [arc_eq_of_rotate hn h1, hA]
    intro x hx
    simp [hx]
  · have h2 : xs.rotate (xs.idxOf a) = a :: (A₁ ++ u :: (A₂ ++ b :: arc xs b a)) := by
      rw [hr]
      simp
    rw [arc_eq_of_rotate hn h2, hA]
    intro x hx
    simp [hx]

/-- **A corner at the start.** Let `a`, `b`, `u` be three darts of a face. Either `u` lies on the
side `s` of `(a, b)` and the arc between `u` and `b` on that side is part of it, or `a` lies on the
arc between `u` and `b` on side `s`. -/
lemma corner_start {xs : List D.Dart} (hn : xs.Nodup) {a b u : D.Dart} (ha : a ∈ xs) (hb : b ∈ xs)
    (hu : u ∈ xs) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (s : Bool) :
    (u ∈ (bif s then arc xs b a else arc xs a b) ∧
      (bif s then arc xs b u else arc xs u b) ⊆ (bif s then arc xs b a else arc xs a b)) ∨
      a ∈ (bif s then arc xs b u else arc xs u b) := by
  rcases mem_arc_or hn ha hb hab hu hua hub with h | h
  · cases s
    · exact Or.inl ⟨h, (arc_sub hn ha hb hab h).1⟩
    · exact Or.inr (arc_cyclic hn ha hb hab h).2
  · cases s
    · exact Or.inr (arc_cyclic hn hb ha hab.symm h).1
    · exact Or.inl ⟨h, (arc_sub hn hb ha hab.symm h).2⟩

/-- **A corner at the end.** Let `a`, `b`, `u` be three darts of a face. Either `u` lies on the side
`s` of `(a, b)` and the arc between `a` and `u` on that side is part of it, or `b` lies on the arc
between `a` and `u` on side `s`. -/
lemma corner_end {xs : List D.Dart} (hn : xs.Nodup) {a b u : D.Dart} (ha : a ∈ xs) (hb : b ∈ xs)
    (hu : u ∈ xs) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (s : Bool) :
    (u ∈ (bif s then arc xs b a else arc xs a b) ∧
      (bif s then arc xs u a else arc xs a u) ⊆ (bif s then arc xs b a else arc xs a b)) ∨
      b ∈ (bif s then arc xs u a else arc xs a u) := by
  rcases mem_arc_or hn ha hb hab hu hua hub with h | h
  · cases s
    · exact Or.inl ⟨h, (arc_sub hn ha hb hab h).2⟩
    · exact Or.inr (arc_cyclic hn ha hb hab h).1
  · cases s
    · exact Or.inr (arc_cyclic hn hb ha hab.symm h).2
    · exact Or.inl ⟨h, (arc_sub hn hb ha hab.symm h).1⟩

/-! ### Reversing and extending bands -/

/-- **The reverse of a band.** -/
lemma IsBand.reverse {Z : Set X} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) :
    D.IsBand Z m (fun i => cell i.rev) (fun i => D.pairing.edge (y i.rev)) := by
  refine ⟨fun i => isZDart_edge.mpr (hB.isZ _), fun i => ?_, fun i j h => ?_⟩
  · have hs := hB.step i.rev
    show D.BandStep Z (cell i.rev) (D.pairing.edge (y (Fin.castSucc i).rev))
      (D.pairing.edge (y (Fin.succ i).rev))
    rw [Fin.rev_castSucc, Fin.rev_succ]
    refine ⟨isZDart_edge.mpr hs.isZ', isZDart_edge.mpr hs.isZ, ?_, hs.mem, ?_, ?_, ?_⟩
    · rw [D.pairing.edge_edge]
      exact hs.mem'
    · rw [D.pairing.edge_edge]
      exact fun h => hs.ne h.symm
    · intro z hz hZ
      rw [D.pairing.edge_edge]
      rcases hs.only z hz hZ with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [sign_edge, sign_edge, hs.sign]
  · exact Fin.rev_injective (hB.injective h)

/-- **Extending a band.** If every cell with a `Z`-edge is a band cell and there are no
`Z`-annuli, every `Z`-band is a segment of a `Z`-band starting and ending on the contour. -/
theorem IsBand.exists_extension {Z : Set X}
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    (hno : ∀ m cell y, ¬ D.IsAnnulus Z m cell y) {m : ℕ} {cell : Fin m → D.Cell}
    {y : Fin (m + 1) → D.Dart} (hB : D.IsBand Z m cell y) :
    ∃ (M : ℕ) (cM : Fin M → D.Cell) (yM : Fin (M + 1) → D.Dart) (i₀ : ℕ) (h : i₀ + m ≤ M),
      D.IsBand Z M cM yM ∧ yM 0 ∈ D.outside ∧ D.pairing.edge (yM (Fin.last M)) ∈ D.outside ∧
        ∀ p : Fin m, cell p = cM ⟨i₀ + p, by omega⟩ := by
  obtain ⟨M, cM, yM, i, hM, hyi, hy0, hyl⟩ := exists_maximal hZ hno (hB.isZ 0)
  have key : ∀ p (_ : p ≤ m), ∃ h : i.val + p ≤ M,
      yM ⟨i.val + p, by omega⟩ = y ⟨p, by omega⟩ := by
    intro p
    induction p with
    | zero =>
      intro _
      exact ⟨by have := i.isLt; omega, hyi⟩
    | succ p ih =>
      intro hp
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hs := hB.step ⟨p, by omega⟩
      have hlt : i.val + p < M := by
        rcases Nat.lt_or_ge (i.val + p) M with h | h
        · exact h
        · exfalso
          have he : yM ⟨i.val + p, by omega⟩ = yM (Fin.last M) :=
            congrArg yM (Fin.ext (by simp only [Fin.val_last]; omega))
          have hm := hs.mem
          have h3 : y (Fin.castSucc ⟨p, by omega⟩) = yM (Fin.last M) := by
            rw [← he, h2]
            rfl
          rw [h3] at hm
          exact D.not_mem_outside _ _ hm hyl
      have hsM := hM.1.step ⟨i.val + p, hlt⟩
      have e1 : yM (Fin.castSucc ⟨i.val + p, hlt⟩) = y (Fin.castSucc ⟨p, by omega⟩) := h2
      rw [e1] at hsM
      have e2 := hsM.unique_right hs
      refine ⟨by omega, ?_⟩
      have e3 : (⟨i.val + (p + 1), by omega⟩ : Fin (M + 1)) = Fin.succ ⟨i.val + p, hlt⟩ :=
        Fin.ext (by show i.val + (p + 1) = i.val + p + 1; omega)
      rw [e3]
      exact e2
  obtain ⟨hm, -⟩ := key m le_rfl
  refine ⟨M, cM, yM, i.val, hm, hM.1, hy0, hyl, fun p => ?_⟩
  obtain ⟨h1, h2⟩ := key (p.val + 1) (by omega)
  have hs := hB.step p
  have hsM := hM.1.step ⟨i.val + p, by omega⟩
  have e : yM (Fin.succ ⟨i.val + p, by omega⟩) = y p.succ := h2
  rw [e] at hsM
  exact (hsM.cell_eq hs.mem').symm

/-! ### Bigons: a path of cells closed up by a band -/

section PathBigon

variable {n : ℕ} {cT : Fin (n + 2) → D.Cell} {yT : Fin (n + 3) → D.Dart}

variable (D) in
/-- The cells of the cycle made of the path of cells `f 0, …, f L` followed by a band from `f L`
back to `f 0`. -/
def pathBigonCell (f : ℕ → D.Cell) (L : ℕ) (cT : Fin (n + 2) → D.Cell)
    (i : Fin (L + n + 1)) : D.Cell :=
  if i.val < L then f i.val else bandCellN cT (L + n + 1 - i.val)

variable (D) in
/-- The darts of the cycle `pathBigonCell`. -/
def pathBigonDart (gf : ℕ → D.Dart) (L : ℕ) (yT : Fin (n + 3) → D.Dart)
    (i : Fin (L + n + 1)) : D.Dart :=
  if i.val < L then gf i.val else D.pairing.edge (bandDartN yT (L + n + 1 - i.val))

lemma pathBigonCell_of_lt {f : ℕ → D.Cell} {L : ℕ} (i : Fin (L + n + 1)) (hi : i.val < L) :
    pathBigonCell D f L cT i = f i.val := ite_eq_left hi

lemma pathBigonCell_of_ge {f : ℕ → D.Cell} {L : ℕ} (i : Fin (L + n + 1)) (hi : L ≤ i.val) :
    pathBigonCell D f L cT i = bandCellN cT (L + n + 1 - i.val) := ite_eq_right (by omega)

lemma pathBigonDart_of_lt {gf : ℕ → D.Dart} {L : ℕ} (i : Fin (L + n + 1)) (hi : i.val < L) :
    pathBigonDart D gf L yT i = gf i.val := ite_eq_left hi

lemma pathBigonDart_of_ge {gf : ℕ → D.Dart} {L : ℕ} (i : Fin (L + n + 1)) (hi : L ≤ i.val) :
    pathBigonDart D gf L yT i = D.pairing.edge (bandDartN yT (L + n + 1 - i.val)) :=
  ite_eq_right (by omega)

/-- **A path of cells closed up by a band** is a cycle of cells: the cells `f 0, …, f L`
(`1 ≤ L`), distinct, with darts `gf i ∈ f i` whose reverse lies in `f (i+1)`, none of them a
`Z`-dart, and a `Z`-band from `f 0` to `f L` whose other cells are not cells of the path. -/
theorem pathBigon_isCellCycle {Z : Set X} {f : ℕ → D.Cell} {gf : ℕ → D.Dart} {L : ℕ}
    (hL : 1 ≤ L) (hmem : ∀ i < L, gf i ∈ D.cellDarts (f i))
    (hmem' : ∀ i < L, D.pairing.edge (gf i) ∈ D.cellDarts (f (i + 1)))
    (hinj : ∀ i j, i ≤ L → j ≤ L → f i = f j → i = j)
    (hne : ∀ i j, i < L → j < L → D.pairing.edge (gf i) ≠ gf j)
    (hgZ : ∀ i < L, ¬ D.IsZDart Z (gf i))
    (hT : D.IsBand Z (n + 2) cT yT) (hT0 : cT 0 = f 0) (hTl : cT (Fin.last _) = f L)
    (hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ L → cT ⟨p, hp⟩ ≠ f j) :
    D.IsCellCycle (L + n + 1) (pathBigonCell D f L cT) (pathBigonDart D gf L yT) := by
  have hcl : bandCellN cT (n + 1) = f L := by
    rw [bandCellN_eq (n + 1) (by omega)]
    exact hTl
  have hc0 : bandCellN cT 0 = f 0 := by
    rw [bandCellN_eq 0 (by omega)]
    exact hT0
  have hmidN : ∀ p, 0 < p → p < n + 1 → ∀ j, j ≤ L → bandCellN cT p ≠ f j := by
    intro p hp hp' j hj
    rw [bandCellN_eq p (by omega)]
    exact hmid p _ hp hp' j hj
  refine ⟨by omega, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · -- mem
    by_cases hi : i.val < L
    · rw [pathBigonDart_of_lt i hi, pathBigonCell_of_lt i hi]
      exact hmem _ hi
    · rw [pathBigonDart_of_ge i (by omega), pathBigonCell_of_ge i (by omega)]
      exact (hT.stepN _ (by omega)).mem
  · -- mem_edge
    have hv := val_finRotate i
    by_cases hlast : i.val + 1 < L + n + 1
    · rw [Nat.mod_eq_of_lt hlast] at hv
      by_cases hi : i.val < L
      · rw [pathBigonDart_of_lt i hi]
        by_cases hi' : i.val + 1 < L
        · rw [pathBigonCell_of_lt _ (by omega), hv]
          exact hmem' _ hi
        · rw [pathBigonCell_of_ge _ (by omega), hv, show L + n + 1 - (i.val + 1) = n + 1 by omega,
            hcl]
          have h := hmem' _ hi
          rwa [show i.val + 1 = L by omega] at h
      · rw [pathBigonDart_of_ge i (by omega), pathBigonCell_of_ge _ (by omega), hv,
          D.pairing.edge_edge]
        have h := (hT.stepN (L + n + 1 - (i.val + 1)) (by omega)).mem'
        rwa [show L + n + 1 - (i.val + 1) + 1 = L + n + 1 - i.val by omega] at h
    · have h0 : (finRotate (L + n + 1) i).val = 0 := by
        rw [hv, show i.val + 1 = L + n + 1 by omega, Nat.mod_self]
      rw [pathBigonDart_of_ge i (by omega), pathBigonCell_of_lt _ (by omega), h0,
        D.pairing.edge_edge, ← hc0, show L + n + 1 - i.val = 0 + 1 by omega]
      exact (hT.stepN 0 (by omega)).mem'
  · -- injective
    apply Fin.ext
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [pathBigonCell_of_lt i hi, pathBigonCell_of_lt j hj] at hij
      exact hinj _ _ (by omega) (by omega) hij
    · rw [pathBigonCell_of_lt i hi, pathBigonCell_of_ge j (by omega)] at hij
      by_cases hp : L + n + 1 - j.val = n + 1
      · rw [hp, hcl] at hij
        have := hinj _ _ (by omega) le_rfl hij
        omega
      · exact absurd hij.symm (hmidN _ (by omega) (by omega) _ (by omega))
    · rw [pathBigonCell_of_ge i (by omega), pathBigonCell_of_lt j hj] at hij
      by_cases hp : L + n + 1 - i.val = n + 1
      · rw [hp, hcl] at hij
        have := hinj _ _ le_rfl (by omega) hij
        omega
      · exact absurd hij (hmidN _ (by omega) (by omega) _ (by omega))
    · rw [pathBigonCell_of_ge i (by omega), pathBigonCell_of_ge j (by omega),
        bandCellN_eq _ (by omega), bandCellN_eq _ (by omega)] at hij
      have := congrArg Fin.val (hT.injective hij)
      simp only at this
      omega
  · -- edge_ne
    intro h
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [pathBigonDart_of_lt i hi, pathBigonDart_of_lt j hj] at h
      exact hne _ _ hi hj h
    · rw [pathBigonDart_of_lt i hi, pathBigonDart_of_ge j (by omega)] at h
      have h1 := D.pairing.edge.injective h
      have h2 : D.IsZDart Z (bandDartN yT (L + n + 1 - j.val)) := by
        rw [bandDartN_eq _ (by omega)]
        exact hT.isZ _
      rw [← h1] at h2
      exact hgZ _ hi h2
    · rw [pathBigonDart_of_ge i (by omega), pathBigonDart_of_lt j hj, D.pairing.edge_edge] at h
      have h1 : D.IsZDart Z (bandDartN yT (L + n + 1 - i.val)) := by
        rw [bandDartN_eq _ (by omega)]
        exact hT.isZ _
      rw [h] at h1
      exact hgZ _ hj h1
    · rw [pathBigonDart_of_ge i (by omega), pathBigonDart_of_ge j (by omega), D.pairing.edge_edge,
        bandDartN_eq _ (by omega), bandDartN_eq _ (by omega)] at h
      exact hT.edge_ne _ _ h.symm

/-- The incoming dart of the cycle `pathBigonCell` at a cell `0 < i ≤ L` of the path. -/
lemma pathBigon_inDart {gf : ℕ → D.Dart} {L : ℕ}
    (i : Fin (L + n + 1)) (hi : 0 < i.val) (hiL : i.val ≤ L) :
    inDart D (pathBigonDart D gf L yT) i = D.pairing.edge (gf (i.val - 1)) := by
  have hv := val_finRotate_symm_of_pos i hi
  rw [inDart, pathBigonDart_of_lt _ (by omega), hv]

/-- The incoming dart of the cycle `pathBigonCell` at its first cell is the band's dart. -/
lemma pathBigon_inDart_zero {gf : ℕ → D.Dart} {L : ℕ} (i : Fin (L + n + 1)) (hi : i.val = 0) :
    inDart D (pathBigonDart D gf L yT) i = yT ⟨1, by omega⟩ := by
  have hv := val_finRotate_symm_zero i hi
  rw [inDart, pathBigonDart_of_ge _ (by omega), hv, D.pairing.edge_edge,
    show L + n + 1 - (L + n + 1 - 1) = 1 by omega, bandDartN_eq _ (by omega)]

/-- The incoming dart of the cycle `pathBigonCell` at a cell of the band beyond the path. -/
lemma pathBigon_inDart_band {gf : ℕ → D.Dart} {L : ℕ} (i : Fin (L + n + 1)) (hi : L < i.val) :
    inDart D (pathBigonDart D gf L yT) i = bandDartN yT (L + n + 2 - i.val) := by
  have hv := val_finRotate_symm_of_pos i (by omega)
  rw [inDart, pathBigonDart_of_ge _ (by omega), hv, D.pairing.edge_edge,
    show L + n + 1 - (i.val - 1) = L + n + 2 - i.val by omega]

/-- The `i`-th side of the cycle `pathBigonCell`, `0 < i < L`. -/
lemma pathBigon_cycleArc {f : ℕ → D.Cell} {gf : ℕ → D.Dart} {L : ℕ}
    (i : Fin (L + n + 1)) (hi : 0 < i.val) (hiL : i.val < L) (s : Bool) :
    cycleArc D (pathBigonCell D f L cT) (pathBigonDart D gf L yT) s i =
      bif s then arc (D.cellDarts (f i.val)) (gf i.val) (D.pairing.edge (gf (i.val - 1)))
      else arc (D.cellDarts (f i.val)) (D.pairing.edge (gf (i.val - 1))) (gf i.val) := by
  cases s <;>
    simp only [cycleArc_false, cycleArc_true, pathBigon_inDart i hi hiL.le,
      pathBigonCell_of_lt i hiL, pathBigonDart_of_lt i hiL, Bool.cond_false, Bool.cond_true]

end PathBigon

/-! ### Cycles of cells: inside, inner side, walks -/

variable {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}

/-- The cell `c` lies on side `s` of the cycle of cells. -/
def CellInsideC (hC : D.IsCellCycle K cell g) (s : Bool) (c : D.Cell) : Prop :=
  ∀ x ∈ D.cellDarts c, Side hC.dualPath s (Sum.inl x)

/-- The cells of a cycle lie on neither side of it. -/
theorem IsCellCycle.not_cellInside_cell (hC : D.IsCellCycle K cell g) (s : Bool) (i : Fin K) :
    ¬ CellInsideC hC s (cell i) := by
  intro h
  have h1 := h _ (hC.mem i)
  have h2 := (side_iff_of_components hC.dualPath (cut_components_g hC.dualPath i)).mp h1
  rw [side_inr_iff _ dual_genusZero'] at h2
  have h3 := h _ (hC.mem_inDart i)
  have h4 := (side_iff_of_components hC.dualPath
    (cut_components_edge hC.dualPath ((finRotate K).symm i))).mp h3
  rw [side_inr_iff _ dual_genusZero'] at h4
  rw [← h2] at h4
  exact Bool.noConfusion h4

/-- Every cycle of cells of a connected diagram with nonempty contour has a side free of contour
darts. -/
theorem IsCellCycle.exists_innerSide (hC : D.IsCellCycle K cell g)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ []) :
    ∃ s, ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o) := by
  obtain ⟨o, hom⟩ := List.exists_mem_of_ne_nil _ ho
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
  have hc : (dual D.pairing).components o (g ⟨0, hC.pos⟩) := by
    rw [dual_components_iff]
    exact hconn _ _
  rcases side_or hC.dualPath hc with h | h
  · refine ⟨false, fun o' ho' h' => ?_⟩
    exact not_side_both hC.dualPath dual_genusZero'
      ((side_iff_of_components _ (hsame o' ho')).mp h) h'
  · refine ⟨true, fun o' ho' h' => ?_⟩
    exact not_side_both hC.dualPath dual_genusZero'
      ((side_iff_of_components _ (hsame o' ho')).mp h) h'

/-- A dart of a cell of the cycle, other than its two darts on the cycle, on side `s` lies on the
`s`-side arc of its cell. -/
theorem IsCellCycle.mem_cycleArc_of_side (hC : D.IsCellCycle K cell g) {s : Bool} {i : Fin K}
    {x : D.Dart} (hx : x ∈ D.cellDarts (cell i)) (hxu : x ≠ inDart D g i) (hxv : x ≠ g i)
    (hs : Side hC.dualPath s (Sum.inl x)) : x ∈ cycleArc D cell g s i := by
  have hn := (D.cellDarts_isBoundary (cell i)).nodup
  rcases mem_arc_or hn (hC.mem_inDart i) (hC.mem i) (hC.edge_ne _ _) hx hxu hxv with h | h
  · have h' : x ∈ cycleArc D cell g false i := h
    cases s
    · exact h'
    · exact (not_side_both hC.dualPath dual_genusZero' (hC.side_cycleArc false i h') hs).elim
  · have h' : x ∈ cycleArc D cell g true i := h
    cases s
    · exact (not_side_both hC.dualPath dual_genusZero' (hC.side_cycleArc true i h') hs).elim
    · exact h'

/-- **Walking along a band.** A band leaving a dart on the inner side `s` of a cycle of cells, off
the cycle, and ending on the contour meets a cell of the cycle; until it does, its cells lie on side
`s`, and it enters that cell through a dart on side `s` off the cycle. -/
theorem IsCellCycle.exists_hit (hC : D.IsCellCycle K cell g) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o)) {Z : Set X} {M : ℕ}
    {cM : Fin M → D.Cell} {yM : Fin (M + 1) → D.Dart} (hB : D.IsBand Z M cM yM)
    (hend : D.pairing.edge (yM (Fin.last M)) ∈ D.outside) {p : ℕ} (hp : p ≤ M)
    (hside : Side hC.dualPath s (Sum.inl (yM ⟨p, by omega⟩)))
    (hg : ∀ j, g j ≠ yM ⟨p, by omega⟩) (he : ∀ j, D.pairing.edge (g j) ≠ yM ⟨p, by omega⟩) :
    ∃ q, ∃ hq : q < M, p ≤ q ∧ (∃ j, cell j = cM ⟨q, hq⟩) ∧
      (∀ r (hr : r < M), p ≤ r → r < q → CellInsideC hC s (cM ⟨r, hr⟩)) ∧
        Side hC.dualPath s (Sum.inl (D.pairing.edge (yM ⟨q, by omega⟩))) ∧
          (∀ j, g j ≠ D.pairing.edge (yM ⟨q, by omega⟩)) ∧
            ∀ j, D.pairing.edge (g j) ≠ D.pairing.edge (yM ⟨q, by omega⟩) := by
  classical
  have walk : ∀ r, p ≤ r → ∀ hr : r ≤ M,
      (∀ r' (h' : r' < M), p ≤ r' → r' < r → ∀ j, cell j ≠ cM ⟨r', h'⟩) →
      Side hC.dualPath s (Sum.inl (yM ⟨r, by omega⟩)) ∧ (∀ j, g j ≠ yM ⟨r, by omega⟩) ∧
        ∀ j, D.pairing.edge (g j) ≠ yM ⟨r, by omega⟩ := by
    intro r hpr
    induction r with
    | zero =>
      intro _ _
      have h0 : p = 0 := by omega
      subst h0
      exact ⟨hside, hg, he⟩
    | succ r ih =>
      intro hr hcells
      rcases Nat.eq_or_lt_of_le hpr with h | h
      · subst h
        exact ⟨hside, hg, he⟩
      · obtain ⟨h1, h2, h3⟩ := ih (by omega) (by omega)
          (fun r' h' a b => hcells r' h' a (by omega))
        have hs1 := (side_iff_of_components _ (hC.components_edge h2 h3)).mp h1
        have hst := hB.step ⟨r, by omega⟩
        have hoff : ∀ j, cell j ≠ cM ⟨r, by omega⟩ := hcells r (by omega) (by omega) (by omega)
        have hem : D.pairing.edge (yM ⟨r, by omega⟩) ∈ D.cellDarts (cM ⟨r, by omega⟩) := hst.mem
        have hnext : yM ⟨r + 1, by omega⟩ ∈ D.cellDarts (cM ⟨r, by omega⟩) := hst.mem'
        exact ⟨(side_iff_of_components _ (hC.components_of_not_mem hoff hem hnext)).mp hs1,
          hC.not_path_of_not_mem hoff hnext⟩
  by_cases hex : ∃ q, ∃ hq : q < M, p ≤ q ∧ ∃ j, cell j = cM ⟨q, hq⟩
  · obtain ⟨hq, hpq, hj⟩ := Nat.find_spec hex
    have hmin : ∀ r' (h' : r' < M), p ≤ r' → r' < Nat.find hex → ∀ j, cell j ≠ cM ⟨r', h'⟩ :=
      fun r' h' h1 h2 j hj' => Nat.find_min hex h2 ⟨h', h1, j, hj'⟩
    obtain ⟨h1, h2, h3⟩ := walk (Nat.find hex) hpq (by omega) hmin
    refine ⟨Nat.find hex, hq, hpq, hj, ?_, (side_iff_of_components _ (hC.components_edge h2 h3)).mp h1,
      fun j hj' => h3 j (by rw [hj', D.pairing.edge_edge]),
      fun j hj' => h2 j (D.pairing.edge.injective hj')⟩
    intro r hr hpr hrq x hx
    obtain ⟨k1, k2, k3⟩ := walk r hpr (by omega) (fun r' h' a _ => hmin r' h' a (by omega))
    have hs1 := (side_iff_of_components _ (hC.components_edge k2 k3)).mp k1
    exact (side_iff_of_components _
      (hC.components_of_not_mem (hmin r hr hpr hrq) (hB.step ⟨r, hr⟩).mem hx)).mp hs1
  · exfalso
    have hall : ∀ r' (h' : r' < M), p ≤ r' → r' < M → ∀ j, cell j ≠ cM ⟨r', h'⟩ :=
      fun r' h' a _ j hj => hex ⟨r', h', a, j, hj⟩
    obtain ⟨h1, h2, h3⟩ := walk M hp le_rfl hall
    exact hs _ hend ((side_iff_of_components _ (hC.components_edge h2 h3)).mp h1)

end Diagram

end

end BurnsideDehn
