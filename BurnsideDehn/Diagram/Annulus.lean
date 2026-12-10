/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Band

/-!
# The inside of an annulus and innermost annuli

A `Z`-annulus `Π₁, …, Πₘ` is a simple closed path in the dual map (vertices = cells, faces =
vertices of the diagram), crossing the edges `e₁, …, eₘ`. Cutting the dual map along it separates
the cells off the annulus into two sides (`BurnsideDehn.MapCut.cut_not_components`); the inside of
the annulus is the side not containing the exterior face.

The generic part of the innermost-annulus argument used for W20 Lemma 6.1 and W25 Lemma 7.1 (and
W20 Lemmas 8.1, 8.3): if every cell with a `Z`-edge has exactly two of them, with opposite signs,
a `Z`-band entering the inside of a `Z`-annulus never leaves it, so it closes up to a `Z`-annulus
inside; the inside of the new annulus is strictly contained in the inside of the old one. Hence a
diagram with a `Z`-annulus has an innermost one, with no `Z`-edge on any cell inside it.

## Main definitions

* `BurnsideDehn.MapCut.dual`: the dual of a combinatorial map.
* `BurnsideDehn.MapCut.Side`: the sides of a simple closed path.
* `BurnsideDehn.Diagram.IsAnnulus.dualPath`: an annulus as a simple closed path in the dual map.
* `BurnsideDehn.Diagram.CellInside`, `BurnsideDehn.Diagram.InnerSide`: cells inside an annulus.

## Main results

* `BurnsideDehn.MapCut.nest`: nested simple closed paths.
* `BurnsideDehn.Diagram.IsAnnulus.exists_innerSide`: every annulus of a connected diagram with
  nonempty contour has an inside.
* `BurnsideDehn.Diagram.IsAnnulus.cellInside_edge`: crossing a `Z`-edge from a cell inside an
  annulus leads to a cell inside the annulus.
* `BurnsideDehn.Diagram.IsAnnulus.exists_annulus_inside`: a `Z`-edge inside a `Z`-annulus lies on
  a `Z`-annulus inside it.
* `BurnsideDehn.Diagram.IsAnnulus.cellInside_mono`: an annulus inside another has a smaller inside.
* `BurnsideDehn.Diagram.exists_innermost`: existence of an innermost `Z`-annulus.
* `BurnsideDehn.Diagram.no_annulus_of_innermost`: the generic form of "no `Z`-annuli".
* `BurnsideDehn.Diagram.exists_maximal`: without `Z`-annuli, every `Z`-edge lies on a maximal
  `Z`-band, which starts and ends on the contour.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

noncomputable section

namespace MapCut

section Dual
variable {D : Type*} [DecidableEq D] [Fintype D] (M : PictureMap D)

/-- The dual map: the faces of `dual M` are the vertices of `M` and its vertices are the faces of
`M`; the edges are the same. -/
def dual : PictureMap D where
  face := M.vertex
  edge := M.edge
  edge_sq := M.edge_sq
  edge_ne := M.edge_ne

lemma dual_vertex : (dual M).vertex = M.face := by
  change M.face * M.edge * M.edge = M.face
  rw [mul_assoc, M.edge_sq, mul_one]

lemma dual_components : (dual M).components = M.components := by
  apply le_antisymm
  · apply (dual M).components_le
    · intro x
      exact M.vertex_le_components SameCycle.rfl.apply_right
    · intro x
      exact M.edge_le_components SameCycle.rfl.apply_right
  · apply M.components_le
    · intro x
      have h := (dual M).vertex_le_components (SameCycle.rfl (x := x)).apply_right
      rwa [dual_vertex] at h
    · intro x
      exact (dual M).edge_le_components SameCycle.rfl.apply_right

variable {M}

theorem dual_genusZero (hM : M.GenusZero) : (dual M).GenusZero := by
  change M.euler = _ at hM
  change (dual M).euler = _
  rw [dual_components]
  unfold PictureMap.euler at hM ⊢
  rw [dual_vertex]
  change cycles M.face + cycles M.vertex - _ = _
  rw [← hM]
  ring

end Dual

section Side
variable {D : Type*} [DecidableEq D] [Fintype D] {M : PictureMap D} {k : ℕ} {g : Fin k → D}
  (hγ : SimpleClosedPath M k g)

/-- The dart `z` of the cut lies on side `s` of the path. -/
def Side (s : Bool) (z : D ⊕ Bool × Fin k) : Prop :=
  (cut hγ).components z (Sum.inr (s, ⟨0, hγ.pos⟩))

lemma side_iff_of_components {s : Bool} {z z' : D ⊕ Bool × Fin k}
    (h : (cut hγ).components z z') : Side hγ s z ↔ Side hγ s z' :=
  ⟨fun hz => (cut hγ).components.trans' ((cut hγ).components.symm' h) hz,
    fun hz => (cut hγ).components.trans' h hz⟩

lemma side_inr_iff (hM : M.GenusZero) (s b : Bool) (i : Fin k) :
    Side hγ s (Sum.inr (b, i)) ↔ b = s := by
  constructor
  · intro h
    by_contra hbs
    cases s <;> cases b
    · exact hbs rfl
    · exact cut_not_components hγ hM i ⟨0, hγ.pos⟩ h
    · exact cut_not_components hγ hM ⟨0, hγ.pos⟩ i ((cut hγ).components.symm' h)
    · exact hbs rfl
  · rintro rfl
    exact cut_components_inr hγ b i _

lemma not_side_both (hM : M.GenusZero) {s : Bool} {z : D ⊕ Bool × Fin k}
    (h₁ : Side hγ s z) (h₂ : Side hγ (!s) z) : False := by
  have h := (cut hγ).components.trans' ((cut hγ).components.symm' h₁) h₂
  have h' : Side hγ s (Sum.inr (!s, ⟨0, hγ.pos⟩)) := (cut hγ).components.symm' h
  rw [side_inr_iff hγ hM] at h'
  cases s <;> exact Bool.noConfusion h'

lemma side_or {y : D} {i : Fin k} (hy : M.components y (g i)) :
    Side hγ true (Sum.inl y) ∨ Side hγ false (Sum.inl y) :=
  cut_components_of_components hγ hy ⟨0, hγ.pos⟩

lemma side_not {s : Bool} {y : D} {i : Fin k} (hy : M.components y (g i))
    (h : ¬ Side hγ s (Sum.inl y)) : Side hγ (!s) (Sum.inl y) := by
  rcases side_or hγ hy with h' | h' <;> cases s <;> simp_all

include hγ in
lemma not_path_of_not_sameCycle {z : D} (hz : ∀ i, ¬ M.vertex.SameCycle z (g i)) (i : Fin k) :
    g i ≠ z ∧ M.edge (g i) ≠ z := by
  refine ⟨fun h => hz i (h ▸ SameCycle.refl _ _), fun h => hz (finRotate k i) ?_⟩
  rw [← h]
  exact hγ.step i

lemma cut_vertex_inl {z : D} (hz : ∀ i, ¬ M.vertex.SameCycle z (g i)) :
    (cut hγ).vertex (Sum.inl z) = Sum.inl (M.vertex z) := by
  rw [cut_vertex, Perm.mul_apply,
    perm_inl_other (fun i => (not_path_of_not_sameCycle hγ hz i).1)
      (fun i => (not_path_of_not_sameCycle hγ hz i).2)]
  rfl

/-- Away from the path, the vertices of the cut are the vertices of the map. -/
lemma cut_components_of_sameCycle {z z' : D} (hz : ∀ i, ¬ M.vertex.SameCycle z (g i))
    (h : M.vertex.SameCycle z z') : (cut hγ).components (Sum.inl z) (Sum.inl z') := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  apply (cut hγ).vertex_le_components
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz' : ∀ i, ¬ M.vertex.SameCycle ((M.vertex ^ n) z) (g i) := fun i h' =>
      hz i ((SameCycle.refl _ z).pow_right.trans h')
    rw [pow_succ', Perm.mul_apply, ih, cut_vertex_inl hγ hz', pow_succ', Perm.mul_apply]

lemma cut_components_edge_other {x : D} (hg : ∀ i, g i ≠ x) (he : ∀ i, M.edge (g i) ≠ x) :
    (cut hγ).components (Sum.inl x) (Sum.inl (M.edge x)) := by
  have h := (cut hγ).edge_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
  rwa [cut_edge, cutEdge_inl_other hg he] at h

/-- The darts `g i` and `edge (g i)` of a path are connected in the cut along any other path
avoiding its vertices. -/
lemma cut_components_path {k' : ℕ} {g' : Fin k' → D} (hγ' : SimpleClosedPath M k' g')
    (hdisj : ∀ i j, ¬ M.vertex.SameCycle (g i) (g' j)) (i : Fin k) :
    (cut hγ').components (Sum.inl (g i)) (Sum.inl (g ⟨0, hγ.pos⟩)) ∧
      (cut hγ').components (Sum.inl (M.edge (g i))) (Sum.inl (g ⟨0, hγ.pos⟩)) := by
  set N := cut hγ'
  have hge : ∀ i, N.components (Sum.inl (g i)) (Sum.inl (M.edge (g i))) := by
    intro i
    have hz : ∀ j, ¬ M.vertex.SameCycle (g i) (g' j) := hdisj i
    exact cut_components_edge_other hγ' (fun j => (not_path_of_not_sameCycle hγ' hz j).1)
      (fun j => (not_path_of_not_sameCycle hγ' hz j).2)
  have hen : ∀ i, N.components (Sum.inl (M.edge (g i))) (Sum.inl (g (finRotate k i))) := by
    intro i
    have hz : ∀ j, ¬ M.vertex.SameCycle (M.edge (g i)) (g' j) := fun j h =>
      hdisj _ j ((hγ.step i).symm.trans h)
    exact cut_components_of_sameCycle hγ' hz (hγ.step i)
  have hall : ∀ n : ℕ, N.components (Sum.inl (g ((finRotate k ^ n) ⟨0, hγ.pos⟩)))
      (Sum.inl (g ⟨0, hγ.pos⟩)) := by
    intro n
    induction n with
    | zero => exact N.components.refl' _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact N.components.trans' (N.components.symm' (N.components.trans' (hge _) (hen _))) ih
  obtain ⟨n, hn⟩ := (finRotate_sameCycle ⟨0, hγ.pos⟩ i).exists_nat_pow_eq
  have h1 : N.components (Sum.inl (g i)) (Sum.inl (g ⟨0, hγ.pos⟩)) := by
    rw [← hn]
    exact hall n
  exact ⟨h1, N.components.trans' (N.components.symm' (hge i)) h1⟩

/-- **Nested paths.** Let `γ'` be a simple closed path avoiding the vertices of `γ` and lying on
side `s` of `γ`. Then any two darts on the other side of `γ` lie on the same side of `γ'`. -/
theorem nest (hM : M.GenusZero) {k' : ℕ} {g' : Fin k' → D} (hγ' : SimpleClosedPath M k' g')
    (hdisj : ∀ i j, ¬ M.vertex.SameCycle (g i) (g' j)) {s : Bool}
    (hin : ∀ j, Side hγ s (Sum.inl (g' j))) {x o : D}
    (hx : Side hγ (!s) (Sum.inl x)) (ho : Side hγ (!s) (Sum.inl o)) :
    (cut hγ').components (Sum.inl x) (Sum.inl o) := by
  classical
  set N := cut hγ
  set N' := cut hγ'
  set Q : D ⊕ Bool × Fin k → Prop := Side hγ (!s) with hQ
  have hQf : ∀ z, Q (N.face z) ↔ Q z := fun z =>
    (side_iff_of_components hγ (N.face_le_components SameCycle.rfl.apply_right)).symm
  have hQe : ∀ z, Q (N.edge z) ↔ Q z := fun z =>
    (side_iff_of_components hγ (N.edge_le_components SameCycle.rfl.apply_right)).symm
  set R := N.restrict Q hQf hQe
  let F : D ⊕ Bool × Fin k → D ⊕ Bool × Fin k' := fun z =>
    Sum.elim Sum.inl (fun _ => Sum.inl (g ⟨0, hγ.pos⟩)) z
  have hK := cut_components_path hγ hγ' hdisj
  have hle : R.components ≤ N'.components.comap (F ∘ Subtype.val) := by
    apply R.components_le
    · rintro ⟨z, hz⟩
      rcases z with x | ⟨b, i⟩
      · exact N'.face_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
      · exact N'.components.refl' _
    · rintro ⟨z, hz⟩
      change N'.components (F z) (F (N.edge z))
      rcases z with x | ⟨b, i⟩
      · rcases dart_cases (M := M) (g := g) x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hg, he⟩
        · rw [cut_edge, cutEdge_inl_g hγ]
          exact (hK i).1
        · rw [cut_edge, cutEdge_inl_edge hγ]
          exact (hK i).2
        · rw [cut_edge, cutEdge_inl_other hg he]
          have hg' : ∀ j, g' j ≠ x := by
            rintro j rfl
            exact not_side_both hγ hM (hin j) hz
          have he' : ∀ j, M.edge (g' j) ≠ x := by
            rintro j rfl
            have hz' : ∀ i, ¬ M.vertex.SameCycle (g' j) (g i) := fun i h => hdisj i j h.symm
            have h1 := cut_components_edge_other hγ (fun i => (not_path_of_not_sameCycle hγ hz' i).1)
              (fun i => (not_path_of_not_sameCycle hγ hz' i).2)
            exact not_side_both hγ hM ((side_iff_of_components hγ h1).mp (hin j)) hz
          exact cut_components_edge_other hγ' hg' he'
      · cases b
        · rw [cut_edge, cutEdge_inr_false hγ]
          exact N'.components.symm' (hK i).1
        · rw [cut_edge, cutEdge_inr_true hγ]
          exact N'.components.symm' (hK i).2
  have h1 : R.components ⟨Sum.inl x, hx⟩ ⟨Sum.inl o, ho⟩ := by
    rw [PictureMap.restrict_components]
    exact N.components.trans' hx (N.components.symm' ho)
  exact hle h1

end Side

end MapCut

namespace Diagram

open MapCut

variable {P : Presentation X} {w : Word X} {D : Diagram P w} {Z : Set X}
  {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

lemma IsAnnulus.y_succ_eq (hA : D.IsAnnulus Z m cell y) (i : Fin m) :
    y i.succ = y (finRotate m i).castSucc := by
  have hm := hA.2.1
  rcases Nat.lt_or_ge ((i : ℕ) + 1) m with h | h
  · congr 1
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_castSucc, val_finRotate, Nat.mod_eq_of_lt h]
  · have hi : (i : ℕ) + 1 = m := by omega
    have h1 : i.succ = Fin.last m := Fin.ext (by simp [hi])
    have h2 : (finRotate m i).castSucc = 0 := Fin.ext (by
      simp only [Fin.val_castSucc, val_finRotate, hi, Nat.mod_self, Fin.val_zero])
    rw [h1, h2, hA.2.2]

/-- An annulus is a simple closed path in the dual map: the `i`-th step crosses the edge `e_{i+1}`
from the `i`-th cell to the next one. -/
theorem IsAnnulus.dualPath (hA : D.IsAnnulus Z m cell y) :
    SimpleClosedPath (dual D.pairing) m (fun i => y i.succ) where
  pos := hA.2.1
  step := by
    intro i
    rw [dual_vertex]
    have h1 : D.pairing.edge (y i.succ) ∈ D.cellDarts (cell (finRotate m i)) := by
      rw [hA.y_succ_eq]
      exact (hA.1.step _).mem
    exact (D.cellDarts_isBoundary _).sameCycle h1 (hA.1.step _).mem'
  simple := by
    intro i j h
    rw [dual_vertex] at h
    have h1 := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hA.1.step i).mem' h
    exact hA.1.injective (D.cell_eq_of_mem _ _ _ h1 (hA.1.step j).mem')
  edge_ne := fun i j => hA.1.edge_ne _ _

variable (hA : D.IsAnnulus Z m cell y)

/-- The cell `c` lies on side `s` of the annulus. -/
def CellInside (s : Bool) (c : D.Cell) : Prop :=
  ∀ x ∈ D.cellDarts c, Side hA.dualPath s (Sum.inl x)

/-- Side `s` of the annulus does not contain the exterior face. -/
def InnerSide (s : Bool) : Prop := ∀ o ∈ D.outside, ¬ Side hA.dualPath s (Sum.inl o)

lemma dual_genusZero' : (dual D.pairing).GenusZero := dual_genusZero D.genusZero

/-- The cells of an annulus lie on neither side of it. -/
theorem IsAnnulus.not_cellInside_cell (s : Bool) (i : Fin m) : ¬ CellInside hA s (cell i) := by
  intro h
  have h1 := h _ (hA.1.step i).mem'
  have h2 := (side_iff_of_components hA.dualPath (cut_components_g hA.dualPath i)).mp h1
  rw [side_inr_iff _ dual_genusZero'] at h2
  set j := (finRotate m).symm i
  have hj : D.pairing.edge (y j.succ) ∈ D.cellDarts (cell i) := by
    rw [hA.y_succ_eq, Equiv.apply_symm_apply]
    exact (hA.1.step i).mem
  have h3 := h _ hj
  have h4 := (side_iff_of_components hA.dualPath (cut_components_edge hA.dualPath j)).mp h3
  rw [side_inr_iff _ dual_genusZero'] at h4
  rw [← h2] at h4
  exact Bool.noConfusion h4

lemma dual_components_iff {a b : D.Dart} :
    (dual D.pairing).components a b ↔ D.pairing.components a b := by
  rw [dual_components]

/-- Every annulus of a connected diagram with nonempty contour has an inside. -/
theorem IsAnnulus.exists_innerSide (hconn : ∀ a b, D.pairing.components a b)
    (ho : D.outside ≠ []) : ∃ s, InnerSide hA s := by
  obtain ⟨o, hom⟩ := List.exists_mem_of_ne_nil _ ho
  have hoff : ∀ o' ∈ D.outside, ∀ i, ¬ (dual D.pairing).vertex.SameCycle o' (y (Fin.succ i)) := by
    intro o' ho' i h
    rw [dual_vertex] at h
    have := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hA.1.step i).mem' h.symm
    exact D.not_mem_outside _ _ this ho'
  have hsame : ∀ o' ∈ D.outside, (cut hA.dualPath).components (Sum.inl o) (Sum.inl o') := by
    intro o' ho'
    apply cut_components_of_sameCycle hA.dualPath (hoff o hom)
    rw [dual_vertex]
    exact D.boundary.sameCycle hom ho'
  have hc : (dual D.pairing).components o (y (Fin.succ ⟨0, hA.2.1⟩)) := by
    rw [dual_components_iff]
    exact hconn _ _
  rcases side_or hA.dualPath hc with h | h
  · refine ⟨false, fun o' ho' h' => ?_⟩
    exact not_side_both hA.dualPath dual_genusZero' ((side_iff_of_components _ (hsame o' ho')).mp h)
      h'
  · refine ⟨true, fun o' ho' h' => ?_⟩
    exact not_side_both hA.dualPath dual_genusZero' ((side_iff_of_components _ (hsame o' ho')).mp h)
      h'

/-- Crossing a `Z`-edge from a cell inside a `Z`-annulus leads to a cell inside the annulus. -/
theorem IsAnnulus.cellInside_edge {s : Bool} (hs : InnerSide hA s) {c : D.Cell}
    (hc : CellInside hA s c) {x : D.Dart} (hx : x ∈ D.cellDarts c) (hxZ : D.IsZDart Z x) :
    ∃ c', D.pairing.edge x ∈ D.cellDarts c' ∧ CellInside hA s c' := by
  have hcne : ∀ i, c ≠ cell i := fun i he => hA.not_cellInside_cell s i (he ▸ hc)
  have hg : ∀ i, y (Fin.succ i) ≠ x := fun i he =>
    hcne i (D.cell_eq_of_mem _ _ x hx (he ▸ (hA.1.step i).mem'))
  have he : ∀ i, (dual D.pairing).edge (y (Fin.succ i)) ≠ x := by
    intro i he
    change D.pairing.edge (y i.succ) = x at he
    rw [hA.y_succ_eq] at he
    exact hcne _ (D.cell_eq_of_mem _ _ x hx (he ▸ (hA.1.step _).mem))
  have h1 := cut_components_edge_other hA.dualPath hg he
  have h2 : Side hA.dualPath s (Sum.inl (D.pairing.edge x)) :=
    (side_iff_of_components _ h1).mp (hc x hx)
  have hno : D.pairing.edge x ∉ D.outside := fun hm => hs _ hm h2
  obtain ⟨c', hc'⟩ := D.exists_cell _ hno
  refine ⟨c', hc', ?_⟩
  have hoff : ∀ i, ¬ (dual D.pairing).vertex.SameCycle (D.pairing.edge x) (y (Fin.succ i)) := by
    intro i h
    rw [dual_vertex] at h
    have hm := (D.cellDarts_isBoundary c').mem_of_sameCycle hc' h
    have hci : c' = cell i := D.cell_eq_of_mem _ _ _ hm (hA.1.step i).mem'
    subst hci
    rcases (hA.1.step i).only _ hc' (isZDart_edge.mpr hxZ) with h' | h'
    · have h'' := D.pairing.edge.injective h'
      have := hA.y_succ_eq ((finRotate m).symm i)
      rw [Equiv.apply_symm_apply] at this
      exact hg _ (this.trans h''.symm)
    · exact he i (by change D.pairing.edge (y i.succ) = x; rw [← h', D.pairing.edge_edge])
  intro z hz
  have h3 := cut_components_of_sameCycle hA.dualPath (z' := z) hoff (by
    rw [dual_vertex]
    exact (D.cellDarts_isBoundary c').sameCycle hc' hz)
  exact (side_iff_of_components _ h3).mp h2

/-- A `Z`-edge on a cell inside a `Z`-annulus lies on a `Z`-annulus all of whose cells are inside,
provided every cell with a `Z`-edge is a band cell. -/
theorem IsAnnulus.exists_annulus_inside {s : Bool} (hs : InnerSide hA s)
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    {c : D.Cell} (hc : CellInside hA s c) {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hxZ : D.IsZDart Z x) :
    ∃ (m' : ℕ) (cell' : Fin m' → D.Cell) (y' : Fin (m' + 1) → D.Dart),
      D.IsAnnulus Z m' cell' y' ∧ ∀ i, CellInside hA s (cell' i) := by
  classical
  let W := {z : D.Dart // D.IsZDart Z z ∧ ∃ c, CellInside hA s c ∧ z ∈ D.cellDarts c}
  have hnext : ∀ z : W, ∃ z' : W, ∃ c', D.BandStep Z c' z.1 z'.1 := by
    rintro ⟨z, hzZ, c, hc, hz⟩
    obtain ⟨c', hc', hc'in⟩ := hA.cellInside_edge hs hc hz hzZ
    obtain ⟨z', hz'⟩ := (hZ c' _ hc' (isZDart_edge.mpr hzZ)).exists_step hc' hzZ
    exact ⟨⟨z', hz'.isZ', c', hc'in, hz'.mem'⟩, c', hz'⟩
  choose nxt cc hstep using hnext
  have hinj : Function.Injective nxt := by
    intro a b h
    have hb := hstep b
    rw [← h] at hb
    exact Subtype.ext ((hstep a).unique_left hb)
  let σ : Perm W := Equiv.ofBijective nxt (Finite.injective_iff_bijective.mp hinj)
  let x₀ : W := ⟨x, hxZ, c, hc, hx⟩
  have hper : x₀ ∈ Function.periodicPts nxt := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    have h1 : (σ ^ orderOf σ) x₀ = x₀ := by rw [pow_orderOf_eq_one]; rfl
    rw [Equiv.Perm.coe_pow] at h1
    exact h1
  set p := Function.minimalPeriod nxt x₀ with hp
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hsign : ∀ n, (D.label (nxt^[n] x₀).1).2 = (D.label x).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', (hstep _).sign, ih]
  refine ⟨p, fun i => cc (nxt^[i] x₀), fun i => (nxt^[i] x₀).1,
    ⟨⟨fun i => (nxt^[i] x₀).2.1, fun i => ?_, fun i j hij => ?_⟩, hp0, ?_⟩, fun i => ?_⟩
  · simp only [Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply']
    exact hstep _
  · have hi := (hstep (nxt^[i] x₀)).mem'
    have hj := (hstep (nxt^[j] x₀)).mem'
    have hij' : cc (nxt^[i] x₀) = cc (nxt^[j] x₀) := hij
    rw [hij'] at hi
    rcases (hstep (nxt^[j] x₀)).only _ hi (nxt (nxt^[i] x₀)).2.1 with h | h
    · have h1 := congrArg (fun z => (D.label z).2) h
      simp only [sign_edge] at h1
      rw [← Function.iterate_succ_apply' nxt, hsign, hsign] at h1
      cases hb : (D.label x).2 <;> simp [hb] at h1
    · have h1 := hinj (Subtype.ext h)
      exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h1)
  · simp only [Fin.val_zero, Function.iterate_zero, id, Fin.val_last]
    rw [hp, Function.iterate_minimalPeriod]
  · obtain ⟨c'', hc''in, hc''⟩ := (nxt (nxt^[i] x₀)).2.2
    have he := D.cell_eq_of_mem _ _ _ (hstep (nxt^[i] x₀)).mem' hc''
    simp only
    rw [he]
    exact hc''in

/-- **Nested annuli.** If all the cells of a `Z`-annulus `A'` lie inside a `Z`-annulus `A`, every
cell inside `A'` lies inside `A`. -/
theorem IsAnnulus.cellInside_mono (hconn : ∀ a b, D.pairing.components a b)
    (ho : D.outside ≠ []) {s : Bool} (hs : InnerSide hA s)
    {m' : ℕ} {cell' : Fin m' → D.Cell} {y' : Fin (m' + 1) → D.Dart}
    (hA' : D.IsAnnulus Z m' cell' y') (hin : ∀ i, CellInside hA s (cell' i)) {s' : Bool}
    (hs' : InnerSide hA' s') {c : D.Cell} (hc : CellInside hA' s' c) : CellInside hA s c := by
  by_contra hnc
  simp only [CellInside, not_forall] at hnc
  obtain ⟨x, hx, hxs⟩ := hnc
  obtain ⟨o, hom⟩ := List.exists_mem_of_ne_nil _ ho
  have hc0 : ∀ a, (dual D.pairing).components a (y (Fin.succ ⟨0, hA.2.1⟩)) := fun a => by
    rw [dual_components_iff]
    exact hconn _ _
  have hx' := side_not hA.dualPath (hc0 x) hxs
  have ho' := side_not hA.dualPath (hc0 o) (hs o hom)
  have hdisj : ∀ i j, ¬ (dual D.pairing).vertex.SameCycle (y (Fin.succ i)) (y' (Fin.succ j)) := by
    intro i j h
    rw [dual_vertex] at h
    have hm := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hA.1.step i).mem' h
    have he := D.cell_eq_of_mem _ _ _ hm (hA'.1.step j).mem'
    exact hA.not_cellInside_cell s i (he ▸ hin j)
  have hin' : ∀ j, Side hA.dualPath s (Sum.inl (y' (Fin.succ j))) := fun j =>
    hin j _ (hA'.1.step j).mem'
  have h := nest hA.dualPath dual_genusZero' hA'.dualPath hdisj hin' hx' ho'
  exact hs' o hom ((side_iff_of_components _ h).mp (hc x hx))

/-- **Innermost annulus.** In a connected diagram with nonempty contour in which every cell with a
`Z`-edge has exactly two of them, with opposite signs, a `Z`-annulus can be chosen so that no cell
inside it has a `Z`-edge. -/
theorem exists_innermost (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ [])
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    (h : ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart), D.IsAnnulus Z m cell y) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : D.IsAnnulus Z m cell y) (s : Bool), InnerSide hA s ∧
        ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x := by
  classical
  suffices key : ∀ n : ℕ, ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : D.IsAnnulus Z m cell y) (s : Bool), InnerSide hA s →
      Fintype.card {c // CellInside hA s c} ≤ n →
      ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
        (hA : D.IsAnnulus Z m cell y) (s : Bool), InnerSide hA s ∧
          ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x by
    obtain ⟨m, cell, y, hA⟩ := h
    obtain ⟨s, hs⟩ := hA.exists_innerSide hconn ho
    exact key _ m cell y hA s hs le_rfl
  intro n
  induction n with
  | zero =>
    intro m cell y hA s hs hn
    refine ⟨m, cell, y, hA, s, hs, fun c hc => ?_⟩
    have : Fintype.card {c // CellInside hA s c} = 0 := by omega
    exact ((Fintype.card_eq_zero_iff.mp this).false ⟨c, hc⟩).elim
  | succ n ih =>
    intro m cell y hA s hs hn
    by_cases hall : ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x
    · exact ⟨m, cell, y, hA, s, hs, hall⟩
    simp only [not_forall, not_not] at hall
    obtain ⟨c, hc, x, hx, hxZ⟩ := hall
    obtain ⟨m', cell', y', hA', hin⟩ := hA.exists_annulus_inside hs hZ hc hx hxZ
    obtain ⟨s', hs'⟩ := hA'.exists_innerSide hconn ho
    apply ih m' cell' y' hA' s' hs'
    have hsub : (Finset.univ.filter fun c => CellInside hA' s' c) ⊂
        Finset.univ.filter fun c => CellInside hA s c := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨cell' ⟨0, hA'.2.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hin _
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hA'.not_cellInside_cell s' _
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hA.cellInside_mono hconn ho hs hA' hin hs' hc
    have h1 := Finset.card_lt_card hsub
    rw [Fintype.card_subtype] at hn ⊢
    omega

/-- **No `Z`-annuli** (the generic form of the innermost-annulus argument of W20 Lemma 6.1 and
W25 Lemma 7.1). Suppose every cell with a `Z`-edge has exactly two of them, with opposite signs,
and that no `Z`-annulus can have an inside free of `Z`-edges (the presentation-specific step).
Then a connected diagram with nonempty contour has no `Z`-annulus. -/
theorem no_annulus_of_innermost (hconn : ∀ a b, D.pairing.components a b)
    (ho : D.outside ≠ [])
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    (hpres : ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : D.IsAnnulus Z m cell y) (s : Bool), InnerSide hA s →
        ¬ ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x)
    (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ D.IsAnnulus Z m cell y := by
  intro hA
  obtain ⟨m', cell', y', hA', s, hs, hfree⟩ := exists_innermost hconn ho hZ ⟨m, cell, y, hA⟩
  exact hpres m' cell' y' hA' s hs hfree

section Maximal

variable {D : Diagram P w} {Z : Set X}

/-- Continuing a band at its end. -/
lemma IsBand.snoc {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) {c : D.Cell} {y' : D.Dart}
    (hs : D.BandStep Z c (y (Fin.last m)) y') (hc : ∀ i, cell i ≠ c) :
    D.IsBand Z (m + 1) (Fin.snoc (α := fun _ => D.Cell) cell c)
      (Fin.snoc (α := fun _ => D.Dart) y y') := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hs.isZ'
    | cast i => simpa using hB.isZ i
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact hs
    | cast i =>
      have e : (Fin.castSucc i).succ = (Fin.succ i).castSucc := Fin.ext (by simp)
      simp only [e, Fin.snoc_castSucc]
      exact hB.step i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => simp at hij; exact absurd hij.symm (hc j)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp at hij; exact absurd hij (hc i)
      | cast j => simp at hij; rw [hB.injective hij]

/-- Continuing a band at its start. -/
lemma IsBand.cons {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) {c : D.Cell} {y' : D.Dart}
    (hs : D.BandStep Z c y' (y 0)) (hc : ∀ i, cell i ≠ c) :
    D.IsBand Z (m + 1) (Fin.cons (α := fun _ => D.Cell) c cell)
      (Fin.cons (α := fun _ => D.Dart) y' y) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.cases with
    | zero => simpa using hs.isZ
    | succ i => simpa using hB.isZ i
  · induction i using Fin.cases with
    | zero => simpa using hs
    | succ i =>
      rw [← Fin.succ_castSucc]
      simpa using hB.step i
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => simp at hij; exact absurd hij.symm (hc j)
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij; exact absurd hij (hc i)
      | succ j => simp at hij; rw [hB.injective hij]

/-- A band continuing into one of its own cells closes up to an annulus. -/
lemma IsBand.annulus_of_step_last {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) {j : Fin m} {y' : D.Dart}
    (hs : D.BandStep Z (cell j) (y (Fin.last m)) y') :
    ∃ (m' : ℕ) (cell' : Fin m' → D.Cell) (y' : Fin (m' + 1) → D.Dart), D.IsAnnulus Z m' cell' y' := by
  rcases (hB.step j).only _ hs.mem (isZDart_edge.mpr hs.isZ) with h | h
  · have hy := D.pairing.edge.injective h
    refine ⟨m - j - 1 + 1, _, _, hB.segment j (m - j - 1) (by omega), by omega, ?_⟩
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_last]
    convert hy.symm using 2 <;> apply Fin.ext <;> simp; omega
  · exact absurd h (hB.edge_ne _ _)

/-- A band continuing backwards into one of its own cells closes up to an annulus. -/
lemma IsBand.annulus_of_step_zero {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) {j : Fin m} {y' : D.Dart}
    (hs : D.BandStep Z (cell j) y' (y 0)) :
    ∃ (m' : ℕ) (cell' : Fin m' → D.Cell) (y' : Fin (m' + 1) → D.Dart), D.IsAnnulus Z m' cell' y' := by
  rcases (hB.step j).only _ hs.mem' hs.isZ' with h | h
  · exact absurd h.symm (hB.edge_ne _ _)
  · refine ⟨j + 1, _, _, hB.segment 0 j (by omega), by omega, ?_⟩
    convert h using 2 <;> apply Fin.ext <;> simp

/-- **Maximal bands.** If every cell with a `Z`-edge is a band cell and there are no `Z`-annuli,
every `Z`-edge lies on a maximal `Z`-band, and this band starts and ends on the contour (the
second consequence of W20 Lemma 6.1 and W25 Lemma 7.1, in generic form). -/
theorem exists_maximal (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    (hno : ∀ m cell y, ¬ D.IsAnnulus Z m cell y) {x : D.Dart} (hx : D.IsZDart Z x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal Z m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside := by
  classical
  let S : ℕ → Prop := fun n => ∃ (cell : Fin n → D.Cell) (y : Fin (n + 1) → D.Dart)
    (i : Fin (n + 1)), D.IsBand Z n cell y ∧ y i = x
  have hbound : ∀ n, S n → n ≤ Fintype.card D.Cell := by
    rintro n ⟨cell, y, i, hB, -⟩
    simpa using Fintype.card_le_of_injective cell hB.injective
  have hS0 : S 0 := ⟨Fin.elim0, fun _ => x, 0, ⟨fun _ => hx, fun i => i.elim0,
    fun i => i.elim0⟩, rfl⟩
  set N := Nat.findGreatest S (Fintype.card D.Cell)
  have hN : S N := Nat.findGreatest_spec (Nat.zero_le _) hS0
  have hmax : ¬ S (N + 1) := fun h =>
    (Nat.lt_irrefl N) (Nat.le_findGreatest (hbound _ h) h)
  obtain ⟨cell, y, i, hB, hyi⟩ := hN
  have hM : D.IsMaximal Z N cell y := by
    refine ⟨hB, ?_, ?_⟩
    · rintro ⟨c, y', hs⟩
      by_cases hc : ∃ j, cell j = c
      · obtain ⟨j, rfl⟩ := hc
        obtain ⟨m', cell', y'', hA⟩ := hB.annulus_of_step_last hs
        exact hno _ _ _ hA
      · push Not at hc
        exact hmax ⟨_, _, i.castSucc, hB.snoc hs hc, by simpa using hyi⟩
    · rintro ⟨c, y', hs⟩
      by_cases hc : ∃ j, cell j = c
      · obtain ⟨j, rfl⟩ := hc
        obtain ⟨m', cell', y'', hA⟩ := hB.annulus_of_step_zero hs
        exact hno _ _ _ hA
      · push Not at hc
        exact hmax ⟨_, _, i.succ, hB.cons hs hc, by simpa using hyi⟩
  exact ⟨N, cell, y, i, hM, hyi, hM.ends_on_contour hZ⟩

end Maximal

end Diagram

end

end BurnsideDehn
