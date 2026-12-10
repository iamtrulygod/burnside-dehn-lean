/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliA

/-!
# Dipole-free diagrams over `M(S)` are connected

A `Diagram` may have closed components besides the one carrying the contour (spheres made of
cells). This file shows that a dipole-free diagram over `M(S)` has none: every dart lies in the
component of a dart of the contour (`exists_outside_components_of_dipoleFree`). So a dipole-free
diagram over `M(S)` with nonempty contour is connected (`components_of_dipoleFree`), and one with
empty contour has no darts at all (`isEmpty_dart_of_dipoleFree`).

## The argument

In a closed component every dart lies on a cell. Over `M(S)` every cell has θ-edges, and a θ-band
in a closed component never reaches the contour, so it closes up to a θ-annulus
(`Diagram.exists_annulus_of_closed`). Both sides of an annulus in a closed component are inner
sides (`Diagram.innerSide_of_closed`). Among the θ-annuli of the component and their sides, one
with the fewest cells on that side has no θ-edge there (`Diagram.exists_innermost_closed`): a
θ-edge on that side lies on a θ-annulus on that side, and the side of the new annulus away from
the old one has fewer cells. As in the proof of `no_tAnnulus_of_isMinimal`, an innermost θ-annulus
then has no cells inside, and `no_tAnnulus_of_dipoleFree` gives a dipole.

## Main results

* `BurnsideDehn.MapCut.components_of_side`: a dart on either side of a simple closed path lies in
  the component of the path.
* `BurnsideDehn.Diagram.exists_annulus_of_closed`: a `Z`-edge on a cell of a set of cells closed
  under crossing `Z`-edges lies on a `Z`-annulus of such cells.
* `BurnsideDehn.Diagram.exists_innermost_closed`: an innermost `Z`-annulus in a component of the
  diagram away from the contour.
* `BurnsideDehn.SDiagram.exists_outside_components_of_dipoleFree`,
  `BurnsideDehn.SDiagram.components_of_dipoleFree`, `BurnsideDehn.SDiagram.isEmpty_dart_of_dipoleFree`:
  dipole-free diagrams over `M(S)` have no closed components.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

namespace MapCut

section Side

variable {D : Type*} [DecidableEq D] [Fintype D] {M : PictureMap D} {k : ℕ} {g : Fin k → D}
  (hγ : SimpleClosedPath M k g)
include hγ

omit [DecidableEq D] [Fintype D] in
/-- The darts of a simple closed path lie in one component. -/
lemma components_path (i : Fin k) : M.components (g i) (g ⟨0, hγ.pos⟩) := by
  have hstep : ∀ j, M.components (g (finRotate k j)) (g j) := by
    intro j
    have h1 : M.components (M.edge (g j)) (g (finRotate k j)) :=
      M.vertex_le_components (hγ.step j)
    have h2 : M.components (g j) (M.edge (g j)) :=
      M.edge_le_components (SameCycle.rfl (x := g j)).apply_right
    exact M.components.symm' (M.components.trans' h2 h1)
  have hall : ∀ n : ℕ, M.components (g ((finRotate k ^ n) ⟨0, hγ.pos⟩)) (g ⟨0, hγ.pos⟩) := by
    intro n
    induction n with
    | zero => exact M.components.refl' _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact M.components.trans' (hstep _) ih
  obtain ⟨n, hn⟩ := (finRotate_sameCycle ⟨0, hγ.pos⟩ i).exists_nat_pow_eq
  rw [← hn]
  exact hall n

/-- Cutting along a path only separates: two darts of the map in one component of the cut lie in
one component of the map. -/
lemma components_of_cut_components {x y : D}
    (h : (cut hγ).components (Sum.inl x) (Sum.inl y)) : M.components x y := by
  let F : D ⊕ Bool × Fin k → D := Sum.elim id (fun p => g p.2)
  have hgg : ∀ i j, M.components (g i) (g j) := fun i j =>
    M.components.trans' (components_path hγ i) (M.components.symm' (components_path hγ j))
  have hge : ∀ i, M.components (g i) (M.edge (g i)) := fun i =>
    M.edge_le_components (SameCycle.rfl (x := g i)).apply_right
  have hle : (cut hγ).components ≤ M.components.comap F := by
    apply (cut hγ).components_le
    · rintro (z | ⟨b, i⟩)
      · exact M.face_le_components (SameCycle.rfl (x := z)).apply_right
      · exact hgg _ _
    · rintro (z | ⟨b, i⟩)
      · rcases dart_cases (M := M) (g := g) z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hg, he⟩
        · change M.components (F _) (F (cutEdge M g (Sum.inl (g i))))
          rw [cutEdge_inl_g hγ]
          exact M.components.refl' _
        · change M.components (F _) (F (cutEdge M g (Sum.inl (M.edge (g i)))))
          rw [cutEdge_inl_edge hγ]
          exact M.components.symm' (hge i)
        · change M.components (F _) (F (cutEdge M g (Sum.inl z)))
          rw [cutEdge_inl_other hg he]
          exact M.edge_le_components (SameCycle.rfl (x := z)).apply_right
      · cases b
        · change M.components (F _) (F (cutEdge M g (Sum.inr (false, i))))
          rw [cutEdge_inr_false hγ]
          exact M.components.refl' _
        · change M.components (F _) (F (cutEdge M g (Sum.inr (true, i))))
          rw [cutEdge_inr_true hγ]
          exact hge i
  exact hle h

/-- A dart on either side of a simple closed path lies in the component of the path. -/
theorem components_of_side {s : Bool} {x : D} (h : Side hγ s (Sum.inl x)) :
    M.components x (g ⟨0, hγ.pos⟩) := by
  cases s
  · exact components_of_cut_components hγ
      ((cut hγ).components.trans' h ((cut hγ).components.symm' (cut_components_g hγ _)))
  · have h1 := components_of_cut_components hγ
      ((cut hγ).components.trans' h ((cut hγ).components.symm' (cut_components_edge hγ _)))
    exact M.components.trans' h1
      (M.components.symm' (M.edge_le_components (SameCycle.rfl (x := g ⟨0, hγ.pos⟩)).apply_right))

/-- The first dart of the path lies on side `false`, its reverse on side `true`. -/
lemma side_g_zero : Side hγ false (Sum.inl (g ⟨0, hγ.pos⟩)) := cut_components_g hγ _

lemma side_edge_g_zero : Side hγ true (Sum.inl (M.edge (g ⟨0, hγ.pos⟩))) :=
  cut_components_edge hγ _

end Side

end MapCut

namespace Diagram

open MapCut

variable {X : Type*} {P : Presentation X} {w : Word X} {D : Diagram P w} {Z : Set X}

/-- **Bands in a closed set of cells.** Let `Good` be a set of cells such that crossing a `Z`-edge
of a good cell leads to a good cell. If every cell with a `Z`-edge is a band cell, a `Z`-edge of a
good cell lies on a `Z`-annulus all of whose cells are good. -/
theorem exists_annulus_of_closed
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    {Good : D.Cell → Prop}
    (hGood : ∀ c, Good c → ∀ x ∈ D.cellDarts c, D.IsZDart Z x →
      ∃ c', D.pairing.edge x ∈ D.cellDarts c' ∧ Good c')
    {c : D.Cell} (hc : Good c) {x : D.Dart} (hx : x ∈ D.cellDarts c) (hxZ : D.IsZDart Z x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart),
      D.IsAnnulus Z m cell y ∧ ∀ i, Good (cell i) := by
  classical
  let W := {z : D.Dart // D.IsZDart Z z ∧ ∃ c, Good c ∧ z ∈ D.cellDarts c}
  have hnext : ∀ z : W, ∃ z' : W, ∃ c', D.BandStep Z c' z.1 z'.1 := by
    rintro ⟨z, hzZ, c, hc, hz⟩
    obtain ⟨c', hc', hc'in⟩ := hGood c hc z hz hzZ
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

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- A dart on either side of an annulus lies in the component of the annulus. -/
lemma IsAnnulus.components_of_side (hA : D.IsAnnulus Z m cell y) {s : Bool} {x : D.Dart}
    (h : Side hA.dualPath s (Sum.inl x)) : D.pairing.components x (y (Fin.succ ⟨0, hA.2.1⟩)) :=
  dual_components_iff.mp (MapCut.components_of_side hA.dualPath h)

/-- Both sides of an annulus in a component of the diagram away from the contour are inner
sides. -/
lemma innerSide_of_closed {x₀ : D.Dart} (hx₀ : ∀ o ∈ D.outside, ¬ D.pairing.components x₀ o)
    (hA : D.IsAnnulus Z m cell y) (hK : D.pairing.components x₀ (y (Fin.succ ⟨0, hA.2.1⟩)))
    (s : Bool) : InnerSide hA s := fun o ho h =>
  hx₀ o ho (D.pairing.components.trans' hK
    (D.pairing.components.symm' (hA.components_of_side h)))

/-- **Innermost annulus in a closed component.** In a component of the diagram away from the
contour, if every cell with a `Z`-edge is a band cell and the component has a `Z`-edge, some
`Z`-annulus of the component has an (inner) side on which no cell has a `Z`-edge. -/
theorem exists_innermost_closed {x₀ : D.Dart}
    (hx₀ : ∀ o ∈ D.outside, ¬ D.pairing.components x₀ o)
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c)
    {z₀ : D.Dart} (hz₀ : D.pairing.components x₀ z₀) (hz₀Z : D.IsZDart Z z₀) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : D.IsAnnulus Z m cell y) (s : Bool), InnerSide hA s ∧
        ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x := by
  classical
  set K : D.Dart → Prop := fun x => D.pairing.components x₀ x with hKdef
  have hKout : ∀ x, K x → x ∉ D.outside := fun x hx ho => hx₀ x ho hx
  have hKcell : ∀ c x, x ∈ D.cellDarts c → K x → ∀ z ∈ D.cellDarts c, K z := by
    intro c x hx hKx z hz
    exact D.pairing.components.trans' hKx
      (D.pairing.face_le_components ((D.cellDarts_isBoundary c).sameCycle hx hz))
  -- the first annulus
  have hz₀o := hKout z₀ hz₀
  obtain ⟨c₀, hc₀⟩ := D.exists_cell z₀ hz₀o
  have hGood : ∀ c, (∀ x ∈ D.cellDarts c, K x) → ∀ x ∈ D.cellDarts c, D.IsZDart Z x →
      ∃ c', D.pairing.edge x ∈ D.cellDarts c' ∧ ∀ z ∈ D.cellDarts c', K z := by
    intro c hc x hx _
    have hKe : K (D.pairing.edge x) := D.pairing.components.trans' (hc x hx)
      (D.pairing.edge_le_components (SameCycle.rfl (x := x)).apply_right)
    obtain ⟨c', hc'⟩ := D.exists_cell _ (hKout _ hKe)
    exact ⟨c', hc', hKcell c' _ hc' hKe⟩
  obtain ⟨m₀, cell₀, y₀, hA₀, hgood₀⟩ := exists_annulus_of_closed hZ hGood
    (hKcell c₀ z₀ hc₀ hz₀) hc₀ hz₀Z
  have hK₀ : K (y₀ (Fin.succ ⟨0, hA₀.2.1⟩)) := hgood₀ _ _ (hA₀.1.step _).mem'
  -- induction on the number of cells inside
  suffices key : ∀ n : ℕ, ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
      (hA : D.IsAnnulus Z m cell y) (s : Bool), K (y (Fin.succ ⟨0, hA.2.1⟩)) →
      Fintype.card {c // CellInside hA s c} ≤ n →
      ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart)
        (hA : D.IsAnnulus Z m cell y) (s : Bool), InnerSide hA s ∧
          ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x by
    exact key _ m₀ cell₀ y₀ hA₀ false hK₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro m cell y hA s hK hn
    refine ⟨m, cell, y, hA, s, innerSide_of_closed hx₀ hA hK s, fun c hc => ?_⟩
    have : Fintype.card {c // CellInside hA s c} = 0 := by omega
    exact ((Fintype.card_eq_zero_iff.mp this).false ⟨c, hc⟩).elim
  | succ n ih =>
    intro m cell y hA s hK hn
    have hs := innerSide_of_closed hx₀ hA hK s
    by_cases hall : ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart Z x
    · exact ⟨m, cell, y, hA, s, hs, hall⟩
    simp only [not_forall, not_not] at hall
    obtain ⟨c, hc, x, hx, hxZ⟩ := hall
    obtain ⟨m', cell', y', hA', hin⟩ := hA.exists_annulus_inside hs hZ hc hx hxZ
    -- the new annulus lies in the component
    have hin' : ∀ j, Side hA.dualPath s (Sum.inl (y' (Fin.succ j))) := fun j =>
      hin j _ (hA'.1.step j).mem'
    have hK' : K (y' (Fin.succ ⟨0, hA'.2.1⟩)) :=
      D.pairing.components.trans' hK
        (D.pairing.components.symm' (hA.components_of_side (hin' _)))
    -- a reference dart on the other side of the old annulus
    obtain ⟨o, hoK, hos⟩ : ∃ o, K o ∧ Side hA.dualPath (!s) (Sum.inl o) := by
      cases s
      · refine ⟨D.pairing.edge (y (Fin.succ ⟨0, hA.2.1⟩)), ?_, side_edge_g_zero hA.dualPath⟩
        exact D.pairing.components.trans' hK
          (D.pairing.edge_le_components (SameCycle.rfl (x := y (Fin.succ ⟨0, hA.2.1⟩))).apply_right)
      · exact ⟨y (Fin.succ ⟨0, hA.2.1⟩), hK, side_g_zero hA.dualPath⟩
    -- the side of the new annulus away from the reference dart
    obtain ⟨s', hs'o⟩ : ∃ s', ¬ Side hA'.dualPath s' (Sum.inl o) := by
      by_cases ht : Side hA'.dualPath true (Sum.inl o)
      · exact ⟨false, fun hf => not_side_both hA'.dualPath dual_genusZero' ht hf⟩
      · exact ⟨true, ht⟩
    have hmono : ∀ c, CellInside hA' s' c → CellInside hA s c := by
      intro c hc'
      by_contra hnc
      simp only [CellInside, not_forall] at hnc
      obtain ⟨z, hz, hzs⟩ := hnc
      have hzK : K z := D.pairing.components.trans' hK'
        (D.pairing.components.symm' (hA'.components_of_side (hc' z hz)))
      have hc0 : ∀ a, K a → (dual D.pairing).components a (y (Fin.succ ⟨0, hA.2.1⟩)) :=
        fun a ha => dual_components_iff.mpr
          (D.pairing.components.trans' (D.pairing.components.symm' ha) hK)
      have hz' := side_not hA.dualPath (hc0 z hzK) hzs
      have hdisj : ∀ i j, ¬ (dual D.pairing).vertex.SameCycle (y (Fin.succ i))
          (y' (Fin.succ j)) := by
        intro i j h
        rw [dual_vertex] at h
        have hm := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hA.1.step i).mem' h
        have he := D.cell_eq_of_mem _ _ _ hm (hA'.1.step j).mem'
        exact hA.not_cellInside_cell s i (he ▸ hin j)
      have h := nest hA.dualPath dual_genusZero' hA'.dualPath hdisj hin' hz' hos
      exact hs'o ((side_iff_of_components _ h).mp (hc' z hz))
    apply ih m' cell' y' hA' s' hK'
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
        exact hmono c hc
    have h1 := Finset.card_lt_card hsub
    rw [Fintype.card_subtype] at hn ⊢
    omega

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-- **No closed components.** In a dipole-free diagram over `M(S)`, every dart lies in the
component of a dart of the contour. -/
theorem exists_outside_components_of_dipoleFree (hD : D.DipoleFree) (x : D.Dart) :
    ∃ o ∈ D.outside, D.pairing.components x o := by
  by_contra h
  push Not at h
  have hx₀ : ∀ o ∈ D.outside, ¬ D.pairing.components x o := h
  have hxo : x ∉ D.outside := fun hx => hx₀ x hx (D.pairing.components.refl' x)
  obtain ⟨c, hc⟩ := D.exists_cell x hxo
  obtain ⟨u, hu, -, -, -, huZ, -⟩ := isBandCell_t_of_mPres (S := S) c
  have hxu : D.pairing.components x u :=
    D.pairing.face_le_components ((D.cellDarts_isBoundary c).sameCycle hc hu)
  obtain ⟨m, cell, y, hA, s, hs, hfree⟩ :=
    exists_innermost_closed hx₀ (forall_isBandCell_t (mRels_subset ∅)) hxu huZ
  have hnone : ∀ c, ¬ CellInside hA s c := fun c hc => by
    obtain ⟨u, hu, -, -, -, huZ, -⟩ := isBandCell_t_of_mPres (S := S) c
    exact hfree c hc u hu huZ
  exact no_tAnnulus_of_dipoleFree hD hA hs hnone

/-- **Dipole-free diagrams over `M(S)` are connected** when the contour is nonempty. -/
theorem components_of_dipoleFree (hD : D.DipoleFree) (ho : D.outside ≠ []) (a b : D.Dart) :
    D.pairing.components a b := by
  obtain ⟨o, hom⟩ := List.exists_mem_of_ne_nil _ ho
  have hx : ∀ x, D.pairing.components x o := by
    intro x
    obtain ⟨o', ho', hxo'⟩ := exists_outside_components_of_dipoleFree hD x
    exact D.pairing.components.trans' hxo'
      (D.pairing.face_le_components (D.boundary.sameCycle ho' hom))
  exact D.pairing.components.trans' (hx a) (D.pairing.components.symm' (hx b))

/-- A dipole-free diagram over `M(S)` with empty contour has no darts (and so no cells). -/
theorem isEmpty_dart_of_dipoleFree (hD : D.DipoleFree) (ho : D.outside = []) : IsEmpty D.Dart :=
  ⟨fun x => by
    obtain ⟨o, hom, -⟩ := exists_outside_components_of_dipoleFree hD x
    rw [ho] at hom
    simp at hom⟩

/-- A dipole-free diagram over `M(S)` with empty contour has no cells. -/
theorem isEmpty_cell_of_dipoleFree (hD : D.DipoleFree) (ho : D.outside = []) : IsEmpty D.Cell :=
  ⟨fun c => by
    obtain ⟨x, -⟩ := List.exists_mem_of_ne_nil _ (D.cellDarts_ne_nil c)
    exact (isEmpty_dart_of_dipoleFree hD ho).elim x⟩

end SDiagram

end

end BurnsideDehn
