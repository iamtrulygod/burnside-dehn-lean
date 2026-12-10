/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompBands

/-!
# The θ-bands of a trapezium are stacked in order

In a minimal trapezium the `j`-th θ-band (the band ending on the top of the `j`-th cell of the
right side `Q₂`) starts on the bottom of the `j`-th cell of the left side `Q₁`
(`TrapeziumBoundary.sigma_val`), and both sides have the same number of cells
(`TrapeziumBoundary.m₁_eq_m₃`).

The proof uses the Jordan curve theorem: the `j`-th band, closed up through the exterior face,
is a cycle of faces (`Diagram.IsBand.faceCycle`). The contour arcs before and after it lie on
different sides, and the `j'`-th band (`j' ≠ j`), which has no cell in common with it, lies on one
side (`Diagram.IsFaceCycle.band_side`). Hence `j' < j` if and only if `sigma j' < sigma j`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

local infixl:50 " <+ " => List.Sublist

/-- A strictly increasing map between initial segments of `ℕ` does not decrease values. -/
lemma Fin.val_le_of_strictMono' {n m : ℕ} (f : Fin n → Fin m)
    (hf : ∀ a b : Fin n, a < b → f a < f b) (a : Fin n) : a.val ≤ (f a).val := by
  suffices h : ∀ k (a : Fin n), a.val = k → k ≤ (f a).val from h a.val a rfl
  intro k
  induction k with
  | zero => intro _ _; exact Nat.zero_le _
  | succ k ih =>
    intro a ha
    have hk : k < n := by omega
    have h1 := ih ⟨k, hk⟩ rfl
    have h2 := hf ⟨k, hk⟩ a (by rw [Fin.lt_def]; simp; omega)
    rw [Fin.lt_def] at h2
    omega

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

namespace TrapeziumBoundary

variable {B : TrapeziumBoundary S D}

lemma tband_cell_last (hD : D.IsMinimal) (j : Fin B.m₃) :
    (B.tband hD j).cell (Fin.last _) = B.cell₃ j := by
  have h := (B.tband hD j).y_mem (Fin.last _)
  rw [Fin.succ_last, tband_last] at h
  exact D.cell_eq_of_mem _ _ _ h (B.rightT_mem_cell j)

lemma tband_cell_zero (hD : D.IsMinimal) (j : Fin B.m₃) :
    (B.tband hD j).cell 0 = B.cell₁ (B.sigma hD j) := by
  have h := (B.tband hD j).edge_y_mem 0
  rw [Fin.castSucc_zero, tband_start, D.pairing.edge_edge] at h
  exact D.cell_eq_of_mem _ _ _ h (B.leftT_mem_cell _)

/-- **The θ-bands are stacked in order.** -/
theorem sigma_lt_iff (hD : D.IsMinimal) {j j' : Fin B.m₃} (hne : j' ≠ j) :
    j' < j ↔ B.sigma hD j' < B.sigma hD j := by
  have hσ : B.sigma hD j' ≠ B.sigma hD j := fun h => hne (B.sigma_injective hD h)
  have hC := (B.tband hD j).band.faceCycle (B.tband hD j).start (B.tband hD j).stop
  have hn := D.boundary.nodup
  set x := D.pairing.edge (B.leftT (B.sigma hD j)) with hx
  set z := D.pairing.edge (B.rightT j) with hz
  have harcT : faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y true 0 =
      arc D.outside x z := by
    simp [inDart_zero, tband_start, tband_last, hx, hz]
  have harcF : faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y false 0 =
      arc D.outside z x := by
    simp [inDart_zero, tband_start, tband_last, hx, hz]
  have hoff : ∀ i r, bandFaces D (B.tband hD j).cell i ≠ some ((B.tband hD j').cell r) := by
    intro i r h
    cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      simp only [bandFaces_succ, Option.some.injEq] at h
      exact hne (tband_disjoint hD h).symm
  -- the side of the `j'`-th band is read off at its two ends
  have key : ∀ s t : Bool,
      D.pairing.edge (B.leftT (B.sigma hD j')) ∈
        faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y s 0 →
      D.pairing.edge (B.rightT j') ∈
        faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y t 0 → s = t := by
    intro s t hs ht
    have h1 := hC.side_faceArc s 0 hs
    have h2 := hC.side_faceArc t 0 ht
    have hp0 := hC.not_path (i := 0) (x := D.pairing.edge (B.leftT (B.sigma hD j')))
      (by simpa using B.edge_leftT_mem_outside _)
      (by rw [inDart_zero, tband_last]; exact B.edge_leftT_ne_edge_rightT _ _)
      (by rw [tband_start]; exact fun h => hσ (B.leftT_injective (D.pairing.edge.injective h)))
    have hbs := hC.band_side (B.tband hD j').band hoff (s := s) (by rw [tband_start]; exact h1)
      (by rw [tband_start]; exact hp0.1) (by rw [tband_start]; exact hp0.2)
    have h3 := hbs.2 (Fin.last _)
    rw [tband_last] at h3
    have hp1 := hC.not_path_of_not_mem (f := some ((B.tband hD j').cell (Fin.last _)))
      (fun i => hoff i _) (x := B.rightT j') (by
        have := (B.tband hD j').y_mem (Fin.last _)
        rw [Fin.succ_last, tband_last] at this
        simpa using this)
    have h4 := (side_iff_of_components _ (hC.components_edge hp1.1 hp1.2)).mp h3
    by_contra hst
    have hts : t = !s := by cases s <;> cases t <;> simp_all
    subst hts
    exact not_side_both hC.dualPath dual_genusZero' h4 h2
  -- where the ends of the `j'`-th band lie on the contour
  have hR : ∀ j₁ j₂ : Fin B.m₃, j₁ < j₂ →
      [D.pairing.edge (B.rightT j₁), D.pairing.edge (B.rightT j₂)] <+ D.outside.rotate B.rot :=
    fun j₁ j₂ h => B.pair_sublist_rot_right
      (pair_sublist_outerTop h (B.rightT_mem j₁) (B.rightT_mem j₂))
  have hL : ∀ i₁ i₂ : Fin B.m₁, i₁ < i₂ →
      [D.pairing.edge (B.leftT i₂), D.pairing.edge (B.leftT i₁)] <+ D.outside.rotate B.rot :=
    fun i₁ i₂ h => B.pair_sublist_rot_left
      (pair_sublist_outerBot h (B.leftT_mem i₁) (B.leftT_mem i₂))
  have hLR : ∀ i j₁, [D.pairing.edge (B.leftT i), D.pairing.edge (B.rightT j₁)] <+
      D.outside.rotate B.rot := fun i j₁ => B.pair_sublist_rot (B.edge_leftT_mem i)
        (B.edge_rightT_mem j₁)
  have hRpos : j' < j → D.pairing.edge (B.rightT j') ∈
      faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y true 0 := fun h => by
    rw [harcT]
    exact mem_arc_of_rotate₁ hn (hLR _ _) (hR _ _ h)
  have hRneg : j < j' → D.pairing.edge (B.rightT j') ∈
      faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y false 0 := fun h => by
    rw [harcF]
    exact mem_arc_of_rotate₂ hn (hLR _ _) (hR _ _ h)
  have hLpos : B.sigma hD j' < B.sigma hD j → D.pairing.edge (B.leftT (B.sigma hD j')) ∈
      faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y true 0 := fun h => by
    rw [harcT]
    exact mem_arc_of_rotate₁ hn (hL _ _ h) (hLR _ _)
  have hLneg : B.sigma hD j < B.sigma hD j' → D.pairing.edge (B.leftT (B.sigma hD j')) ∈
      faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y false 0 := fun h => by
    rw [harcF]
    exact mem_arc_of_rotate₃ hn (hL _ _ h) (hLR _ _)
  constructor
  · intro h
    by_contra h'
    have h'' : B.sigma hD j < B.sigma hD j' := lt_of_le_of_ne (not_lt.mp h') hσ.symm
    exact Bool.false_ne_true (key false true (hLneg h'') (hRpos h))
  · intro h
    by_contra h'
    have h'' : j < j' := lt_of_le_of_ne (not_lt.mp h') hne.symm
    exact Bool.false_ne_true (key true false (hLpos h) (hRneg h'')).symm

/-- **The `j`-th θ-band starts on the `j`-th cell of `Q₁`.** -/
theorem sigma_val (hD : D.IsMinimal) (j : Fin B.m₃) : (B.sigma hD j).val = j.val := by
  have hmono : ∀ a b : Fin B.m₃, a < b → B.sigma hD a < B.sigma hD b :=
    fun a b h => (sigma_lt_iff hD (ne_of_lt h)).mp h
  have h1 := Fin.val_le_of_strictMono' _ hmono j
  choose τ hτ using sigma_surjective (B := B) hD
  have hτmono : ∀ a b : Fin B.m₁, a < b → τ a < τ b := by
    intro a b h
    have hne : τ a ≠ τ b := fun e => by
      have := congrArg (B.sigma hD) e
      rw [hτ, hτ] at this
      exact (ne_of_lt h) this
    rw [sigma_lt_iff hD hne, hτ, hτ]
    exact h
  have h2 := Fin.val_le_of_strictMono' _ hτmono (B.sigma hD j)
  have h3 : τ (B.sigma hD j) = j := B.sigma_injective hD (hτ _)
  rw [h3] at h2
  omega

/-- The two sides of a minimal trapezium have the same number of cells. -/
theorem m₁_eq_m₃ (hD : D.IsMinimal) : B.m₁ = B.m₃ := by
  apply le_antisymm
  · by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := sigma_surjective (B := B) hD ⟨B.m₃, h⟩
    have := sigma_val hD j
    rw [hj] at this
    exact absurd j.isLt (by simp at this; omega)
  · by_contra h
    push Not at h
    have := sigma_val (B := B) hD ⟨B.m₁, h⟩
    exact absurd (B.sigma hD ⟨B.m₁, h⟩).isLt (by simp at this; omega)

lemma sigma_eq (hD : D.IsMinimal) (j : Fin B.m₃) :
    B.sigma hD j = ⟨j.val, (m₁_eq_m₃ hD).symm ▸ j.isLt⟩ :=
  Fin.ext (sigma_val hD j)

end TrapeziumBoundary

end SDiagram

end

end BurnsideDehn
