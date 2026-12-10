/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.DiskPres
import BurnsideDehn.SDiagram.Length

/-!
# Weights of cells and diagrams over the disk presentations

W25 (Wagner, arXiv:2509.17841) §8.2 and W20 (Wagner, arXiv:2010.05381) §7.2 (where `f₂ = 1`),
after Ol'shanskii (Polynomially-bounded Dehn functions of groups, J. Comb. Algebra 2 (2018)) and
Ol'shanskii–Sapir. The weight of a cell `Π` is

* `wt(Π) = 1` if `Π` is a `(θ, q)`- or a `(θ, a)`-cell,
* `wt(Π) = C₁ |∂Π|²` if `Π` is a disk,
* `wt(Π) = C₁ ‖∂Π‖² f₂(C₁ ‖∂Π‖) = φ_{C₁}(‖∂Π‖)` if `Π` is an a-cell,

where `|·|` is the modified length of W25 §8.1 (`mlen`) and `‖·‖` the combinatorial length; the
weight `wt(Δ)` of a diagram is the sum of the weights of its cells, and
`φ_C(x) = C x² f₂(C x)`.

## Main definitions

* `phiC C f₂ x = C x² f₂(C x)`.
* `relWt δ C₁ f₂ r`: the weight of a cell with relator `r`, by the letters of `r`: `1` if `r` has a
  θ-letter, `C₁ |r|²` if it has a q-letter and no θ-letter, `φ_{C₁}(‖r‖)` otherwise. On the
  relators of the disk presentations this is the papers' weight (`relWt_of_mem_mRels`,
  `relWt_gSpell`, `relWt_hubWord`, `relWt_omegaWord`, and for cells `cellWt_*`).
* `wt δ C₁ f₂ D`: the weight of a diagram.

## Main results

* `phiC_monotoneOn`: `φ_C` is nondecreasing on the nonnegative reals.
* `phiC_add_le`: superadditivity, `φ_C(x) + φ_C(y) ≤ φ_C(x + y)` for `x, y ≥ 0`.
* `phiC_sub_le`: `φ_C(x - y) ≤ φ_C(x) - C x y f₂(C x)` for `0 ≤ y ≤ x`.

The hypotheses on `f₂` are: `C ≥ 0`, `f₂` nondecreasing on `[0, ∞)` and `f₂(0) ≥ 0`. The papers
assume `f₂` nondecreasing on the nonnegative reals with `f₂(n) ≥ 1` for `n ∈ ℕ` (W25 Theorem 1.2),
which gives `f₂(0) ≥ 1` (`phiC_hyp_of_paper`). The papers state the last inequality for `x ≥ y`;
it also needs `y ≥ 0` (for `y < 0 ≤ x` and `C x f₂(C x) > 0` it fails), which holds where it is
used (`y` is a length).

## Conventions

`|∂Π|` is taken as the modified length of the relator of `Π`; the boundary label of `Π` is the
relator or its inverse (`mlen_invRev`) read from some vertex. `‖∂Π‖` is the number of edges of `∂Π`,
which is the length of the relator (`length_cellDarts`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open Diagram

/-! ### The function `φ_C` -/

/-- `φ_C(x) = C x² f₂(C x)` (W25 §8.2). -/
def phiC (C : ℝ) (f₂ : ℝ → ℝ) (x : ℝ) : ℝ := C * x ^ 2 * f₂ (C * x)

section Phi

variable {C : ℝ} {f₂ : ℝ → ℝ}

/-- The papers' hypotheses on `f₂` (nondecreasing on the nonnegative reals, `f₂(n) ≥ 1` for
`n ∈ ℕ`) give the hypothesis `0 ≤ f₂ 0` used here. -/
lemma phiC_hyp_of_paper (h : ∀ n : ℕ, 1 ≤ f₂ n) : 0 ≤ f₂ 0 := by
  have := h 0
  rw [Nat.cast_zero] at this
  linarith

lemma nonneg_of_monotoneOn (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ f₂ x :=
  hf0.trans (hf (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx)

lemma phiC_nonneg (hC : 0 ≤ C) (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ phiC C f₂ x :=
  mul_nonneg (mul_nonneg hC (sq_nonneg x)) (nonneg_of_monotoneOn hf hf0 (mul_nonneg hC hx))

/-- `φ_C` is nondecreasing on the nonnegative reals (W25 §8.2). -/
theorem phiC_monotoneOn (hC : 0 ≤ C) (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) :
    MonotoneOn (phiC C f₂) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have h1 : C * x ^ 2 ≤ C * y ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hC
  have h2 : f₂ (C * x) ≤ f₂ (C * y) :=
    hf (Set.mem_Ici.2 (mul_nonneg hC hx)) (Set.mem_Ici.2 (mul_nonneg hC hy))
      (mul_le_mul_of_nonneg_left hxy hC)
  exact mul_le_mul h1 h2 (nonneg_of_monotoneOn hf hf0 (mul_nonneg hC hx))
    (mul_nonneg hC (sq_nonneg y))

/-- **`φ_C` is superadditive** (W25 §8.2): `φ_C(x) + φ_C(y) ≤ φ_C(x + y)` for `x, y ≥ 0`. -/
theorem phiC_add_le (hC : 0 ≤ C) (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : phiC C f₂ x + phiC C f₂ y ≤ phiC C f₂ (x + y) := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  have hfx : f₂ (C * x) ≤ f₂ (C * (x + y)) :=
    hf (Set.mem_Ici.2 (mul_nonneg hC hx)) (Set.mem_Ici.2 (mul_nonneg hC hxy))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) hC)
  have hfy : f₂ (C * y) ≤ f₂ (C * (x + y)) :=
    hf (Set.mem_Ici.2 (mul_nonneg hC hy)) (Set.mem_Ici.2 (mul_nonneg hC hxy))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hC)
  have hf' : 0 ≤ f₂ (C * (x + y)) := nonneg_of_monotoneOn hf hf0 (mul_nonneg hC hxy)
  have h1 : C * x ^ 2 * f₂ (C * x) ≤ C * x ^ 2 * f₂ (C * (x + y)) :=
    mul_le_mul_of_nonneg_left hfx (mul_nonneg hC (sq_nonneg x))
  have h2 : C * y ^ 2 * f₂ (C * y) ≤ C * y ^ 2 * f₂ (C * (x + y)) :=
    mul_le_mul_of_nonneg_left hfy (mul_nonneg hC (sq_nonneg y))
  have h3 : C * x ^ 2 + C * y ^ 2 ≤ C * (x + y) ^ 2 := by
    nlinarith [mul_nonneg hC (mul_nonneg hx hy)]
  unfold phiC
  calc C * x ^ 2 * f₂ (C * x) + C * y ^ 2 * f₂ (C * y)
      ≤ C * x ^ 2 * f₂ (C * (x + y)) + C * y ^ 2 * f₂ (C * (x + y)) := add_le_add h1 h2
    _ = (C * x ^ 2 + C * y ^ 2) * f₂ (C * (x + y)) := by ring
    _ ≤ C * (x + y) ^ 2 * f₂ (C * (x + y)) := mul_le_mul_of_nonneg_right h3 hf'

/-- **`φ_C(x - y) ≤ φ_C(x) - C x y f₂(C x)`** for `0 ≤ y ≤ x` (W25 §8.2). -/
theorem phiC_sub_le (hC : 0 ≤ C) (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    phiC C f₂ (x - y) ≤ phiC C f₂ x - C * x * y * f₂ (C * x) := by
  have hxy : 0 ≤ x - y := sub_nonneg.2 hyx
  have hx : 0 ≤ x := hy.trans hyx
  have hfle : f₂ (C * (x - y)) ≤ f₂ (C * x) :=
    hf (Set.mem_Ici.2 (mul_nonneg hC hxy)) (Set.mem_Ici.2 (mul_nonneg hC hx))
      (mul_le_mul_of_nonneg_left (sub_le_self x hy) hC)
  have hf' : 0 ≤ f₂ (C * (x - y)) := nonneg_of_monotoneOn hf hf0 (mul_nonneg hC hxy)
  have h1 : C * (x - y) ^ 2 ≤ C * (x ^ 2 - x * y) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hy hxy]) hC
  have h2 : 0 ≤ C * (x ^ 2 - x * y) := mul_nonneg hC (by nlinarith [mul_nonneg hx hxy])
  unfold phiC
  calc C * (x - y) ^ 2 * f₂ (C * (x - y))
      ≤ C * (x ^ 2 - x * y) * f₂ (C * (x - y)) := mul_le_mul_of_nonneg_right h1 hf'
    _ ≤ C * (x ^ 2 - x * y) * f₂ (C * x) := mul_le_mul_of_nonneg_left hfle h2
    _ = C * x ^ 2 * f₂ (C * x) - C * x * y * f₂ (C * x) := by ring

end Phi

/-! ### Weights -/

variable {Q : Type u} {Y : Type v} {R : Type w}

section RelWt

variable (S : SMachine Q Y R) [DecidableEq Y] (δ C₁ : ℝ) (f₂ : ℝ → ℝ)

/-- The weight of a cell with relator `r` (W25 §8.2): `1` if `r` has a θ-letter (a `(θ, q)`- or
`(θ, a)`-cell), `C₁ |r|²` if `r` has a q-letter and no θ-letter (a disk), and `φ_{C₁}(‖r‖)`
otherwise (an a-cell). -/
def relWt (r : Word S.Gen) : ℝ :=
  if r.any (fun p => isT S p.1) then 1
  else if r.any (fun p => isQ S p.1) then C₁ * mlen S δ r ^ 2
  else phiC C₁ f₂ r.length

lemma relWt_thetaQWord (r : R) (i : Fin (S.N + 1)) : relWt S δ C₁ f₂ (thetaQWord S r i) = 1 := by
  simp [relWt, thetaQWord, tLetter, qLetter, isT]

omit [DecidableEq Y] in
lemma relWt_thetaAWord (r : R) (i : Fin (S.N + 1)) (a : Y) :
    relWt S δ C₁ f₂ (thetaAWord S r i a) = 1 := by
  simp [relWt, thetaAWord, tLetter, isT]

/-- `(θ, q)`- and `(θ, a)`-relators have weight `1`. -/
lemma relWt_of_mem_mRels {r : Word S.Gen} (hr : r ∈ mRels S) : relWt S δ C₁ f₂ r = 1 := by
  rcases hr with ⟨⟨r, i⟩, rfl⟩ | ⟨r, i, a, -, rfl⟩
  · exact relWt_thetaQWord S δ C₁ f₂ r i
  · exact relWt_thetaAWord S δ C₁ f₂ r i a

/-- A disk relator (an S-machine word written out) has weight `C₁ |r|²`. -/
lemma relWt_gSpell (W : SMachineEmulation.Word Q Y) :
    relWt S δ C₁ f₂ (gSpell S W) = C₁ * mlen S δ (gSpell S W) ^ 2 := by
  have ht : (gSpell S W).any (fun p => isT S p.1) = false :=
    List.any_eq_false.mpr fun p hp => by simp [gSpell_noneOf_t S W p hp]
  have hmem : gLetter S (SMachineEmulation.Word.stLetter (W.l 0)) ∈ gSpell S W :=
    List.mem_map_of_mem List.mem_cons_self
  have hq : (gSpell S W).any (fun p => isQ S p.1) = true :=
    List.any_eq_true.mpr ⟨_, hmem, rfl⟩
  simp [relWt, ht, hq]

/-- An a-relator has weight `φ_{C₁}(‖r‖)`. -/
lemma relWt_omegaWord (x : FreeGroup Y) :
    relWt S δ C₁ f₂ (omegaWord S x) = phiC C₁ f₂ (omegaWord S x).length := by
  have ht : (omegaWord S x).any (fun p => isT S p.1) = false :=
    List.any_eq_false.mpr fun p hp => by simp [omegaWord_noneOf_t S x p hp]
  have hq : (omegaWord S x).any (fun p => isQ S p.1) = false :=
    List.any_eq_false.mpr fun p hp => by simp [omegaWord_noneOf_q S x p hp]
  simp [relWt, ht, hq]

end RelWt

/-- The hub (the disk of the accept configuration) has weight `C₁ |W_ac|²`. -/
lemma relWt_hubWord (S : RecSMachine Q Y R) [DecidableEq Y] (δ C₁ : ℝ) (f₂ : ℝ → ℝ) :
    relWt S.toSMachine δ C₁ f₂ (hubWord S) = C₁ * mlen S.toSMachine δ (hubWord S) ^ 2 := by
  rw [← gSpell_accConfig]
  exact relWt_gSpell S.toSMachine δ C₁ f₂ _

section Cells

variable {S : SMachine Q Y R} [DecidableEq Y] (δ C₁ : ℝ) (f₂ : ℝ → ℝ) {P : Presentation S.Gen}
  {w : Word S.Gen}

/-- The weight `wt(Δ)` of a diagram: the sum of the weights of its cells (W25 §8.2). -/
def wt (D : Diagram P w) : ℝ := ∑ c, relWt S δ C₁ f₂ (D.relator c)

variable {D : Diagram P w}

omit [DecidableEq Y] in
/-- The number of edges `‖∂Π‖` of a cell is the length of its relator. -/
lemma length_cellDarts (c : D.Cell) : (D.cellDarts c).length = (D.relator c).length := by
  have h := congrArg List.length (D.cellDarts_label c)
  rw [List.length_map] at h
  rw [h, signedWord]
  split_ifs <;> simp [FreeGroup.invRev_length]

lemma cellWt_of_isTQCell {c : D.Cell} (hc : IsTQCell D c) : relWt S δ C₁ f₂ (D.relator c) = 1 := by
  obtain ⟨r, i, h⟩ := hc
  rw [h]
  exact relWt_thetaQWord S δ C₁ f₂ r i

omit [DecidableEq Y] in
lemma cellWt_of_isTACell {c : D.Cell} (hc : IsTACell D c) : relWt S δ C₁ f₂ (D.relator c) = 1 := by
  obtain ⟨r, i, a, -, h⟩ := hc
  rw [h]
  exact relWt_thetaAWord S δ C₁ f₂ r i a

/-- A disk `Π` has weight `C₁ |∂Π|²`. -/
lemma cellWt_of_disk {Dw : Set (SMachineEmulation.Word Q Y)} {c : D.Cell}
    (hc : D.relator c ∈ diskRels S Dw) :
    relWt S δ C₁ f₂ (D.relator c) = C₁ * mlen S δ (D.relator c) ^ 2 := by
  obtain ⟨W, -, h⟩ := hc
  rw [← h]
  exact relWt_gSpell S δ C₁ f₂ W

/-- An a-cell `π` has weight `φ_{C₁}(‖∂π‖)`. -/
lemma cellWt_of_isACell {Ω : Set (FreeGroup Y)} {c : D.Cell} (hc : IsACell (Ω := Ω) D c) :
    relWt S δ C₁ f₂ (D.relator c) = phiC C₁ f₂ (D.cellDarts c).length := by
  obtain ⟨x, -, h⟩ := hc
  rw [length_cellDarts, h]
  exact relWt_omegaWord S δ C₁ f₂ x

end Cells

/-- Over the disk presentation of `G_Ω(S)` every cell is a `(θ, q)`-cell, a `(θ, a)`-cell, an
a-cell, the hub or a disk. -/
lemma cell_cases_gΩDisk {S : RecSMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)}
    {Dw : Set (SMachineEmulation.Word Q Y)} {w : Word S.Gen} {D : Diagram (gΩDiskPres S Ω Dw) w}
    (c : D.Cell) :
    IsTQCell D c ∨ IsTACell D c ∨ IsACell (Ω := Ω) D c ∨ D.relator c = hubWord S ∨
      D.relator c ∈ diskRels S.toSMachine Dw := by
  rcases D.relator_mem c with ((h | ⟨x, hx, h⟩) | h) | h
  · rcases relator_cases_of_mem_mRels h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨x, hx, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end SDiagram

end

end BurnsideDehn
