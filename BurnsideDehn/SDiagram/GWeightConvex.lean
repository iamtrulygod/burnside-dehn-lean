/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.GWeight

/-!
# Lemma 9.12 for subdiagrams that meet q-bands in intervals

W25 (Wagner, arXiv:2509.17841) Lemma 9.12, W20 (Wagner, arXiv:2010.05381) Lemma 8.10. In
`SDiagram.wtG_le_sum_gData` the special subdiagrams (big and impeding a-trapezia) are assumed to meet
inside a q-band only in a q-band (`hOv`). This file reduces that hypothesis to a property of each
special subdiagram separately: a set of cells is **q-convex** if it meets every q-band of the diagram
in an interval of the band (`IsQConvex`). Two q-convex sets that meet inside a q-band meet in a
segment of it, which is a q-band (`isQBandCells_inter`).

An a-trapezium is q-convex: a maximal q-band of the diagram meets an a-trapezium in one of the
maximal q-bands of the a-trapezium, since each maximal q-band of the a-trapezium crosses every maximal
θ-band of the a-trapezium, and a θ-band and a q-band cross at most once
(`IsSPres.anyTBand_qBand_cross_at_most_once`). This needs a-trapezia as subdiagrams of a diagram
together with their decomposition into maximal θ-bands and q-bands, which this repository does not
define; so q-convexity of the special subdiagrams is a hypothesis of `wtG_le_sum_gData_of_convex`.

## Main results

* `BurnsideDehn.SDiagram.isQBandCells_inter`: two q-convex sets meeting inside a q-band meet in a
  q-band.
* `BurnsideDehn.SDiagram.wtG_le_sum_gData_of_convex`: W25 Lemma 9.12 for q-convex special
  subdiagrams.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R}
  {P : Presentation S.Gen} {w : Word S.Gen}

/-- A set of cells is **q-convex** if it meets every q-band of the diagram in an interval of the
band: if it contains the cells `i` and `k` of a q-band, it contains the cells between them. -/
def IsQConvex (D : Diagram P w) (s : Finset D.Cell) : Prop :=
  ∀ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart), IsQBand D m cell y →
    ∀ i j k : Fin m, i ≤ j → j ≤ k → cell i ∈ s → cell k ∈ s → cell j ∈ s

variable {D : Diagram P w} [DecidableEq D.Cell]

/-- **Two q-convex sets that meet inside a q-band meet in a q-band.** -/
theorem isQBandCells_inter {s t B : Finset D.Cell} (hs : IsQConvex D s) (ht : IsQConvex D t)
    (hB : IsQBandCells D B) (hne : (s ∩ t).Nonempty) (hsub : s ∩ t ⊆ B) :
    IsQBandCells D (s ∩ t) := by
  obtain ⟨m, cell, y, hQ, rfl⟩ := hB
  set I := Finset.univ.filter fun i : Fin m => cell i ∈ s ∩ t with hI
  have hIne : I.Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsub hc)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  set p := I.min' hIne with hp
  set q := I.max' hIne with hq
  have hpI : cell p ∈ s ∩ t := (Finset.mem_filter.mp (I.min'_mem hIne)).2
  have hqI : cell q ∈ s ∩ t := (Finset.mem_filter.mp (I.max'_mem hIne)).2
  have hpq : p ≤ q := I.min'_le_max' hIne
  have hmem : ∀ j : Fin m, cell j ∈ s ∩ t ↔ p ≤ j ∧ j ≤ q := by
    intro j
    constructor
    · intro hj
      have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact ⟨I.min'_le j hjI, I.le_max' j hjI⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨hps, hpt⟩ := Finset.mem_inter.mp hpI
      obtain ⟨hqs, hqt⟩ := Finset.mem_inter.mp hqI
      exact Finset.mem_inter.mpr ⟨hs m cell y hQ p j q h1 h2 hps hqs,
        ht m cell y hQ p j q h1 h2 hpt hqt⟩
  have hqm : p.val + (q.val - p.val) < m := by
    have := q.isLt
    omega
  refine ⟨q.val - p.val + 1, _, _, hQ.segment p.val (q.val - p.val) hqm, ?_⟩
  ext c
  constructor
  · intro hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsub hc)
    obtain ⟨h1, h2⟩ := (hmem j).mp hc
    have h1' : p.val ≤ j.val := h1
    have h2' : j.val ≤ q.val := h2
    refine Finset.mem_image.mpr ⟨⟨j.val - p.val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact congrArg cell (Fin.ext (by show p.val + (j.val - p.val) = j.val; omega))
  · intro hc
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
    have hr := r.isLt
    refine (hmem _).mpr ⟨?_, ?_⟩
    · show p.val ≤ p.val + r.val
      omega
    · show p.val + r.val ≤ q.val
      omega

/-- **W25 Lemma 9.12 (W20 Lemma 8.10)** for q-convex special subdiagrams: if every cell of the
subdiagram `U` lies in one of the subdiagrams `Ui i ⊆ U`, and any nonempty intersection `Ui i ∩ Ui j`
(`i ≠ j`) is the set of cells of a q-band, then `wt_G(U) ≤ ∑ᵢ wt_G(Ui i)`, provided the special
subdiagrams have nonnegative G-weight and are q-convex. -/
theorem wtG_le_sum_gData_of_convex {δ C₁ : ℝ} {f₂ : ℝ → ℝ} (hC : 0 ≤ C₁)
    (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) (D : Diagram P w) [DecidableEq D.Cell]
    {Special : Finset D.Cell → Prop} {gw : Finset D.Cell → ℝ}
    (hgw : ∀ s, Special s → 0 ≤ gw s) (hconv : ∀ s, Special s → IsQConvex D s)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset D.Cell) (Ui : ι → Finset D.Cell)
    (hsub : ∀ i, Ui i ⊆ U) (hcov : ∀ c ∈ U, ∃ i, c ∈ Ui i)
    (hint : ∀ i j, i ≠ j → (Ui i ∩ Ui j).Nonempty → IsQBandCells D (Ui i ∩ Ui j)) :
    (gData δ C₁ f₂ D Special gw).wtG U ≤ ∑ i, (gData δ C₁ f₂ D Special gw).wtG (Ui i) :=
  wtG_le_sum_gData hC hf hf0 D hgw
    (fun _ s t hB hs ht hne hsub => isQBandCells_inter (hconv s hs) (hconv t ht) hB hne hsub)
    U Ui hsub hcov hint

end SDiagram

end

end BurnsideDehn
