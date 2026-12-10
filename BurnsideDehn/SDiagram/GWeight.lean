/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.DiskWeight

/-!
# G-weight

W25 (Wagner, arXiv:2509.17841) §9.4 and W20 (Wagner, arXiv:2010.05381) §8.6, after the G-area of
Ol'shanskii–Sapir. Some subdiagrams of a diagram are special (in the papers: big and impeding
a-trapezia, whose definitions depend on the machine) and carry a G-weight, at most half of their
weight. A covering of a diagram `Δ` is a family of subdiagrams of `Δ`, each a single cell or a
special subdiagram, containing every cell of `Δ`, such that two different members meet only if both
are special and they meet in a q-band. The G-weight of a covering is the sum of the G-weights of its
members (a single cell has its weight as G-weight), and the G-weight `wt_G(Δ)` of `Δ` is the least
G-weight of a covering.

Subdiagrams are represented by their sets of cells. The construction is done for an abstract set of
cells (`GWeight.Data`): the weights of cells, the special cell sets with their G-weights, and the
cell sets along which two members of a covering may meet; `SDiagram.gData` instantiates it for a
diagram over an S-machine presentation, with the weights `relWt` of W25 §8.2 and the cell sets of
q-bands.

## Main definitions

* `BurnsideDehn.GWeight.Data.IsCovering`: coverings.
* `BurnsideDehn.GWeight.Data.wtG`: the G-weight, the least G-weight of a covering.
* `BurnsideDehn.SDiagram.gData`: the data for a diagram, overlapping along q-bands.
* `BurnsideDehn.GWeight.capGw`: the papers' G-weight of a special subdiagram, the minimum of half
  its weight and a given bound.

## Main results

* `BurnsideDehn.GWeight.Data.exists_isCovering_eq`: the minimum is attained.
* `BurnsideDehn.GWeight.Data.wtG_le_sum_wt`: `wt_G(Δ) ≤ wt(Δ)`.
* `BurnsideDehn.GWeight.Data.wtG_le_sum`: **W25 Lemma 9.12 (W20 Lemma 8.10)**: if every cell of
  `Δ` lies in one of the subdiagrams `Δ₁, …, Δₘ` of `Δ`, and any nonempty intersection `Δᵢ ∩ Δⱼ`
  (`i ≠ j`) is a q-band, then `wt_G(Δ) ≤ ∑ wt_G(Δᵢ)`.
* `BurnsideDehn.SDiagram.wtG_le_sum_gData`: the same for diagrams.

## The proof of Lemma 9.12

The papers take the union of coverings of the `Δᵢ` of least G-weight. Two facts are used without
comment there, and are hypotheses here:

* the G-weights of cells and special subdiagrams are nonnegative (true for the papers' weights);
* two special subdiagrams that meet inside a q-band meet in a q-band (`hOv`). For a-trapezia this
  holds because an a-trapezium meets a q-band in a segment of it, and two segments of a band meet in
  a segment; a-trapezia as subdiagrams are not defined in this repository, so it is kept as a
  hypothesis on the special subdiagrams.

The union itself need not be a covering: a cell of a common q-band `Δᵢ ∩ Δⱼ` may be a single-cell
member of the covering of `Δᵢ` and lie in a special member of the covering of `Δⱼ`. Such single-cell
members are dropped, which only lowers the G-weight.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace GWeight

/-- A member of a covering: a single cell, or a special subdiagram given by its set of cells. -/
inductive Piece (C : Type*) where
  | cell (c : C)
  | special (s : Finset C)
  deriving DecidableEq

variable {C : Type*}

namespace Piece

/-- The cells of a member of a covering. -/
def cells : Piece C → Finset C
  | cell c => {c}
  | special s => s

@[simp] lemma cells_cell (c : C) : (cell c).cells = {c} := rfl

@[simp] lemma cells_special (s : Finset C) : (special s).cells = s := rfl

/-- A member of a covering is special if it is not a single cell. -/
def IsSpecial : Piece C → Prop
  | cell _ => False
  | special _ => True

end Piece

/-- The data defining a G-weight on subdiagrams with cells in `C`: the weights of cells, the special
cell sets (in the papers, big and impeding a-trapezia) with their G-weights, and the cell sets along
which two members of a covering may meet (in the papers, q-bands). -/
structure Data (C : Type*) where
  /-- The weight of a cell. -/
  wt : C → ℝ
  /-- The special cell sets. -/
  Special : Finset C → Prop
  /-- The G-weight of a special cell set. -/
  gw : Finset C → ℝ
  /-- The cell sets along which two members of a covering may meet. -/
  Overlap : Finset C → Prop

namespace Data

variable [DecidableEq C] (G : Data C)

/-- The G-weight of a member of a covering: the weight of a single cell, the G-weight of a special
subdiagram. -/
def value : Piece C → ℝ
  | .cell c => G.wt c
  | .special s => G.gw s

/-- A **covering** of the subdiagram with cells `U` (W25 §9.4, W20 §8.6): every member is a single
cell of `U` or a special subdiagram of `U`, every cell of `U` lies in a member, and two different
members meet only if both are special and their common cells form an `Overlap` set (a q-band). -/
structure IsCovering (U : Finset C) (P : Finset (Piece C)) : Prop where
  subset : ∀ p ∈ P, p.cells ⊆ U
  special : ∀ s, Piece.special s ∈ P → G.Special s
  cover : ∀ c ∈ U, ∃ p ∈ P, c ∈ p.cells
  overlap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (p.cells ∩ q.cells).Nonempty →
    p.IsSpecial ∧ q.IsSpecial ∧ G.Overlap (p.cells ∩ q.cells)

/-- The G-weight of a covering: the sum of the G-weights of its members. -/
def coveringWt (P : Finset (Piece C)) : ℝ := ∑ p ∈ P, G.value p

/-- The **G-weight** `wt_G` of the subdiagram with cells `U`: the least G-weight of its coverings
(W25 §9.4, W20 §8.6). -/
def wtG (U : Finset C) : ℝ := sInf (G.coveringWt '' {P | G.IsCovering U P})

/-- The possible members of a covering of `U`. -/
def pieces (U : Finset C) : Finset (Piece C) :=
  U.image Piece.cell ∪ U.powerset.image Piece.special

omit G in
lemma mem_pieces {U : Finset C} {p : Piece C} (h : p.cells ⊆ U) : p ∈ pieces U := by
  cases p with
  | cell c =>
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h (Finset.mem_singleton_self c)))
  | special s =>
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr h))

/-- There are finitely many coverings. -/
lemma finite_coverings (U : Finset C) : {P | G.IsCovering U P}.Finite :=
  (pieces U).powerset.finite_toSet.subset fun _ hP =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun p hp => mem_pieces (hP.subset p hp))

/-- The cells of `U` form a covering of `U`. -/
theorem isCovering_cells (U : Finset C) : G.IsCovering U (U.image Piece.cell) where
  subset p hp := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    simpa using hc
  special s hs := by
    obtain ⟨c, -, h⟩ := Finset.mem_image.mp hs
    cases h
  cover c hc := ⟨Piece.cell c, Finset.mem_image_of_mem _ hc, Finset.mem_singleton_self c⟩
  overlap p hp q hq hpq hne := by
    exfalso
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x, hx⟩ := hne
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
    rw [Piece.cells_cell, Finset.mem_singleton] at h1 h2
    exact hpq (by rw [← h1, ← h2])

/-- The G-weight of a subdiagram is at most the G-weight of any of its coverings. -/
theorem wtG_le {U : Finset C} {P : Finset (Piece C)} (hP : G.IsCovering U P) :
    G.wtG U ≤ G.coveringWt P :=
  csInf_le ((G.finite_coverings U).image _).bddBelow ⟨P, hP, rfl⟩

/-- The G-weight of a subdiagram is the G-weight of one of its coverings. -/
theorem exists_isCovering_eq (U : Finset C) :
    ∃ P, G.IsCovering U P ∧ G.coveringWt P = G.wtG U := by
  have hne : (G.coveringWt '' {P | G.IsCovering U P}).Nonempty :=
    ⟨_, _, G.isCovering_cells U, rfl⟩
  exact hne.csInf_mem ((G.finite_coverings U).image _)

/-- `wt_G(Δ) ≤ wt(Δ)` (W25 §9.4, W20 §8.6): the cells form a covering. -/
theorem wtG_le_sum_wt (U : Finset C) : G.wtG U ≤ ∑ c ∈ U, G.wt c := by
  refine (G.wtG_le (G.isCovering_cells U)).trans_eq ?_
  rw [coveringWt, Finset.sum_image (fun c _ d _ h => Piece.cell.inj h)]
  rfl

omit [DecidableEq C] in
lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s.biUnion t, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.biUnion_insert] at hf ⊢
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
      Finset.sum_nonneg fun a ha => hf a (Finset.mem_union_left _ (Finset.mem_inter.mp ha).1)
    have h3 := ih fun a ha => hf a (Finset.mem_union_right _ ha)
    linarith

/-- **W25 Lemma 9.12 (W20 Lemma 8.10).** Let the subdiagrams with cells `Ui i` of the subdiagram
with cells `U` contain every cell of `U`, and let any nonempty intersection `Ui i ∩ Ui j` (`i ≠ j`)
be an `Overlap` set (a q-band). Then `wt_G(U) ≤ ∑ᵢ wt_G(Ui i)`.

The hypotheses `hwt`, `hgw` (G-weights are nonnegative) and `hOv` (two special subdiagrams meeting
inside a q-band meet in a q-band) are used implicitly by the papers. -/
theorem wtG_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset C) (Ui : ι → Finset C)
    (hsub : ∀ i, Ui i ⊆ U) (hcov : ∀ c ∈ U, ∃ i, c ∈ Ui i)
    (hint : ∀ i j, i ≠ j → (Ui i ∩ Ui j).Nonempty → G.Overlap (Ui i ∩ Ui j))
    (hOv : ∀ B s t, G.Overlap B → G.Special s → G.Special t → (s ∩ t).Nonempty → s ∩ t ⊆ B →
      G.Overlap (s ∩ t))
    (hwt : ∀ c, 0 ≤ G.wt c) (hgw : ∀ s, G.Special s → 0 ≤ G.gw s) :
    G.wtG U ≤ ∑ i, G.wtG (Ui i) := by
  classical
  choose P hP hPw using fun i => G.exists_isCovering_eq (Ui i)
  set A := Finset.univ.biUnion P with hAdef
  have hA : ∀ p ∈ A, ∃ i, p ∈ P i := fun p hp => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i, hi⟩
  have hAm : ∀ i, ∀ p ∈ P i, p ∈ A := fun i p hp =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
  have hnn : ∀ p ∈ A, 0 ≤ G.value p := by
    intro p hp
    obtain ⟨i, hi⟩ := hA p hp
    cases p with
    | cell c => exact hwt c
    | special s => exact hgw s ((hP i).special s hi)
  -- drop the single cells lying in a special member
  set P' := A.filter fun p => ∀ d, p = Piece.cell d → ¬ ∃ s, Piece.special s ∈ A ∧ d ∈ s
    with hP'def
  have hcov' : G.IsCovering U P' := by
    refine ⟨fun p hp => ?_, fun s hs => ?_, fun c hc => ?_, fun p hp q hq hpq hne => ?_⟩
    · obtain ⟨i, hi⟩ := hA p (Finset.mem_filter.mp hp).1
      exact ((hP i).subset p hi).trans (hsub i)
    · obtain ⟨i, hi⟩ := hA _ (Finset.mem_filter.mp hs).1
      exact (hP i).special s hi
    · obtain ⟨i, hi⟩ := hcov c hc
      obtain ⟨p, hp, hcp⟩ := (hP i).cover c hi
      by_cases hs : ∃ s, Piece.special s ∈ A ∧ c ∈ s
      · obtain ⟨s, hsA, hcs⟩ := hs
        exact ⟨_, Finset.mem_filter.mpr ⟨hsA, fun d hd => by cases hd⟩, hcs⟩
      · refine ⟨p, Finset.mem_filter.mpr ⟨hAm i p hp, fun d hd => ?_⟩, hcp⟩
        subst hd
        rw [Piece.cells_cell, Finset.mem_singleton] at hcp
        subst hcp
        exact hs
    · obtain ⟨hpA, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqA, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxp, hxq⟩ := Finset.mem_inter.mp hx
      cases p with
      | cell c =>
        exfalso
        rw [Piece.cells_cell, Finset.mem_singleton] at hxp
        subst hxp
        cases q with
        | cell d =>
          rw [Piece.cells_cell, Finset.mem_singleton] at hxq
          exact hpq (by rw [hxq])
        | special t => exact hpk x rfl ⟨t, hqA, hxq⟩
      | special s =>
        cases q with
        | cell d =>
          exfalso
          rw [Piece.cells_cell, Finset.mem_singleton] at hxq
          subst hxq
          exact hqk x rfl ⟨s, hpA, hxp⟩
        | special t =>
          refine ⟨trivial, trivial, ?_⟩
          obtain ⟨i, hi⟩ := hA _ hpA
          obtain ⟨j, hj⟩ := hA _ hqA
          by_cases hij : i = j
          · subst hij
            exact ((hP i).overlap _ hi _ hj hpq ⟨x, hx⟩).2.2
          · have hs := (hP i).subset _ hi
            have ht := (hP j).subset _ hj
            exact hOv _ s t (hint i j hij ⟨x, Finset.mem_inter.mpr ⟨hs hxp, ht hxq⟩⟩)
              ((hP i).special s hi) ((hP j).special t hj) ⟨x, hx⟩ (Finset.inter_subset_inter hs ht)
  calc G.wtG U ≤ G.coveringWt P' := G.wtG_le hcov'
    _ ≤ G.coveringWt A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => hnn p hp
    _ ≤ ∑ i, G.coveringWt (P i) := sum_biUnion_le_of_nonneg _ _ _ hnn
    _ = ∑ i, G.wtG (Ui i) := Finset.sum_congr rfl fun i _ => hPw i

end Data

/-- The papers' G-weight of a special subdiagram (W25 §9.4, W20 §8.6): the minimum of half its
weight and a bound `B` (for big and impeding a-trapezia, an expression in the height and the
lengths of the top and bottom). -/
def capGw (wt : C → ℝ) (B : Finset C → ℝ) (s : Finset C) : ℝ := min ((∑ c ∈ s, wt c) / 2) (B s)

lemma capGw_le_half (wt : C → ℝ) (B : Finset C → ℝ) (s : Finset C) :
    capGw wt B s ≤ (∑ c ∈ s, wt c) / 2 :=
  min_le_left _ _

lemma capGw_nonneg {wt : C → ℝ} {B : Finset C → ℝ} {s : Finset C} (hwt : ∀ c, 0 ≤ wt c)
    (hB : 0 ≤ B s) : 0 ≤ capGw wt B s :=
  le_min (div_nonneg (Finset.sum_nonneg fun c _ => hwt c) zero_le_two) hB

end GWeight

namespace SDiagram

open Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R}
  {P : Presentation S.Gen} {w : Word S.Gen}

/-- The cell sets of the q-bands of a diagram. -/
def IsQBandCells (D : Diagram P w) [DecidableEq D.Cell] (B : Finset D.Cell) : Prop :=
  ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart), IsQBand D m cell y ∧
    B = Finset.univ.image cell

/-- The G-weight data of a diagram over an S-machine presentation (W25 §9.4, W20 §8.6): the weights
`relWt` of W25 §8.2 for cells, the special subdiagrams `Special` (big and impeding a-trapezia) with
G-weights `gw`, members of coverings meeting along q-bands. -/
def gData (δ C₁ : ℝ) (f₂ : ℝ → ℝ) (D : Diagram P w) [DecidableEq D.Cell]
    (Special : Finset D.Cell → Prop)
    (gw : Finset D.Cell → ℝ) : GWeight.Data D.Cell where
  wt c := relWt S δ C₁ f₂ (D.relator c)
  Special := Special
  gw := gw
  Overlap := IsQBandCells D

/-- Cell weights are nonnegative, under the papers' hypotheses on `C₁` and `f₂`. -/
lemma relWt_nonneg {δ C₁ : ℝ} {f₂ : ℝ → ℝ} (hC : 0 ≤ C₁) (hf : MonotoneOn f₂ (Set.Ici 0))
    (hf0 : 0 ≤ f₂ 0) (r : Word S.Gen) : 0 ≤ relWt S δ C₁ f₂ r := by
  unfold relWt
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg hC (sq_nonneg _)
  · exact phiC_nonneg hC hf hf0 (Nat.cast_nonneg _)

/-- **W25 Lemma 9.12 (W20 Lemma 8.10)** for a diagram `D` over an S-machine presentation: if every
cell of the subdiagram `U` lies in one of the subdiagrams `Ui i ⊆ U`, and any nonempty intersection
`Ui i ∩ Ui j` (`i ≠ j`) is the set of cells of a q-band, then `wt_G(U) ≤ ∑ᵢ wt_G(Ui i)`. The
special subdiagrams have nonnegative G-weight and meet inside a q-band only in a q-band (`hOv`). -/
theorem wtG_le_sum_gData {δ C₁ : ℝ} {f₂ : ℝ → ℝ} (hC : 0 ≤ C₁) (hf : MonotoneOn f₂ (Set.Ici 0))
    (hf0 : 0 ≤ f₂ 0) (D : Diagram P w) [DecidableEq D.Cell] {Special : Finset D.Cell → Prop}
    {gw : Finset D.Cell → ℝ}
    (hgw : ∀ s, Special s → 0 ≤ gw s)
    (hOv : ∀ B s t, IsQBandCells D B → Special s → Special t → (s ∩ t).Nonempty → s ∩ t ⊆ B →
      IsQBandCells D (s ∩ t))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset D.Cell) (Ui : ι → Finset D.Cell)
    (hsub : ∀ i, Ui i ⊆ U) (hcov : ∀ c ∈ U, ∃ i, c ∈ Ui i)
    (hint : ∀ i j, i ≠ j → (Ui i ∩ Ui j).Nonempty → IsQBandCells D (Ui i ∩ Ui j)) :
    (gData δ C₁ f₂ D Special gw).wtG U ≤ ∑ i, (gData δ C₁ f₂ D Special gw).wtG (Ui i) :=
  GWeight.Data.wtG_le_sum _ U Ui hsub hcov hint hOv
    (fun c => relWt_nonneg hC hf hf0 (D.relator c)) hgw

/-- `wt_G(Δ) ≤ wt(Δ)` for a diagram over an S-machine presentation. -/
theorem wtG_le_wt (δ C₁ : ℝ) (f₂ : ℝ → ℝ) (D : Diagram P w) [DecidableEq D.Cell]
    (Special : Finset D.Cell → Prop)
    (gw : Finset D.Cell → ℝ) :
    (gData δ C₁ f₂ D Special gw).wtG Finset.univ ≤ wt δ C₁ f₂ D :=
  GWeight.Data.wtG_le_sum_wt _ _

end SDiagram

end

end BurnsideDehn
