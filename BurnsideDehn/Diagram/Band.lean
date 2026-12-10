/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Subdiagram

/-!
# Z-bands

Bands in van Kampen diagrams, for an arbitrary presentation and an arbitrary set `Z` of
generators (W20 §6.2, and W25 §7.2, where W20 is Wagner, arXiv:2010.05381, and W25 is Wagner,
arXiv:2509.17841). A `Z`-band of length `m ≥ 1` is a sequence of distinct cells
`Π₁, …, Πₘ` such that consecutive cells share an edge `eᵢ` labelled by a letter of `Z^{±1}`, the
contour of `Πᵢ` has exactly two such edges, `eᵢ₋₁⁻¹` and `eᵢ`, and the labels of `eᵢ₋₁` and `eᵢ`
have the same sign. A band with `e₀ = eₘ` is a `Z`-annulus.

## The model

Edges are pairs of darts `x`, `edge x` (`Diagram.pairing.edge`). A band of length `m` is recorded
by its distinct cells `cell 0, …, cell (m-1)` and by darts `y 0, …, y m` of its edges
`e₀, …, eₘ`, oriented along the band: `edge (y i)` lies on `cell i` and `y (i+1)` lies on `cell i`
(`BandStep`). The sign condition says that all the darts `y i` carry letters of the same sign.
Length `0` bands (single `Z`-edges) are the case `m = 0`.

## Main definitions

* `BurnsideDehn.Diagram.IsZDart`, `BandStep`, `IsBandCell`.
* `BurnsideDehn.Diagram.IsBand`, `IsAnnulus`, `IsMaximal` (a band that can be continued at
  neither end).
* `BurnsideDehn.Diagram.arc`, `IsBand.bot`, `IsBand.top`: the sides of a band, as lists of darts.

## Main results

* `BurnsideDehn.Diagram.BandStep.unique_right`, `BandStep.unique_left`: a band continues in at most
  one way in each direction, so distinct maximal bands cannot share a cell
  (`BandStep.cell_eq`).
* `BurnsideDehn.Diagram.IsMaximal.end_cases`, `IsMaximal.start_cases`: a maximal band starts and
  ends on the contour or on a cell that is not a band cell.
* `BurnsideDehn.Diagram.IsMaximal.ends_on_contour`: if every cell with a `Z`-edge is a band cell
  (as for θ-letters in W20 §6.1), every maximal band starts and ends on the contour.
* `BurnsideDehn.Diagram.IsBand.side_not_isZDart`: the sides of a band carry no `Z`-letters.
* `BurnsideDehn.Diagram.cross_at_most_once`: if there are no `(Z₁, Z₂)`-annuli (pairs of a
  `Z₁`-band and a `Z₂`-band of length at least `2` meeting exactly in their first and last cells),
  a `Z₁`-band and a `Z₂`-band have at most one common cell.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

noncomputable section

namespace Diagram

variable {P : Presentation X} {w : Word X} (D : Diagram P w) (Z : Set X)

/-- A `Z`-dart: a side labelled by a letter of `Z^{±1}`. -/
def IsZDart (x : D.Dart) : Prop := (D.label x).1 ∈ Z

variable {D Z}

lemma isZDart_edge {x : D.Dart} : D.IsZDart Z (D.pairing.edge x) ↔ D.IsZDart Z x := by
  simp only [IsZDart, D.paired, invLetter]

lemma sign_edge (x : D.Dart) : (D.label (D.pairing.edge x)).2 = !(D.label x).2 := by
  simp only [D.paired, invLetter]

variable (D Z)

/-- Two consecutive edges of a `Z`-band through the cell `c`: `edge y` and `y'` are the two
`Z`-darts of `c`, and the letters of `y` and `y'` have the same sign (the labels of `eᵢ₋₁` and
`eᵢ` are both positive or both negative). -/
structure BandStep (c : D.Cell) (y y' : D.Dart) : Prop where
  isZ : D.IsZDart Z y
  isZ' : D.IsZDart Z y'
  mem : D.pairing.edge y ∈ D.cellDarts c
  mem' : y' ∈ D.cellDarts c
  ne : D.pairing.edge y ≠ y'
  only : ∀ z ∈ D.cellDarts c, D.IsZDart Z z → z = D.pairing.edge y ∨ z = y'
  sign : (D.label y').2 = (D.label y).2

/-- A band cell: a cell with exactly two `Z`-darts, carrying letters of opposite signs (these are
the cells that can occur in a `Z`-band). -/
def IsBandCell (c : D.Cell) : Prop :=
  ∃ u ∈ D.cellDarts c, ∃ v ∈ D.cellDarts c, u ≠ v ∧ D.IsZDart Z u ∧ D.IsZDart Z v ∧
    (D.label u).2 ≠ (D.label v).2 ∧ ∀ z ∈ D.cellDarts c, D.IsZDart Z z → z = u ∨ z = v

/-- A `Z`-band of length `m`: distinct cells `cell i` and darts `y 0, …, y m` of its `Z`-edges, with
`edge (y i)` and `y (i+1)` the two `Z`-darts of `cell i`. -/
structure IsBand (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop where
  isZ : ∀ i, D.IsZDart Z (y i)
  step : ∀ i : Fin m, D.BandStep Z (cell i) (y i.castSucc) (y i.succ)
  injective : Function.Injective cell

/-- A `Z`-annulus: a band of positive length with `e₀ = eₘ`. -/
def IsAnnulus (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsBand Z m cell y ∧ 0 < m ∧ y 0 = y (Fin.last m)

/-- A maximal band: a band that can be continued at neither end. -/
def IsMaximal (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsBand Z m cell y ∧ (¬ ∃ c y', D.BandStep Z c (y (Fin.last m)) y') ∧
    ¬ ∃ c y', D.BandStep Z c y' (y 0)

variable {D Z}

lemma BandStep.isBandCell {c : D.Cell} {y y' : D.Dart} (h : D.BandStep Z c y y') :
    D.IsBandCell Z c :=
  ⟨_, h.mem, _, h.mem', h.ne, isZDart_edge.mpr h.isZ, h.isZ', by rw [sign_edge, h.sign]; simp,
    h.only⟩

/-- The cell of a band step is the cell of the dart `y'`. -/
lemma BandStep.cell_eq {c c' : D.Cell} {y y' : D.Dart} (h : D.BandStep Z c y y')
    (hc : y' ∈ D.cellDarts c') : c = c' :=
  D.cell_eq_of_mem c c' y' h.mem' hc

/-- A band continues in at most one way. -/
lemma BandStep.unique_right {c c' : D.Cell} {y y₁ y₂ : D.Dart} (h₁ : D.BandStep Z c y y₁)
    (h₂ : D.BandStep Z c' y y₂) : y₁ = y₂ := by
  have hc : c' = c := D.cell_eq_of_mem c' c _ h₂.mem h₁.mem
  subst hc
  rcases h₁.only y₂ h₂.mem' h₂.isZ' with h | h
  · exact absurd h.symm h₂.ne
  · exact h.symm

/-- A band can be continued backwards in at most one way. -/
lemma BandStep.unique_left {c c' : D.Cell} {y₁ y₂ y : D.Dart} (h₁ : D.BandStep Z c y₁ y)
    (h₂ : D.BandStep Z c' y₂ y) : y₁ = y₂ := by
  have hc : c' = c := D.cell_eq_of_mem c' c _ h₂.mem' h₁.mem'
  subst hc
  rcases h₁.only _ h₂.mem (isZDart_edge.mpr h₂.isZ) with h | h
  · exact (D.pairing.edge.injective h).symm
  · exact absurd h h₂.ne

/-- A band cell with a `Z`-dart `u` continues every band entering through `u`. -/
lemma IsBandCell.exists_step {c : D.Cell} (hc : D.IsBandCell Z c) {y : D.Dart}
    (hy : D.pairing.edge y ∈ D.cellDarts c) (hZ : D.IsZDart Z y) : ∃ y', D.BandStep Z c y y' := by
  obtain ⟨u, hu, v, hv, huv, hZu, hZv, hs, honly⟩ := hc
  have hey := isZDart_edge.mpr hZ
  rcases honly _ hy hey with he | he
  · refine ⟨v, hZ, hZv, hy, hv, he ▸ huv, fun z hz hZz => he ▸ honly z hz hZz, ?_⟩
    have h1 := sign_edge (D := D) y
    rw [he] at h1
    revert hs h1
    cases (D.label u).2 <;> cases (D.label v).2 <;> cases (D.label y).2 <;> simp
  · refine ⟨u, hZ, hZu, hy, hu, he ▸ huv.symm, fun z hz hZz => ?_, ?_⟩
    · rcases honly z hz hZz with h | h
      · exact Or.inr h
      · exact Or.inl (h.trans he.symm)
    · have h1 := sign_edge (D := D) y
      rw [he] at h1
      revert hs h1
      cases (D.label u).2 <;> cases (D.label v).2 <;> cases (D.label y).2 <;> simp

/-- A band cell with a `Z`-dart `u` continues every band backwards through `u`. -/
lemma IsBandCell.exists_step_left {c : D.Cell} (hc : D.IsBandCell Z c) {y : D.Dart}
    (hy : y ∈ D.cellDarts c) (hZ : D.IsZDart Z y) : ∃ y', D.BandStep Z c y' y := by
  obtain ⟨u, hu, v, hv, huv, hZu, hZv, hs, honly⟩ := hc
  rcases honly _ hy hZ with he | he
  · subst he
    refine ⟨D.pairing.edge v, isZDart_edge.mpr hZv, hZu, by rw [D.pairing.edge_edge]; exact hv,
      hu, by rw [D.pairing.edge_edge]; exact huv.symm, fun z hz hZz => ?_, ?_⟩
    · rw [D.pairing.edge_edge]
      rcases honly z hz hZz with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [sign_edge]
      revert hs
      cases (D.label y).2 <;> cases (D.label v).2 <;> simp
  · subst he
    refine ⟨D.pairing.edge u, isZDart_edge.mpr hZu, hZv, by rw [D.pairing.edge_edge]; exact hu,
      hy, by rw [D.pairing.edge_edge]; exact huv, fun z hz hZz => ?_, ?_⟩
    · rw [D.pairing.edge_edge]
      exact honly z hz hZz
    · rw [sign_edge]
      revert hs
      cases (D.label u).2 <;> cases (D.label y).2 <;> simp

/-- Along a band all the darts `y i` carry letters of the same sign. -/
lemma IsBand.sign_eq {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) (i : Fin (m + 1)) : (D.label (y i)).2 = (D.label (y 0)).2 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [(hB.step i).sign, ih]

/-- No edge of a band is crossed twice in opposite directions. -/
lemma IsBand.edge_ne {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) (i j : Fin (m + 1)) : D.pairing.edge (y i) ≠ y j := by
  intro h
  have h1 := congrArg (fun x => (D.label x).2) h
  simp only [sign_edge, hB.sign_eq i, hB.sign_eq j] at h1
  cases hb : (D.label (y 0)).2 <;> simp [hb] at h1

/-- A maximal band ends on the contour or on a cell that is not a band cell. -/
theorem IsMaximal.end_cases {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsMaximal Z m cell y) :
    D.pairing.edge (y (Fin.last m)) ∈ D.outside ∨
      ∃ c, D.pairing.edge (y (Fin.last m)) ∈ D.cellDarts c ∧ ¬ D.IsBandCell Z c := by
  by_cases ho : D.pairing.edge (y (Fin.last m)) ∈ D.outside
  · exact Or.inl ho
  · obtain ⟨c, hc⟩ := D.exists_cell _ ho
    refine Or.inr ⟨c, hc, fun hbc => hB.2.1 ?_⟩
    obtain ⟨y', hy'⟩ := hbc.exists_step hc (hB.1.isZ _)
    exact ⟨c, y', hy'⟩

/-- A maximal band starts on the contour or on a cell that is not a band cell. -/
theorem IsMaximal.start_cases {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsMaximal Z m cell y) :
    y 0 ∈ D.outside ∨ ∃ c, y 0 ∈ D.cellDarts c ∧ ¬ D.IsBandCell Z c := by
  by_cases ho : y 0 ∈ D.outside
  · exact Or.inl ho
  · obtain ⟨c, hc⟩ := D.exists_cell _ ho
    refine Or.inr ⟨c, hc, fun hbc => hB.2.2 ?_⟩
    obtain ⟨y', hy'⟩ := hbc.exists_step_left hc (hB.1.isZ _)
    exact ⟨c, y', hy'⟩

/-- If every cell with a `Z`-edge is a band cell (as for the θ-letters of W20 §6.1, which occur
exactly twice, with opposite signs, in every relator containing them), then every maximal `Z`-band
starts and ends on the contour of the diagram. -/
theorem IsMaximal.ends_on_contour {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsMaximal Z m cell y)
    (hZ : ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart Z x → D.IsBandCell Z c) :
    y 0 ∈ D.outside ∧ D.pairing.edge (y (Fin.last m)) ∈ D.outside := by
  refine ⟨?_, ?_⟩
  · rcases hB.start_cases with h | ⟨c, hc, hnc⟩
    · exact h
    · exact absurd (hZ c _ hc (hB.1.isZ 0)) hnc
  · rcases hB.end_cases with h | ⟨c, hc, hnc⟩
    · exact h
    · exact absurd (hZ c _ hc (isZDart_edge.mpr (hB.1.isZ _))) hnc

section Sides

/-- The darts strictly between `u` and `v` on the boundary list `xs` of a face, in face order. -/
def arc (xs : List D.Dart) (u v : D.Dart) : List D.Dart :=
  ((xs.rotate (xs.idxOf u)).drop 1).takeWhile (fun x => decide (x ≠ v))

lemma mem_arc {xs : List D.Dart} {u v x : D.Dart} (hu : u ∈ xs) (hn : xs.Nodup)
    (hx : x ∈ arc xs u v) : x ∈ xs ∧ x ≠ u ∧ x ≠ v := by
  have h1 := List.mem_takeWhile_imp hx
  simp only [decide_eq_true_eq] at h1
  have h2 : x ∈ (xs.rotate (xs.idxOf u)).drop 1 := (List.takeWhile_sublist _).subset hx
  have hrot : (xs.rotate (xs.idxOf u)).Nodup := (List.nodup_rotate).mpr hn
  have hhead : (xs.rotate (xs.idxOf u)).head? = some u := by
    rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hu), List.getElem?_idxOf hu]
  refine ⟨List.mem_rotate.mp (List.mem_of_mem_drop h2), ?_, h1⟩
  rintro rfl
  obtain ⟨t, ht⟩ : ∃ t, xs.rotate (xs.idxOf x) = x :: t := by
    cases hr : xs.rotate (xs.idxOf x) with
    | nil => rw [hr] at hhead; simp at hhead
    | cons a t =>
      rw [hr] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨t, by rw [hhead]⟩
  rw [ht] at h2 hrot
  simp only [List.drop_one, List.tail_cons] at h2
  exact (List.nodup_cons.mp hrot).1 h2

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- The bottom of a band: the darts of each cell strictly between the incoming and the outgoing
`Z`-dart, in face order. -/
def IsBand.bot (_hB : D.IsBand Z m cell y) : List D.Dart :=
  (List.ofFn fun i : Fin m =>
    arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ)).flatten

/-- The top of a band: the darts of each cell strictly between the outgoing and the incoming
`Z`-dart, in face order. -/
def IsBand.top (_hB : D.IsBand Z m cell y) : List D.Dart :=
  (List.ofFn fun i : Fin m =>
    arc (D.cellDarts (cell i)) (y i.succ) (D.pairing.edge (y i.castSucc))).flatten

/-- The sides of a band carry no letters of `Z^{±1}`. -/
theorem IsBand.side_not_isZDart (hB : D.IsBand Z m cell y) {x : D.Dart}
    (hx : x ∈ hB.bot ∨ x ∈ hB.top) : (∃ i, x ∈ D.cellDarts (cell i)) ∧ ¬ D.IsZDart Z x := by
  have key : ∀ (i : Fin m) (u v : D.Dart), u ∈ D.cellDarts (cell i) →
      ((u = D.pairing.edge (y i.castSucc) ∧ v = y i.succ) ∨
        (u = y i.succ ∧ v = D.pairing.edge (y i.castSucc))) →
      x ∈ arc (D.cellDarts (cell i)) u v → (∃ i, x ∈ D.cellDarts (cell i)) ∧ ¬ D.IsZDart Z x := by
    intro i u v hu huv hxa
    obtain ⟨hxm, hxu, hxv⟩ := mem_arc hu (D.cellDarts_isBoundary (cell i)).nodup hxa
    refine ⟨⟨i, hxm⟩, fun hZ => ?_⟩
    rcases (hB.step i).only x hxm hZ with h | h <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      contradiction
  rcases hx with hx | hx
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact key i _ _ (hB.step i).mem (Or.inl ⟨rfl, rfl⟩) hxl
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact key i _ _ (hB.step i).mem' (Or.inr ⟨rfl, rfl⟩) hxl

end Sides

section Crossing

/-- The segment of a band between the cells `a` and `a + n`. -/
lemma IsBand.segment {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) (a n : ℕ) (h : a + n < m) :
    D.IsBand Z (n + 1) (fun i => cell ⟨a + i, by omega⟩) (fun i => y ⟨a + i, by omega⟩) := by
  refine ⟨fun i => hB.isZ _, fun i => ?_, fun i j hij => ?_⟩
  · have := hB.step ⟨a + i, by omega⟩
    simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
      using this
  · have := hB.injective hij
    simp only [Fin.mk.injEq, Nat.add_left_cancel_iff] at this
    exact Fin.ext this

variable (D)

/-- A `(Z₁, Z₂)`-annulus in the combinatorial sense: a `Z₁`-band and a `Z₂`-band, each with at
least two cells, whose first cells coincide, whose last cells coincide (possibly after reversing
the second band), and which have no other common cell. W20 §6.2 additionally requires the two
corner cells to have edges on the outer contour of the annulus; that condition is not imposed
here. -/
def IsCrossAnnulus (Z₁ Z₂ : Set X) (m₁ : ℕ) (cell₁ : Fin (m₁ + 2) → D.Cell)
    (y₁ : Fin (m₁ + 3) → D.Dart) (m₂ : ℕ) (cell₂ : Fin (m₂ + 2) → D.Cell)
    (y₂ : Fin (m₂ + 3) → D.Dart) : Prop :=
  D.IsBand Z₁ (m₁ + 2) cell₁ y₁ ∧ D.IsBand Z₂ (m₂ + 2) cell₂ y₂ ∧
    ((cell₁ 0 = cell₂ 0 ∧ cell₁ (Fin.last _) = cell₂ (Fin.last _)) ∨
      (cell₁ 0 = cell₂ (Fin.last _) ∧ cell₁ (Fin.last _) = cell₂ 0)) ∧
    ∀ i j, cell₁ i = cell₂ j → i = 0 ∨ i = Fin.last _

variable {D}

/-- **Bands cross at most once.** If the diagram has no `(Z₁, Z₂)`-annuli, a `Z₁`-band and a
`Z₂`-band have at most one common cell. (W20 Lemma 6.1 and its consequence; the paper's
annuli also satisfy a condition on the corner cells, see `IsCrossAnnulus`.) -/
theorem cross_at_most_once {Z₁ Z₂ : Set X}
    (hno : ∀ m₁ cell₁ y₁ m₂ cell₂ y₂, ¬ D.IsCrossAnnulus Z₁ Z₂ m₁ cell₁ y₁ m₂ cell₂ y₂)
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : D.IsBand Z₁ m₁ cell₁ y₁) (hB₂ : D.IsBand Z₂ m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' := by
  classical
  by_contra hne
  -- choose two common cells at minimal distance along the first band
  let S : Set (ℕ × ℕ) := {p | ∃ (ha : p.1 < m₁) (hb : p.1 + p.2 + 1 < m₁),
    (∃ j, cell₁ ⟨p.1, ha⟩ = cell₂ j) ∧ (∃ j, cell₁ ⟨p.1 + p.2 + 1, hb⟩ = cell₂ j)}
  have hS : ∃ n, ∃ a, (a, n) ∈ S := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i' - i - 1, i, i.isLt, by omega, ⟨j, h⟩,
        ⟨j', by convert h' using 2; ext; simp only; omega⟩⟩
    · exact ⟨i - i' - 1, i', i'.isLt, by omega, ⟨j', h'⟩,
        ⟨j, by convert h using 2; ext; simp only; omega⟩⟩
  let n := Nat.find hS
  obtain ⟨a, ha, hb, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩ := Nat.find_spec hS
  have hmin : ∀ k, 0 < k → k ≤ n → ∀ hk : a + k < m₁, ∀ j, cell₁ ⟨a + k, hk⟩ ≠ cell₂ j := by
    intro k hk0 hkn hk j hj
    have : (a, k - 1) ∈ S := ⟨ha, by omega, ⟨ja, hja⟩, ⟨j, by convert hj using 3; omega⟩⟩
    have := Nat.find_min' hS ⟨a, this⟩
    omega
  have hjne : ja ≠ jb := by
    intro hj
    rw [hj, ← hjb] at hja
    have := congrArg Fin.val (hB₁.injective hja)
    simp only at this
    omega
  -- the segment of the first band
  have hseg₁ := hB₁.segment a (n + 1) (by omega)
  -- the segment of the second band, between `ja` and `jb`
  have hends : ∀ k : Fin (n + 2), ∀ l, cell₁ ⟨a + k, by omega⟩ = cell₂ l →
      k = 0 ∨ k = Fin.last _ := by
    intro k l hkl
    by_cases hk0 : (k : ℕ) = 0
    · exact Or.inl (Fin.ext hk0)
    by_cases hkl' : (k : ℕ) = n + 1
    · exact Or.inr (Fin.ext (by simp [hkl']))
    exact absurd hkl (hmin k (by omega) (by have := k.isLt; omega) _ _)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
  · obtain ⟨d, hd⟩ : ∃ d, (jb : ℕ) - ja = d + 1 := ⟨jb - ja - 1, by omega⟩
    apply hno n _ _ d (fun i => cell₂ ⟨ja + i, by omega⟩) (fun i => y₂ ⟨ja + i, by omega⟩)
    refine ⟨hseg₁, hB₂.segment ja (d + 1) (by omega), Or.inl ⟨?_, ?_⟩,
      fun k l hkl => hends k _ hkl⟩
    · convert hja using 2 <;> (try simp [Fin.ext_iff]) <;> omega
    · convert hjb using 2 <;> (try simp [Fin.ext_iff]) <;> omega
  · obtain ⟨d, hd⟩ : ∃ d, (ja : ℕ) - jb = d + 1 := ⟨ja - jb - 1, by omega⟩
    apply hno n _ _ d (fun i => cell₂ ⟨jb + i, by omega⟩) (fun i => y₂ ⟨jb + i, by omega⟩)
    refine ⟨hseg₁, hB₂.segment jb (d + 1) (by omega), Or.inr ⟨?_, ?_⟩,
      fun k l hkl => hends k _ hkl⟩
    · convert hja using 2 <;> (try simp [Fin.ext_iff]) <;> omega
    · convert hjb using 2 <;> (try simp [Fin.ext_iff]) <;> omega

end Crossing

end Diagram

end

end BurnsideDehn
