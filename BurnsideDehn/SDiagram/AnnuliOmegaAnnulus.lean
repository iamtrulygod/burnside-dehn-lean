/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliOmegaCrossT

/-!
# θ-bands that do not run from the contour to the contour

W25 (Wagner, arXiv:2509.17841) Lemma 8.3(a,b) and W20 (Wagner, arXiv:2010.05381) Lemma 8.1(1,2):
a θ-band crosses a q-band, and an a-band, at most once. The earlier files prove this for θ-bands
running from the contour to the contour (`IsSPres.tBand_qBand_cross_at_most_once'`,
`IsSPres.tBand_aBand_cross_at_most_once`). Every band is a segment of a maximal band or of an
annulus (`IsBand.exists_maximal_or_annulus`), and over a presentation with `IsSPres S P` every
cell with a θ-edge is a θ-band cell, so a maximal θ-band runs from the contour to the contour.
This file treats θ-annuli, crossed by any q-band (which may end on a hub or a disk) or any a-band,
and combines the two cases.

## The argument for an annulus

Rotate the annulus `T` (`IsAnnulus.rotate`) so that the first of two crossings consecutive along
the other band `Q` is its cell `0`, and let the second be its cell `n + 1`. The segment of `Q`
between them and the cells `0, …, n + 1` of `T` form a cycle of cells (`pathBigon_isCellCycle`).

* If the segment of `Q` has inner cells, θ-bands starting on their inner sides (chords) can only
  end on inner sides of other cells of the segment: the inner sides of the cells of `T` carry no
  θ-edges, and a θ-band ending on a θ-edge of `T` at a corner would be a segment of `T` itself
  (`IsBand.agree_back`), which does not pass through the inner cells of the segment
  (`IsAnnulus.walk_ne`). A chord of least length then joins two neighbouring cells of `Q`, which is
  impossible in a dipole-free diagram.
* If `Q` passes from `T 0` directly to `T (n + 1)`, the θ-edges of `T` on these two cells lie on the
  same side of `Q`, which again gives a dipole. At each corner either the inner side of the cycle is
  part of the side of `Q` through the θ-edge of `T` on the cycle, or the incoming θ-edge of `T`
  lies inside the cycle; walking along the annulus shows that the second case happens at both
  corners or at neither.

## Main results

* `BurnsideDehn.Diagram.IsBand.exists_maximal_or_annulus`: every band is a segment of a maximal
  band or of an annulus.
* `BurnsideDehn.SDiagram.IsSPres.tAnnulus_qBand_cross_at_most_once`,
  `BurnsideDehn.SDiagram.IsSPres.tAnnulus_aBand_cross_at_most_once`: a θ-annulus crosses a q-band,
  and an a-band, at most once.
* `BurnsideDehn.SDiagram.IsSPres.anyTBand_qBand_cross_at_most_once`,
  `BurnsideDehn.SDiagram.IsSPres.anyTBand_aBand_cross_at_most_once`: the same for any θ-band, with
  versions over `M_Ω(S)` and the disk presentations of `G_Ω(S)` and `G(S)`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-- **Rotating an annulus**: the cells `r, r + 1, …` of an annulus, read cyclically, form an
annulus. -/
theorem IsAnnulus.rotate {Z : Set X} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hA : D.IsAnnulus Z m cell y) (r : ℕ) :
    D.IsAnnulus Z m (fun i => cell ⟨(i.val + r) % m, Nat.mod_lt _ hA.2.1⟩)
      (fun i => y ⟨(i.val + r) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hA.2.1)⟩) := by
  have hm := hA.2.1
  refine ⟨⟨fun i => hA.1.isZ _, fun i => ?_, fun i j h => ?_⟩, hm, ?_⟩
  · have hst := hA.1.step ⟨(i.val + r) % m, Nat.mod_lt _ hm⟩
    have e1 : (Fin.castSucc (⟨(i.val + r) % m, Nat.mod_lt _ hm⟩ : Fin m)) =
        ⟨((Fin.castSucc i).val + r) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩ := Fin.ext rfl
    have e2 : y (Fin.succ (⟨(i.val + r) % m, Nat.mod_lt _ hm⟩ : Fin m)) =
        y ⟨((Fin.succ i).val + r) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩ := by
      have hlt := Nat.mod_lt (i.val + r) hm
      have hmod : (i.val + 1 + r) % m = ((i.val + r) % m + 1 % m) % m := by
        rw [show i.val + 1 + r = (i.val + r) + 1 by omega, Nat.add_mod]
      by_cases h : (i.val + r) % m + 1 < m
      · congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        rw [hmod, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt h]
      · have h1 : (i.val + r) % m + 1 = m := by omega
        rw [show Fin.succ (⟨(i.val + r) % m, Nat.mod_lt _ hm⟩ : Fin m) = Fin.last m from
          Fin.ext (by simp [h1]), ← hA.2.2]
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_zero]
        rw [hmod]
        rcases Nat.lt_or_ge 1 m with h2 | h2
        · rw [Nat.mod_eq_of_lt h2, h1, Nat.mod_self]
        · have : m = 1 := by omega
          subst this
          omega
    rw [e1, e2] at hst
    exact hst
  · have h' := congrArg Fin.val (hA.1.injective h)
    simp only at h'
    have h'' : i.val % m = j.val % m := Nat.ModEq.add_right_cancel' r h'
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, ← Fin.ext_iff] at h''
  · show y ⟨((0 : Fin (m + 1)).val + r) % m, _⟩ = y ⟨((Fin.last m).val + r) % m, _⟩
    congr 1
    apply Fin.ext
    simp

section Walk

variable {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}

/-- **Walking along a band inside a cycle of cells.** If a dart of a band lies on a side of the
cycle and off it, and the next cells of the band are not cells of the cycle, then the darts of
the band up to there lie on that side and off the cycle. -/
theorem IsCellCycle.walk_side (hC : D.IsCellCycle K cell g) {s : Bool} {Z : Set X} {M : ℕ}
    {cM : Fin M → D.Cell} {yM : Fin (M + 1) → D.Dart} (hB : D.IsBand Z M cM yM) {p : ℕ}
    (hp : p ≤ M) (hside : Side hC.dualPath s (Sum.inl (yM ⟨p, by omega⟩)))
    (hg : ∀ j, g j ≠ yM ⟨p, by omega⟩) (he : ∀ j, D.pairing.edge (g j) ≠ yM ⟨p, by omega⟩) :
    ∀ r, p ≤ r → ∀ hr : r ≤ M,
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

/-- Crossing an edge off the cycle keeps the side. -/
theorem IsCellCycle.side_edge (hC : D.IsCellCycle K cell g) {s : Bool} {x : D.Dart}
    (h1 : Side hC.dualPath s (Sum.inl x)) (h2 : ∀ j, g j ≠ x)
    (h3 : ∀ j, D.pairing.edge (g j) ≠ x) :
    Side hC.dualPath s (Sum.inl (D.pairing.edge x)) ∧ (∀ j, g j ≠ D.pairing.edge x) ∧
      ∀ j, D.pairing.edge (g j) ≠ D.pairing.edge x :=
  ⟨(side_iff_of_components _ (hC.components_edge h2 h3)).mp h1,
    fun j hj' => h3 j (by rw [hj', D.pairing.edge_edge]),
    fun j hj' => h2 j (D.pairing.edge.injective hj')⟩

end Walk

/-- **A corner at the start**, with the side of `u` in the second case. -/
lemma corner_start' {xs : List D.Dart} (hn : xs.Nodup) {a b u : D.Dart} (ha : a ∈ xs)
    (hb : b ∈ xs) (hu : u ∈ xs) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (s : Bool) :
    (u ∈ (bif s then arc xs b a else arc xs a b) ∧
      (bif s then arc xs b u else arc xs u b) ⊆ (bif s then arc xs b a else arc xs a b)) ∨
      (u ∈ (bif !s then arc xs b a else arc xs a b) ∧
        a ∈ (bif s then arc xs b u else arc xs u b)) := by
  rcases mem_arc_or hn ha hb hab hu hua hub with h | h
  · cases s
    · exact Or.inl ⟨h, (arc_sub hn ha hb hab h).1⟩
    · exact Or.inr ⟨h, (arc_cyclic hn ha hb hab h).2⟩
  · cases s
    · exact Or.inr ⟨h, (arc_cyclic hn hb ha hab.symm h).1⟩
    · exact Or.inl ⟨h, (arc_sub hn hb ha hab.symm h).2⟩

/-- **A corner at the end**, with the side of `u` in the second case. -/
lemma corner_end' {xs : List D.Dart} (hn : xs.Nodup) {a b u : D.Dart} (ha : a ∈ xs)
    (hb : b ∈ xs) (hu : u ∈ xs) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (s : Bool) :
    (u ∈ (bif s then arc xs b a else arc xs a b) ∧
      (bif s then arc xs u a else arc xs a u) ⊆ (bif s then arc xs b a else arc xs a b)) ∨
      (u ∈ (bif !s then arc xs b a else arc xs a b) ∧
        b ∈ (bif s then arc xs u a else arc xs a u)) := by
  rcases mem_arc_or hn ha hb hab hu hua hub with h | h
  · cases s
    · exact Or.inl ⟨h, (arc_sub hn ha hb hab h).2⟩
    · exact Or.inr ⟨h, (arc_cyclic hn ha hb hab h).1⟩
  · cases s
    · exact Or.inr ⟨h, (arc_cyclic hn hb ha hab.symm h).2⟩
    · exact Or.inl ⟨h, (arc_sub hn hb ha hab.symm h).1⟩

/-- **Two bands through the same dart agree backwards.** -/
lemma IsBand.agree_back {Z : Set X} {N L : ℕ} {c₁ : Fin N → D.Cell} {y₁ : Fin (N + 1) → D.Dart}
    {c₂ : Fin L → D.Cell} {y₂ : Fin (L + 1) → D.Dart} (h₁ : D.IsBand Z N c₁ y₁)
    (h₂ : D.IsBand Z L c₂ y₂) {p : ℕ} (hp : p ≤ L) (he : y₁ (Fin.last N) = y₂ ⟨p, by omega⟩) :
    ∀ i (_ : i ≤ N) (_ : i ≤ p), y₁ ⟨N - i, by omega⟩ = y₂ ⟨p - i, by omega⟩ := by
  intro i
  induction i with
  | zero =>
    intro _ _
    exact (congrArg y₁ (Fin.ext (by simp))).trans he
  | succ i ih =>
    intro hiN hip
    have h := ih (by omega) (by omega)
    have s₁ := h₁.step ⟨N - i - 1, by omega⟩
    have s₂ := h₂.step ⟨p - i - 1, by omega⟩
    have e₁ : (Fin.succ (⟨N - i - 1, by omega⟩ : Fin N)) = ⟨N - i, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    have e₂ : (Fin.succ (⟨p - i - 1, by omega⟩ : Fin L)) = ⟨p - i, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [e₁, h] at s₁
    rw [e₂] at s₂
    have hu := s₁.unique_left s₂
    have e₃ : (Fin.castSucc (⟨N - i - 1, by omega⟩ : Fin N)) = ⟨N - (i + 1), by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    have e₄ : (Fin.castSucc (⟨p - i - 1, by omega⟩ : Fin L)) = ⟨p - (i + 1), by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rwa [e₃, e₄] at hu

/-- **A band entering an annulus at a corner is part of the annulus.** Let `T` be an annulus and
`W` a band starting in a cell `c₀` that is not a cell of `T`, whose cells all satisfy `Pin`, and
`Pin` holds for no cell `T q` with `q ≤ n + 1`. Then `W` does not end by crossing the edge `e₀` of
`T` (entering `T 0`) or the edge `e_{n+2}` (leaving `T (n + 1)`). -/
theorem IsAnnulus.walk_ne {Z : Set X} {M n : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus Z M cT yT) (hnM : n + 1 < M) {Pin : D.Cell → Prop}
    (hPin : ∀ q : Fin M, Pin (cT q) → n + 1 < q.val) {c₀ : D.Cell} (hc₀ : ∀ q, c₀ ≠ cT q)
    {N : ℕ} {cI : Fin N → D.Cell} {yI : Fin (N + 1) → D.Dart} (hW : D.IsBand Z N cI yI)
    (h0 : yI 0 ∈ D.cellDarts c₀) (hin : ∀ i, Pin (cI i)) :
    D.pairing.edge (yI (Fin.last N)) ≠ D.pairing.edge (yT 0) ∧
      D.pairing.edge (yI (Fin.last N)) ≠ yT ⟨n + 2, by omega⟩ := by
  have hT := hTA.1
  have h0' : ∀ (j : ℕ) (hj : j < N + 1), j = 0 → yI ⟨j, hj⟩ ∈ D.cellDarts c₀ := by
    rintro j hj rfl
    exact h0
  constructor
  · intro e
    have e' : yI (Fin.last N) = yT ⟨M, by omega⟩ := by
      rw [D.pairing.edge.injective e, hTA.2.2]
      rfl
    have hag := IsBand.agree_back hW hT (p := M) le_rfl e'
    rcases Nat.lt_or_ge (M - n - 2) N with hN | hN
    · have h1 := hag (M - n - 2) hN.le (by omega)
      have hm1 : yI ⟨N - (M - n - 2), by omega⟩ ∈ D.cellDarts (cI ⟨N - (M - n - 2) - 1, by omega⟩) := by
        have := (hW.step ⟨N - (M - n - 2) - 1, by omega⟩).mem'
        rwa [show (Fin.succ (⟨N - (M - n - 2) - 1, by omega⟩ : Fin N)) =
          ⟨N - (M - n - 2), by omega⟩ from Fin.ext (by simp only [Fin.val_succ]; omega)] at this
      have hm2 : yT ⟨M - (M - n - 2), by omega⟩ ∈ D.cellDarts (cT ⟨n + 1, hnM⟩) := by
        have := (hT.step ⟨n + 1, hnM⟩).mem'
        rwa [show (Fin.succ (⟨n + 1, hnM⟩ : Fin M)) = ⟨M - (M - n - 2), by omega⟩ from
          Fin.ext (by simp only [Fin.val_succ]; omega)] at this
      rw [h1] at hm1
      have hc := D.cell_eq_of_mem _ _ _ hm1 hm2
      have := hPin _ (hc ▸ hin _)
      simp only at this
      omega
    · have h1 := hag N le_rfl (by omega)
      have hm2 : yT ⟨M - N, by omega⟩ ∈ D.cellDarts (cT ⟨M - N - 1, by omega⟩) := by
        have := (hT.step ⟨M - N - 1, by omega⟩).mem'
        rwa [show (Fin.succ (⟨M - N - 1, by omega⟩ : Fin M)) = ⟨M - N, by omega⟩ from
          Fin.ext (by simp only [Fin.val_succ]; omega)] at this
      have hm1 := h0' (N - N) (by omega) (by omega)
      rw [h1] at hm1
      exact hc₀ _ (D.cell_eq_of_mem _ _ _ hm1 hm2)
  · intro e
    have hR := hT.reverse
    have e' : yI (Fin.last N) = (fun i : Fin (M + 1) => D.pairing.edge (yT i.rev))
        ⟨M - n - 2, by omega⟩ := by
      show yI (Fin.last N) = D.pairing.edge (yT (Fin.rev ⟨M - n - 2, by omega⟩))
      have hr : (Fin.rev (⟨M - n - 2, by omega⟩ : Fin (M + 1))) = ⟨n + 2, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [hr, ← e, D.pairing.edge_edge]
    have hag := IsBand.agree_back hW hR (p := M - n - 2) (by omega) e'
    rcases Nat.lt_or_ge N (M - n - 2) with hN | hN
    · have h1 : yI ⟨N - N, by omega⟩ = D.pairing.edge (yT (Fin.rev ⟨M - n - 2 - N, by omega⟩)) :=
        hag N le_rfl hN.le
      have hm2 : D.pairing.edge (yT (Fin.rev ⟨M - n - 2 - N, by omega⟩)) ∈
          D.cellDarts (cT ⟨n + 2 + N, by omega⟩) := by
        have := (hT.step ⟨n + 2 + N, by omega⟩).mem
        rwa [show (Fin.castSucc (⟨n + 2 + N, by omega⟩ : Fin M)) =
          Fin.rev ⟨M - n - 2 - N, by omega⟩ from
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_rev]; omega)] at this
      have hm1 := h0' (N - N) (by omega) (by omega)
      rw [h1] at hm1
      exact hc₀ _ (D.cell_eq_of_mem _ _ _ hm1 hm2)
    · have h1 : yI ⟨N - (M - n - 2), by omega⟩ =
          D.pairing.edge (yT (Fin.rev ⟨M - n - 2 - (M - n - 2), by omega⟩)) :=
        hag (M - n - 2) hN le_rfl
      have hr0 : D.pairing.edge (yT (Fin.rev ⟨M - n - 2 - (M - n - 2), by omega⟩)) =
          D.pairing.edge (yT 0) := by
        rw [show (Fin.rev (⟨M - n - 2 - (M - n - 2), by omega⟩ : Fin (M + 1))) = Fin.last M from
          Fin.ext (by simp only [Fin.val_rev, Fin.val_last]; omega), ← hTA.2.2]
      rw [hr0] at h1
      have hm2 : D.pairing.edge (yT 0) ∈ D.cellDarts (cT ⟨0, by omega⟩) := (hT.step ⟨0, by omega⟩).mem
      rcases Nat.eq_or_lt_of_le hN with hNe | hNl
      · have hm1 := h0' (N - (M - n - 2)) (by omega) (by omega)
        rw [h1] at hm1
        exact hc₀ _ (D.cell_eq_of_mem _ _ _ hm1 hm2)
      · have hm1 : yI ⟨N - (M - n - 2), by omega⟩ ∈
            D.cellDarts (cI ⟨N - (M - n - 2) - 1, by omega⟩) := by
          have := (hW.step ⟨N - (M - n - 2) - 1, by omega⟩).mem'
          rwa [show (Fin.succ (⟨N - (M - n - 2) - 1, by omega⟩ : Fin N)) =
            ⟨N - (M - n - 2), by omega⟩ from Fin.ext (by simp only [Fin.val_succ]; omega)] at this
        rw [h1] at hm1
        have hc := D.cell_eq_of_mem _ _ _ hm1 hm2
        have := hPin _ (hc ▸ hin _)
        simp only at this
        omega

/-- **Every band is a segment of a maximal band or of an annulus.** A band of greatest length
containing the given band as a segment either can be continued at neither end, or continues into
one of its own cells; in the second case it closes up, since a band that re-enters its own cell
`j` through the cell's other `Z`-edge must have `j` at its far end. -/
theorem IsBand.exists_maximal_or_annulus {Z : Set X} {L : ℕ} {cT : Fin L → D.Cell}
    {yT : Fin (L + 1) → D.Dart} (hT : D.IsBand Z L cT yT) :
    ∃ (N : ℕ) (cell : Fin N → D.Cell) (y : Fin (N + 1) → D.Dart) (off : ℕ) (hoff : off + L ≤ N),
      (D.IsMaximal Z N cell y ∨ D.IsAnnulus Z N cell y) ∧
        ∀ i : Fin L, cT i = cell ⟨off + i.val, by omega⟩ := by
  classical
  let S : ℕ → Prop := fun n => ∃ (cell : Fin n → D.Cell) (y : Fin (n + 1) → D.Dart) (off : ℕ)
    (hoff : off + L ≤ n), D.IsBand Z n cell y ∧ ∀ i : Fin L, cT i = cell ⟨off + i.val, by omega⟩
  have hbound : ∀ n, S n → n ≤ Fintype.card D.Cell := by
    rintro n ⟨cell, y, -, -, hB, -⟩
    simpa using Fintype.card_le_of_injective cell hB.injective
  have hSL : S L := ⟨cT, yT, 0, by omega, hT, fun i => congrArg cT (Fin.ext (by simp))⟩
  have hN : S (Nat.findGreatest S (Fintype.card D.Cell)) :=
    Nat.findGreatest_spec (hbound L hSL) hSL
  have hmax : ¬ S (Nat.findGreatest S (Fintype.card D.Cell) + 1) := fun h =>
    (Nat.lt_irrefl _) (Nat.le_findGreatest (hbound _ h) h)
  generalize Nat.findGreatest S (Fintype.card D.Cell) = N at hN hmax
  obtain ⟨cell, y, off, hoff, hB, hc⟩ := hN
  refine ⟨N, cell, y, off, hoff, ?_, hc⟩
  by_cases hext : (∃ c y', D.BandStep Z c (y (Fin.last N)) y') ∨ ∃ c y', D.BandStep Z c y' (y 0)
  · right
    rcases hext with ⟨c, y', hs⟩ | ⟨c, y', hs⟩
    · by_cases hcc : ∃ j, cell j = c
      · obtain ⟨j, rfl⟩ := hcc
        have hjN := j.isLt
        rcases (hB.step j).only _ hs.mem (isZDart_edge.mpr hs.isZ) with h | h
        · have hy := D.pairing.edge.injective h
          have hj0 : j.val = 0 := by
            by_contra hj
            have h1 : y j.castSucc ∈ D.cellDarts (cell ⟨j.val - 1, by omega⟩) := by
              have := (hB.step ⟨j.val - 1, by omega⟩).mem'
              rwa [show (Fin.succ (⟨j.val - 1, by omega⟩ : Fin N)) = j.castSucc from
                Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at this
            have h2 : y (Fin.last N) ∈ D.cellDarts (cell ⟨N - 1, by omega⟩) := by
              have := (hB.step ⟨N - 1, by omega⟩).mem'
              rwa [show (Fin.succ (⟨N - 1, by omega⟩ : Fin N)) = Fin.last N from
                Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)] at this
            rw [hy] at h2
            have := congrArg Fin.val (hB.injective (D.cell_eq_of_mem _ _ _ h1 h2))
            simp only at this
            omega
          refine ⟨hB, by omega, ?_⟩
          rw [hy]
          exact congrArg y (Fin.ext (by simp [hj0]))
        · exact absurd h (hB.edge_ne _ _)
      · push Not at hcc
        refine absurd ⟨_, _, off, by omega, hB.snoc hs hcc, fun i => ?_⟩ hmax
        rw [hc i]
        have e : (⟨off + i.val, by omega⟩ : Fin (N + 1)) = Fin.castSucc ⟨off + i.val, by omega⟩ :=
          rfl
        rw [e, Fin.snoc_castSucc]
    · by_cases hcc : ∃ j, cell j = c
      · obtain ⟨j, rfl⟩ := hcc
        have hjN := j.isLt
        rcases (hB.step j).only _ hs.mem' hs.isZ' with h | h
        · exact absurd h.symm (hB.edge_ne _ _)
        · have hjl : j.val + 1 = N := by
            by_contra hj
            have h1 : D.pairing.edge (y j.succ) ∈ D.cellDarts (cell ⟨j.val + 1, by omega⟩) := by
              have := (hB.step ⟨j.val + 1, by omega⟩).mem
              rwa [show (Fin.castSucc (⟨j.val + 1, by omega⟩ : Fin N)) = j.succ from
                Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc])] at this
            have h2 : D.pairing.edge (y 0) ∈ D.cellDarts (cell ⟨0, by omega⟩) :=
              (hB.step ⟨0, by omega⟩).mem
            rw [h] at h2
            have := congrArg Fin.val (hB.injective (D.cell_eq_of_mem _ _ _ h1 h2))
            simp only at this
            omega
          refine ⟨hB, by omega, ?_⟩
          rw [h]
          exact congrArg y (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
      · push Not at hcc
        refine absurd ⟨_, _, off + 1, by omega, hB.cons hs hcc, fun i => ?_⟩ hmax
        rw [hc i]
        have e : (⟨off + 1 + i.val, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨off + i.val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [e, Fin.cons_succ]
  · push Not at hext
    exact Or.inl ⟨hB, fun ⟨c, y', hs⟩ => hext.1 c y' hs, fun ⟨c, y', hs⟩ => hext.2 c y' hs⟩

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w}

/-- **Chords with exceptional ends.** As `exists_chordS`, but a θ-edge on the inner side of the
cycle may also be exceptional, provided no θ-band starting at `d a` inside the cycle ends by
crossing an exceptional edge. -/
theorem exists_chordS' (hP : IsSPres S P) {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}
    (hC : D.IsCellCycle K cell g) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o)) {d : Fin K → D.Dart}
    {good : Fin K → Prop} {exc : D.Dart → Prop}
    (hbad : ∀ i, ∀ x ∈ cycleArc D cell g s i, isT S (D.label x).1 = true →
      (good i ∧ x = d i) ∨ exc x)
    {a : Fin K} (hda : d a ∈ cycleArc D cell g s a) (hta : isT S (D.label (d a)).1 = true)
    (hexc : ∀ (N : ℕ) (cI : Fin N → D.Cell) (yI : Fin (N + 1) → D.Dart), IsTBand D N cI yI →
      yI 0 = d a → (∀ i, CellInsideC hC s (cI i)) → exc (D.pairing.edge (yI (Fin.last N))) →
        False) :
    ∃ b, good b ∧ IsChordS hC s d a b := by
  have hZt := hP.forall_isBandCell_t (D := D)
  have hdt : D.IsZDart (tLetters S) (d a) := hta
  obtain ⟨hdm, hdu, hdv⟩ := hC.mem_cycleArc hda
  obtain ⟨hdg, hde⟩ := hC.not_path hdm hdu hdv
  obtain ⟨n, cI, yI, b, hB, hy0, hin, hb, hsb, hgb, heb⟩ :=
    hC.exists_walk hs hZt hdm hdt (hC.side_cycleArc s a hda) hdg hde
  have hzZ : D.IsZDart (tLetters S) (D.pairing.edge (yI (Fin.last n))) :=
    isZDart_edge.mpr (hB.isZ _)
  have hzu : D.pairing.edge (yI (Fin.last n)) ≠ inDart D g b := fun h => heb _ h.symm
  have hzv : D.pairing.edge (yI (Fin.last n)) ≠ g b := fun h => hgb _ h.symm
  rcases hbad b _ (hC.mem_cycleArc_of_side hb hzu hzv hsb) hzZ with ⟨hgood, hzd⟩ | hx
  swap
  · exact (hexc n cI yI hB hy0 hin hx).elim
  have hba : b ≠ a := by
    rintro rfl
    exact hB.edge_ne _ _ (hzd.trans hy0.symm)
  obtain ⟨y₀, hst₀⟩ := (hZt _ _ hdm hdt).exists_step_left hdm hdt
  have hcons : IsTBand D (n + 1) (Fin.cons (α := fun _ => D.Cell) (cell a) cI)
      (Fin.cons (α := fun _ => D.Dart) y₀ yI) :=
    hB.cons (by rw [hy0]; exact hst₀) (fun i h => hC.not_cellInside_cell s a (h ▸ hin i))
  obtain ⟨y', hst'⟩ := (hZt _ _ hb hzZ).exists_step hb (hB.isZ _)
  have hlast : (Fin.cons (α := fun _ => D.Dart) y₀ yI : Fin (n + 2) → D.Dart) (Fin.last (n + 1)) =
      yI (Fin.last n) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hc : ∀ i, (Fin.cons (α := fun _ => D.Cell) (cell a) cI : Fin (n + 1) → D.Cell) i ≠
      cell b := by
    intro i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact fun h => hba (hC.injective h).symm
    | succ i => rw [Fin.cons_succ]; exact fun h => hC.not_cellInside_cell s b (h ▸ hin i)
  have hsnoc := hcons.snoc (by rw [hlast]; exact hst') hc
  refine ⟨b, hgood, n, _, _, hsnoc, snoc_cons_zero _ _ _, snoc_cons_last _ _ _, ?_, ?_, ?_⟩
  · rw [snoc_cons_one]
    exact hy0
  · rw [snoc_cons_succ_last]
    exact hzd
  · intro p hp hp0 hp1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [snoc_cons_mid _ _ _ (by omega)]
    exact hin _

/-- **No bigon of a θ-annulus and a q-band.** In a dipole-free diagram over a presentation with
`IsSPres S P`, let `T` be a θ-annulus and `Q` a q-band whose cells `Q j₀` and `Q (j₀ + k)`
(`k ≥ 1`) are the cells `T 0` and `T (n + 1)` of `T`, and whose cells strictly between are not
cells of `T`. This is impossible. -/
theorem IsSPres.no_crossBigonQ_ann (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {n : ℕ} (hqM : 0 + n + 1 < M)
    {MQ : ℕ} {cQ : Fin MQ → D.Cell} {yQ : Fin (MQ + 1) → D.Dart}
    (hQ : IsQBand D MQ cQ yQ) {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < MQ)
    (hQ0 : cQ ⟨j₀, by omega⟩ = cT ⟨0, by omega⟩) (hQl : cQ ⟨j₀ + k, hjk⟩ = cT ⟨0 + n + 1, hqM⟩)
    (hmid : ∀ i (_ : 0 < i) (_ : i < k) q, cQ ⟨j₀ + i, by omega⟩ ≠ cT q) : False := by
  have hT : IsTBand D M cT yT := hTA.1
  have hMQ : 0 < MQ := by omega
  have hQT : ∀ (i : Fin (MQ + 1)) (x : D.Dart), D.IsZDart (tLetters S) x → x ≠ yQ i :=
    fun i x hx he => not_isZDart_q_t (hQ.isZ i) (he ▸ hx)
  have hQT' : ∀ (i : Fin (MQ + 1)) (x : D.Dart), D.IsZDart (tLetters S) x →
      x ≠ D.pairing.edge (yQ i) :=
    fun i x hx he => not_isZDart_q_t (isZDart_edge.mpr (hQ.isZ i)) (he ▸ hx)
  -- the segment of `T`
  obtain ⟨cS, yS, hS, hcS, hyS⟩ : ∃ (cS : Fin (n + 2) → D.Cell) (yS : Fin (n + 3) → D.Dart),
      IsTBand D (n + 2) cS yS ∧ (∀ p (hp : p < n + 2), cS ⟨p, hp⟩ = cT ⟨0 + p, by omega⟩) ∧
        ∀ p (hp : p < n + 3), yS ⟨p, hp⟩ = yT ⟨0 + p, by omega⟩ :=
    ⟨_, _, hT.segment 0 (n + 1) (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
  -- the path of cells `Q j₀, …, Q (j₀ + k)`
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom' cQ hMQ j₀ i = cQ ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom'_eq cQ hMQ (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom' yQ j₀ i = yQ ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom'_eq yQ (by omega)
  have hmem : ∀ i < k, bandDartFrom' yQ j₀ i ∈ D.cellDarts (bandCellFrom' cQ hMQ j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom' yQ j₀ i) ∈ D.cellDarts (bandCellFrom' cQ hMQ j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom' cQ hMQ j₀ i = bandCellFrom' cQ hMQ j₀ j →
      i = j := by
    intro i j hi hj h
    rw [hfv i hi, hfv j hj] at h
    have := congrArg Fin.val (hQ.injective h)
    simp only at this
    omega
  have hne : ∀ i j, i < k → j < k →
      D.pairing.edge (bandDartFrom' yQ j₀ i) ≠ bandDartFrom' yQ j₀ j := by
    intro i j hi hj
    rw [hgfv i hi.le, hgfv j hj.le]
    exact hQ.edge_ne _ _
  have hgZ : ∀ i < k, ¬ D.IsZDart (tLetters S) (bandDartFrom' yQ j₀ i) := by
    intro i hi
    rw [hgfv i hi.le]
    exact not_isZDart_q_t (hQ.isZ _)
  have hS0 : cS 0 = bandCellFrom' cQ hMQ j₀ 0 := by
    rw [hfv 0 (by omega), show (0 : Fin (n + 2)) = ⟨0, by omega⟩ from Fin.ext (by simp), hcS]
    exact hQ0.symm
  have hSl : cS (Fin.last _) = bandCellFrom' cQ hMQ j₀ k := by
    rw [hfv k le_rfl]
    have e : cT ⟨0 + (n + 1), by omega⟩ = cT ⟨0 + n + 1, hqM⟩ := rfl
    exact (hcS (n + 1) (by omega)).trans (e.trans hQl.symm)
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cS ⟨p, hp⟩ ≠ bandCellFrom' cQ hMQ j₀ j := by
    intro p hp h1 h2 j hj
    rw [hfv j hj, hcS]
    intro h
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have := congrArg Fin.val (hT.injective (h.trans hQ0))
      simp only at this
      omega
    · rcases Nat.lt_or_ge j k with hjk' | hjk'
      · exact hmid j hj0 hjk' _ h.symm
      · obtain rfl : j = k := by omega
        have := congrArg Fin.val (hT.injective (h.trans hQl))
        simp only at this
        omega
  have hC := pathBigon_isCellCycle (Z := tLetters S) hk hmem hmem' hinj hne hgZ hS hS0 hSl hmid'
  set cellC := pathBigonCell D (bandCellFrom' cQ hMQ j₀) k cS with hcellC
  set gC := pathBigonDart D (bandDartFrom' yQ j₀) k yS with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
  -- the cells of the cycle that are cells of `T`
  have hCT : ∀ t (q : Fin M), cellC t = cT q → q.val ≤ 0 + n + 1 := by
    intro t q h
    have ht' := t.isLt
    by_cases ht : t.val < k
    · rw [hcellC, pathBigonCell_of_lt t ht, hfv _ ht.le] at h
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · have h' : cQ ⟨j₀, by omega⟩ = cT q := (congrArg cQ (Fin.ext (by simp [ht0]))).trans h
        have := congrArg Fin.val (hT.injective (hQ0.symm.trans h'))
        simp only at this
        omega
      · exact absurd h (hmid t.val ht0 ht q)
    · rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega), hcS] at h
      have := congrArg Fin.val (hT.injective h)
      simp only at this
      omega
  have hK0 : 0 < k + n + 1 := by omega
  have hkK : k < k + n + 1 := by omega
  -- the cells `T q`, `q ≤ n + 1`, are cells of the cycle
  have hTC : ∀ q : Fin M, q.val ≤ 0 + n + 1 → ∃ t, cellC t = cT q := by
    intro q hq
    rcases Nat.eq_zero_or_pos q.val with hq0 | hq0
    · refine ⟨⟨0, hK0⟩, ?_⟩
      rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega), hfv 0 (by omega)]
      exact hQ0.trans (congrArg cT (Fin.ext (by simp [hq0])))
    · refine ⟨⟨k + n + 1 - q.val, by omega⟩, ?_⟩
      rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k + n + 1 - q.val by omega),
        bandCellN_eq _ (by simp only; omega), hcS]
      exact congrArg cT (Fin.ext (by
        show 0 + (k + n + 1 - (k + n + 1 - q.val)) = q.val
        omega))
  -- **the corner `Q j₀ = T 0`**
  have hcell0 : cellC ⟨0, hK0⟩ = cQ ⟨j₀, by omega⟩ := by
    rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega)]
    exact hfv 0 (by omega)
  have hg0 : gC ⟨0, hK0⟩ = yQ ⟨j₀ + 1, by omega⟩ := by
    rw [hgC, pathBigonDart_of_lt _ (show 0 < k by omega)]
    exact hgfv 0 (by omega)
  have hin0 : inDart D gC ⟨0, hK0⟩ = yT ⟨0 + 1, by omega⟩ :=
    (pathBigon_inDart_zero _ rfl).trans (hyS 1 (by omega))
  have hstQ0 := hQ.step ⟨j₀, by omega⟩
  have hstT0 := hT.step ⟨0, by omega⟩
  have haQ0 : D.pairing.edge (yQ ⟨j₀, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := hstQ0.mem
  have hbQ0 : yQ ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := hstQ0.mem'
  have haT0 : D.pairing.edge (yT ⟨0, by omega⟩) ∈ D.cellDarts (cT ⟨0, by omega⟩) := hstT0.mem
  have hbT0 : yT ⟨0 + 1, by omega⟩ ∈ D.cellDarts (cT ⟨0, by omega⟩) := hstT0.mem'
  have huQ0 : yT ⟨0 + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := by
    rw [hQ0]
    exact hbT0
  have huT0 : yQ ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cT ⟨0, by omega⟩) := by
    rw [← hQ0]
    exact hbQ0
  have hcycT0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨0, by omega⟩)) (yT ⟨0 + 1, by omega⟩)
        (yQ ⟨j₀ + 1, by omega⟩)
      else arc (D.cellDarts (cT ⟨0, by omega⟩)) (yQ ⟨j₀ + 1, by omega⟩)
        (yT ⟨0 + 1, by omega⟩)) := by
    have hc : cellC ⟨0, hK0⟩ = cT ⟨0, by omega⟩ := hcell0.trans hQ0
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hg0, hin0, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycQ0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif s then arc (D.cellDarts (cQ ⟨j₀, by omega⟩)) (yQ ⟨j₀ + 1, by omega⟩)
        (yT ⟨0 + 1, by omega⟩)
      else arc (D.cellDarts (cQ ⟨j₀, by omega⟩)) (yT ⟨0 + 1, by omega⟩)
        (yQ ⟨j₀ + 1, by omega⟩)) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcell0, hg0, hin0, Bool.cond_false,
      Bool.cond_true]
  -- **the corner `Q (j₀ + k) = T (n + 1)`**
  have hcellk : cellC ⟨k, hkK⟩ = cQ ⟨j₀ + k, hjk⟩ := by
    rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandCellN_eq _ (by omega), hcS]
    exact hQl.symm
  have hgk : gC ⟨k, hkK⟩ = D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) := by
    rw [hgC, pathBigonDart_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandDartN_eq _ (by omega)]
    exact congrArg D.pairing.edge (hyS (n + 1) (by omega))
  have hink : inDart D gC ⟨k, hkK⟩ = D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) := by
    rw [hgC, pathBigon_inDart _ (show 0 < k by omega) (show k ≤ k from le_rfl),
      hgfv (k - 1) (by omega)]
    exact congrArg (fun z => D.pairing.edge (yQ z))
      (Fin.ext (by show j₀ + (k - 1) + 1 = j₀ + k; omega))
  have hstQk := hQ.step ⟨j₀ + k, hjk⟩
  have hstTk := hT.step ⟨0 + n + 1, hqM⟩
  have haQk : D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) :=
    hstQk.mem
  have hbQk : yQ ⟨j₀ + k + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := hstQk.mem'
  have haTk : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cT ⟨0 + n + 1, hqM⟩) := hstTk.mem
  have hbTk : yT ⟨0 + n + 2, by omega⟩ ∈ D.cellDarts (cT ⟨0 + n + 1, hqM⟩) := hstTk.mem'
  have huQk : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := by
    rw [hQl]
    exact haTk
  have huTk : D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cT ⟨0 + n + 1, hqM⟩) := by
    rw [← hQl]
    exact haQk
  have hcycTk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨0 + n + 1, hqM⟩)) (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))
      else arc (D.cellDarts (cT ⟨0 + n + 1, hqM⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))) := by
    have hc : cellC ⟨k, hkK⟩ = cT ⟨0 + n + 1, hqM⟩ := hcellk.trans hQl
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hgk, hink, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycQk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif s then arc (D.cellDarts (cQ ⟨j₀ + k, hjk⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
      else arc (D.cellDarts (cQ ⟨j₀ + k, hjk⟩)) (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcellk, hgk, hink, Bool.cond_false,
      Bool.cond_true]
  have hu0t : D.IsZDart (tLetters S) (yT ⟨0 + 1, by omega⟩) := hT.isZ _
  have hukt : D.IsZDart (tLetters S) (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩)) :=
    isZDart_edge.mpr (hT.isZ _)
  -- the rule and the signs of `T` at the two corners
  have hTrule : ruleOf S (D.label (yT ⟨0 + 1, by omega⟩)).1 =
      ruleOf S (D.label (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))).1 := by
    rw [D.paired]
    exact (hP.rule_eq hT _).trans (hP.rule_eq hT _).symm
  have hTsign : (D.label (yT ⟨0 + 1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨0 + 1, by omega⟩, hT.sign_eq ⟨0 + n + 1, _⟩]
    cases (D.label (yT 0)).2 <;> simp
  have hmem0 : D.pairing.edge (yT 0) ∈ D.cellDarts (cellC ⟨0, hK0⟩) := by
    rw [hcell0, hQ0]
    exact haT0
  have hmemk : yT ⟨0 + n + 2, by omega⟩ ∈ D.cellDarts (cellC ⟨k, hkK⟩) := by
    rw [hcellk, hQl]
    exact hbTk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `Q`
    obtain rfl : k = 1 := by omega
    -- walking `T` backwards from `T 0` and forwards from `T (n + 1)`
    have walk1 : D.pairing.edge (yT 0) ∈ cycleArc D cellC gC s ⟨0, hK0⟩ →
        yT ⟨0 + n + 2, by omega⟩ ∈ cycleArc D cellC gC s ⟨1, hkK⟩ := by
      intro h
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      have hR := hT.reverse
      have hR0 : D.pairing.edge (yT (Fin.rev (⟨0, by omega⟩ : Fin (M + 1)))) =
          D.pairing.edge (yT 0) := by
        rw [show (Fin.rev (⟨0, by omega⟩ : Fin (M + 1))) = Fin.last M from
          Fin.ext (by simp), ← hTA.2.2]
      obtain ⟨w1, w2, w3⟩ := hC.walk_side (s := s) hR (p := 0) (by omega)
        (by rw [hR0]; exact hside)
        (by rw [hR0]; exact hg') (by rw [hR0]; exact he') (M - n - 2) (by omega) (by omega)
        (fun r' h' _ hr' j hj => by
          have h5 := hCT j _ hj
          simp only [Fin.val_rev] at h5
          omega)
      have hrv : (Fin.rev (⟨M - n - 2, by omega⟩ : Fin (M + 1))) = ⟨0 + n + 2, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      have w1' : Side hC.dualPath s (Sum.inl (D.pairing.edge (yT ⟨0 + n + 2, by omega⟩))) := by
        rw [← hrv]
        exact w1
      have w2' : ∀ j, gC j ≠ D.pairing.edge (yT ⟨0 + n + 2, by omega⟩) := by
        rw [← hrv]
        exact w2
      have w3' : ∀ j, D.pairing.edge (gC j) ≠ D.pairing.edge (yT ⟨0 + n + 2, by omega⟩) := by
        rw [← hrv]
        exact w3
      obtain ⟨v1, v2, v3⟩ := hC.side_edge w1' w2' w3'
      rw [D.pairing.edge_edge] at v1 v2 v3
      exact hC.mem_cycleArc_of_side hmemk (fun h => v3 _ h.symm) (fun h => v2 _ h.symm) v1
    have walk2 : yT ⟨0 + n + 2, by omega⟩ ∈ cycleArc D cellC gC s ⟨1, hkK⟩ →
        D.pairing.edge (yT 0) ∈ cycleArc D cellC gC s ⟨0, hK0⟩ := by
      intro h
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      obtain ⟨w1, w2, w3⟩ := hC.walk_side hT (p := 0 + n + 2) (by omega) hside hg' he' M
        (by omega) le_rfl (fun r' h' hr' _ j hj => by
          have h5 := hCT j _ hj
          simp only at h5
          omega)
      have hl : yT ⟨M, by omega⟩ = yT 0 := by
        rw [hTA.2.2]
        rfl
      rw [hl] at w1 w2 w3
      obtain ⟨v1, v2, v3⟩ := hC.side_edge w1 w2 w3
      exact hC.mem_cycleArc_of_side hmem0 (fun h => v3 _ h.symm) (fun h => v2 _ h.symm) v1
    have hstT0' : D.pairing.edge (yT 0) ≠ yT ⟨0 + 1, by omega⟩ := by
      have := hstT0.ne
      rwa [show (Fin.castSucc (⟨0, by omega⟩ : Fin M)) = 0 from Fin.ext rfl] at this
    by_cases hb0 : D.pairing.edge (yT 0) ∈ cycleArc D cellC gC s ⟨0, hK0⟩
    · -- both corners have the incoming θ-edge of `T` inside: the θ-edges of `T` on the two
      -- cells of `Q` lie on the side `!s`
      have hbk := walk1 hb0
      have hside0 : yT ⟨0 + 1, by omega⟩ ∈ sideArc D cQ yQ (!s) ⟨j₀, by omega⟩ := by
        rcases corner_start' (D.cellDarts_isBoundary _).nodup haQ0 hbQ0 huQ0 hstQ0.ne
            (hQT' ⟨j₀, by omega⟩ _ (hT.isZ _)) (hQT ⟨j₀ + 1, by omega⟩ _ (hT.isZ _)) s with
          ⟨h1, h2⟩ | ⟨h1, -⟩
        · exfalso
          rw [hcycQ0] at hb0
          have h3 := h2 hb0
          exact hstT0' (OneOf.eq_of_mem (hP.qBand_oneOf_t hQ s ⟨j₀, by omega⟩) h3 h1
            (isZDart_edge.mpr (hT.isZ _)) hu0t)
        · exact h1
      have hsidek : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
          sideArc D cQ yQ (!s) ⟨j₀ + 1, hjk⟩ := by
        rcases corner_end' (D.cellDarts_isBoundary _).nodup haQk hbQk huQk hstQk.ne
            (hQT' ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _)))
            (hQT ⟨j₀ + 1 + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))) s with
          ⟨h1, h2⟩ | ⟨h1, -⟩
        · exfalso
          rw [hcycQk] at hbk
          have h3 := h2 hbk
          exact hstTk.ne (OneOf.eq_of_mem (hP.qBand_oneOf_t hQ s ⟨j₀ + 1, hjk⟩) h1 h3 hukt
            (hT.isZ _))
        · exact h1
      exact hP.not_adjacent_q_succ hD hQ (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩) rfl hside0
        hu0t hsidek hukt hTrule hTsign
    · -- neither corner has the incoming θ-edge of `T` inside
      have hbk : yT ⟨0 + n + 2, by omega⟩ ∉ cycleArc D cellC gC s ⟨1, hkK⟩ :=
        fun h => hb0 (walk2 h)
      have hTQ0 : IsTQCell D (cT ⟨0, by omega⟩) :=
        hQ0 ▸ hP.isTQCell_of_isBandCell_q (hQ.step ⟨j₀, by omega⟩).isBandCell
      have hTQk : IsTQCell D (cT ⟨0 + n + 1, hqM⟩) :=
        hQl ▸ hP.isTQCell_of_isBandCell_q (hQ.step ⟨j₀ + 1, hjk⟩).isBandCell
      have hTside0 : yQ ⟨j₀ + 1, by omega⟩ ∈ sideArc D cT yT (!s) ⟨0, by omega⟩ ∧
          cycleArc D cellC gC s ⟨0, hK0⟩ ⊆ sideArc D cT yT (!s) ⟨0, by omega⟩ := by
        rcases corner_start (D.cellDarts_isBoundary _).nodup haT0 hbT0 huT0 hstT0.ne
            (hQT ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ ⟨0, by omega⟩))).symm
            (hQT ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨0 + 1, by omega⟩)).symm (!s) with ⟨h1, h2⟩ | h
        · refine ⟨h1, ?_⟩
          rw [hcycT0]
          exact h2
        · exfalso
          rw [← hcycT0] at h
          exact hb0 (by
            rwa [show (⟨0, by omega⟩ : Fin (M + 1)) = 0 from Fin.ext rfl] at h)
      have hcorner0 : yT ⟨0 + 1, by omega⟩ ∈ sideArc D cQ yQ s ⟨j₀, by omega⟩ := by
        rcases corner_start (D.cellDarts_isBoundary _).nodup haQ0 hbQ0 huQ0 hstQ0.ne
            (hQT' ⟨j₀, by omega⟩ _ (hT.isZ _)) (hQT ⟨j₀ + 1, by omega⟩ _ (hT.isZ _)) s with
          ⟨h1, -⟩ | h
        · exact h1
        · exfalso
          rw [← hcycQ0] at h
          have h' := hTside0.2 h
          exact hstQ0.ne (OneOf.eq_of_mem (hT.oneOf_q_of_isTQCell hTQ0 (!s)) h' hTside0.1
            (isZDart_edge.mpr (hQ.isZ _)) (hQ.isZ _))
      have hTsidek : D.pairing.edge (yQ ⟨j₀ + 1, by omega⟩) ∈
            sideArc D cT yT (!s) ⟨0 + n + 1, hqM⟩ ∧
          cycleArc D cellC gC s ⟨1, hkK⟩ ⊆ sideArc D cT yT (!s) ⟨0 + n + 1, hqM⟩ := by
        rcases corner_end (D.cellDarts_isBoundary _).nodup haTk hbTk huTk hstTk.ne
            (hQT' ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))).symm
            (hQT' ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨0 + n + 2, by omega⟩)).symm (!s) with
          ⟨h1, h2⟩ | h
        · refine ⟨h1, ?_⟩
          rw [hcycTk]
          exact h2
        · exfalso
          rw [← hcycTk] at h
          exact hbk h
      have hcornerk : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
          sideArc D cQ yQ s ⟨j₀ + 1, hjk⟩ := by
        rcases corner_end (D.cellDarts_isBoundary _).nodup haQk hbQk huQk hstQk.ne
            (hQT' ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _)))
            (hQT ⟨j₀ + 1 + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))) s with ⟨h1, -⟩ | h
        · exact h1
        · exfalso
          rw [← hcycQk] at h
          have h' := hTsidek.2 h
          exact hstQk.ne (OneOf.eq_of_mem (hT.oneOf_q_of_isTQCell hTQk (!s)) hTsidek.1 h'
            (isZDart_edge.mpr (hQ.isZ _)) (hQ.isZ _))
      exact hP.not_adjacent_q_succ hD hQ (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩) rfl
        hcorner0 hu0t hcornerk hukt hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin MQ, ∃ z, z ∈ sideArc D cQ yQ s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (hP.qBand_oneOf_t hQ s i)
  choose dQ hdQ using hex
  let d : Fin (k + n + 1) → D.Dart := fun t =>
    if h : 1 ≤ t.val ∧ t.val < k then dQ ⟨j₀ + t.val, by omega⟩ else gC t
  have hd_good : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t = dQ ⟨j₀ + t.val, by omega⟩ :=
    fun t h => dite_eq_left h
  have hcycQ : ∀ t : Fin (k + n + 1), ∀ (h1 : 1 ≤ t.val) (h2 : t.val < k),
      cycleArc D cellC gC s t = sideArc D cQ yQ s ⟨j₀ + t.val, by omega⟩ := by
    intro t h1 h2
    rw [hcellC, hgC, pathBigon_cycleArc t h1 h2 s, hfv _ h2.le, hgfv _ h2.le,
      hgfv (t.val - 1) (by omega)]
    have e : (⟨j₀ + (t.val - 1) + 1, by omega⟩ : Fin (MQ + 1)) =
        Fin.castSucc ⟨j₀ + t.val, by omega⟩ :=
      Fin.ext (by show j₀ + (t.val - 1) + 1 = j₀ + t.val; omega)
    rw [e]
    rfl
  have hd_mem : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t ∈ cycleArc D cellC gC s t := by
    intro t h
    rw [hcycQ t h.1 h.2, hd_good t h]
    exact (hdQ _).1
  have hd_t : ∀ t (h : 1 ≤ t.val ∧ t.val < k), isT S (D.label (d t)).1 = true := by
    intro t h
    rw [hd_good t h]
    exact (hdQ _).2
  have hdall : ∀ t, d t ∈ D.cellDarts (cellC t) := by
    intro t
    by_cases h : 1 ≤ t.val ∧ t.val < k
    · exact (hC.mem_cycleArc (hd_mem t h)).1
    · rw [show d t = gC t from dite_eq_right h]
      exact hC.mem t
  let exc : D.Dart → Prop := fun x =>
    x = D.pairing.edge (yT 0) ∨ x = yT ⟨0 + n + 2, by omega⟩
  have hbad : ∀ t, ∀ x ∈ cycleArc D cellC gC s t, isT S (D.label x).1 = true →
      ((1 ≤ t.val ∧ t.val < k) ∧ x = d t) ∨ exc x := by
    intro t x hx hxt
    obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc hx
    by_cases ht : 1 ≤ t.val ∧ t.val < k
    · refine Or.inl ⟨ht, ?_⟩
      rw [hcycQ t ht.1 ht.2] at hx
      rw [hd_good t ht]
      exact OneOf.eq_of_mem (hP.qBand_oneOf_t hQ s _) hx (hdQ _).1 hxt (hdQ _).2
    · right
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · obtain rfl : t = ⟨0, hK0⟩ := Fin.ext ht0
        rw [hcell0, hQ0] at m1
        rcases hstT0.only x m1 hxt with h | h
        · left
          rw [h]
          rfl
        · exact absurd (h.trans hin0.symm) m2
      · by_cases htk : t.val = k
        · obtain rfl : t = ⟨k, hkK⟩ := Fin.ext htk
          rw [hcellk, hQl] at m1
          rcases hstTk.only x m1 hxt with h | h
          · exact absurd (h.trans hgk.symm) m3
          · right
            exact h
        · exfalso
          have htk' : k < t.val := by omega
          have hcellt : cellC t = cS ⟨k + n + 1 - t.val, by omega⟩ := by
            rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
          have hgt : gC t = D.pairing.edge (yS ⟨k + n + 1 - t.val, by omega⟩) := by
            rw [hgC, pathBigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
          have hint : inDart D gC t = yS ⟨k + n + 1 - t.val + 1, by omega⟩ := by
            rw [hgC, pathBigon_inDart_band t htk', bandDartN_eq _ (by omega)]
            exact congrArg yS (Fin.ext (by show k + n + 2 - t.val = k + n + 1 - t.val + 1; omega))
          rw [hcellt] at m1
          rcases (hS.step ⟨k + n + 1 - t.val, by omega⟩).only x m1 hxt with h | h
          · exact m3 (h.trans hgt.symm)
          · exact m2 (h.trans hint.symm)
  -- a θ-band from an inner cell of `Q` does not end on a θ-edge of `T`
  have hexc : ∀ a : Fin (k + n + 1), 1 ≤ a.val ∧ a.val < k →
      ∀ (N : ℕ) (cI : Fin N → D.Cell) (yI : Fin (N + 1) → D.Dart), IsTBand D N cI yI →
        yI 0 = d a → (∀ i, CellInsideC hC s (cI i)) →
          exc (D.pairing.edge (yI (Fin.last N))) → False := by
    intro a ha N cI yI hW hy0 hin hx
    have hca : cellC a = cQ ⟨j₀ + a.val, by omega⟩ := by
      rw [hcellC, pathBigonCell_of_lt a ha.2, hfv _ ha.2.le]
    have hne := IsAnnulus.walk_ne hTA (by omega : n + 1 < M) (Pin := CellInsideC hC s)
      (fun q hq => by
        by_contra hle
        obtain ⟨t, ht⟩ := hTC q (by omega)
        exact hC.not_cellInside_cell s t (ht ▸ hq))
      (c₀ := cellC a) (fun q h => hmid a.val (by omega) ha.2 q (hca ▸ h)) hW
      (by rw [hy0]; exact hdall a) hin
    rcases hx with h | h
    · exact hne.1 h
    · exact hne.2 (h.trans (congrArg yT (Fin.ext (by simp only; omega))))
  -- a chord from the cell `1`
  have h1good : 1 ≤ (⟨1, by omega⟩ : Fin (k + n + 1)).val ∧
      (⟨1, by omega⟩ : Fin (k + n + 1)).val < k := ⟨le_rfl, by show 1 < k; omega⟩
  obtain ⟨b, hbg, hb⟩ := exists_chordS' hP hC hs hbad (hd_mem _ h1good) (hd_t _ h1good)
    (hexc _ h1good)
  -- a chord of least length
  let G : ℕ → Prop := fun L => ∃ a : Fin (k + n + 1), 1 ≤ a.val ∧ a.val + L < k ∧
    IsChordS hC s d a ((finRotate (k + n + 1) ^ L) a)
  have hG : ∃ L, G L := by
    refine ⟨b.val - 1, ⟨1, by omega⟩, le_rfl,
      by show 1 + (b.val - 1) < k; have := hbg.1; have := hbg.2; omega, ?_⟩
    have e : (finRotate (k + n + 1) ^ (b.val - 1)) ⟨1, by omega⟩ = b := by
      apply Fin.ext
      have := hbg.1
      have := hbg.2
      rw [finRotate_pow_val_of_lt _ (by show 1 + (b.val - 1) < k + n + 1; omega)]
      show 1 + (b.val - 1) = b.val
      omega
    rw [e]
    exact hb
  classical
  obtain ⟨L, ⟨a, ha1, haL, hch⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · interval_cases L
    · exact hch.ne (by rw [pow_zero, Perm.one_apply])
    · have hv : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
        finRotate_pow_val_of_lt a (by omega)
      have hga : 1 ≤ a.val ∧ a.val < k := ⟨ha1, by omega⟩
      have hgb : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
          ((finRotate (k + n + 1) ^ 1) a).val < k := by
        rw [hv]
        omega
      have hrule := hch.rule hP
      have hsign := hch.sign
      rw [hd_good a hga, hd_good _ hgb] at hrule hsign
      exact hP.not_adjacent_q_succ hD hQ (i := ⟨j₀ + a.val, by omega⟩)
        (j := ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩)
        (by show j₀ + ((finRotate (k + n + 1) ^ 1) a).val = j₀ + a.val + 1; omega)
        (hdQ _).1 (hdQ _).2 (hdQ _).1 (hdQ _).2 hrule hsign
  · have hv1 : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
      finRotate_pow_val_of_lt a (by omega)
    have hg1 : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
        ((finRotate (k + n + 1) ^ 1) a).val < k := by
      rw [hv1]
      omega
    obtain ⟨e, -, hce⟩ := exists_chordS' hP hC hs hbad (hd_mem _ hg1) (hd_t _ hg1)
      (hexc _ hg1)
    have hvL : ((finRotate (k + n + 1) ^ L) a).val = a.val + L :=
      finRotate_pow_val_of_lt a (by omega)
    have hgL : 1 ≤ ((finRotate (k + n + 1) ^ L) a).val ∧
        ((finRotate (k + n + 1) ^ L) a).val < k := by
      rw [hvL]
      omega
    have hq : ∀ i < L, ¬ D.IsZDart (tLetters S) (gC ((finRotate (k + n + 1) ^ i) a)) := by
      intro i hi
      have hvi : ((finRotate (k + n + 1) ^ i) a).val = a.val + i :=
        finRotate_pow_val_of_lt a (by omega)
      rw [hgC, pathBigonDart_of_lt ((finRotate (k + n + 1) ^ i) a) (by omega),
        hgfv (((finRotate (k + n + 1) ^ i) a).val) (by omega)]
      exact not_isZDart_q_t (hQ.isZ _)
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordS.inside hC hdall (by omega : 1 ≤ L) (by omega) hq hch
      (hd_mem _ hgL) (i := 1) one_pos (by omega) (hd_mem _ hg1) hce
    have hGj : G (j - 1) := by
      refine ⟨(finRotate (k + n + 1) ^ 1) a, hg1.1, by rw [hv1]; omega, ?_⟩
      have he : (finRotate (k + n + 1) ^ (j - 1)) ((finRotate (k + n + 1) ^ 1) a) =
          (finRotate (k + n + 1) ^ j) a := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **A θ-annulus and a q-band cross at most once** (W25 Lemma 8.3(a), W20 Lemma 8.1(1), for
θ-bands that close up): in a dipole-free diagram over a presentation with `IsSPres S P`, a
θ-annulus and any q-band (which may end on a hub or a disk) have at most one common cell. -/
theorem IsSPres.tAnnulus_qBand_cross_at_most_once (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' := by
  by_contra hne
  have hjne : j ≠ j' := by
    rintro rfl
    exact hne (hTA.1.injective (h.trans h'.symm))
  have hM := hTA.2.1
  classical
  let Sx : ℕ → Prop := fun n => ∃ b, ∃ (hb : b + n + 1 < m₂),
    (∃ q, cell₂ ⟨b, by omega⟩ = cT q) ∧ ∃ q, cell₂ ⟨b + n + 1, hb⟩ = cT q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · exact ⟨j'.val - j.val - 1, j.val, by omega, ⟨_, h.symm⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j.val + (j'.val - j.val - 1) + 1 = j'.val; omega))).trans h'.symm⟩⟩
    · exact ⟨j.val - j'.val - 1, j'.val, by omega, ⟨_, h'.symm⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j'.val + (j.val - j'.val - 1) + 1 = j.val; omega))).trans h.symm⟩⟩
  obtain ⟨b, hb, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := Nat.find_spec hS
  set n := Nat.find hS with hn
  have hmin : ∀ t (_ : 0 < t) (_ : t < n + 1) q, cell₂ ⟨b + t, by omega⟩ ≠ cT q := by
    intro t ht0 htn q hq
    have : Sx (t - 1) := ⟨b, by omega, ⟨qa, hqa⟩, ⟨q, (congrArg cell₂ (Fin.ext (by show b + (t - 1) + 1 = b + t; omega))).trans hq⟩⟩
    have := Nat.find_min' hS this
    omega
  have hqne : qa ≠ qb := by
    intro hq
    rw [hq, ← hqb] at hqa
    have := congrArg Fin.val (hB₂.injective hqa)
    simp only at this
    omega
  -- rotate the annulus so that `qa` becomes `0`
  obtain ⟨d, hdM, hd0, hdq⟩ : ∃ d, d < M ∧ 0 < d ∧ (d + qa.val) % M = qb.val := by
    have hv : qa.val ≠ qb.val := Fin.val_ne_of_ne hqne
    have hqb' := qb.isLt
    rcases Nat.lt_or_ge qa.val qb.val with h | h
    · exact ⟨qb.val - qa.val, by omega, by omega, by
        rw [show qb.val - qa.val + qa.val = qb.val by omega, Nat.mod_eq_of_lt hqb']⟩
    · exact ⟨qb.val + M - qa.val, by omega, by omega, by
        rw [show qb.val + M - qa.val + qa.val = qb.val + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hqb']⟩
  have hR := hTA.rotate qa.val
  refine hP.no_crossBigonQ_ann hD hR (n := d - 1) (by omega) hB₂ (j₀ := b) (k := n + 1)
    (by omega) (by omega) ?_ ?_ ?_
  · exact hqa.trans (congrArg cT (Fin.ext (by simp [Nat.mod_eq_of_lt qa.isLt])))
  · refine ((congrArg cell₂ (Fin.ext rfl)).trans hqb).trans (congrArg cT (Fin.ext ?_))
    show qb.val = (0 + (d - 1) + 1 + qa.val) % M
    rw [show 0 + (d - 1) + 1 = d by omega, hdq]
  · intro i hi0 hik q hq
    exact hmin i hi0 hik _ hq

/-- **No bigon of a θ-annulus and an a-band.** In a dipole-free diagram over a presentation with
`IsSPres S P`, let `T` be a θ-annulus and `A` an a-band whose cells `A j₀` and `A (j₀ + k)`
(`k ≥ 1`) are the cells `T 0` and `T (n + 1)` of `T`, and whose cells strictly between are not
cells of `T`. This is impossible. -/
theorem IsSPres.no_crossBigonA_ann (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTann : D.IsAnnulus (tLetters S) M cT yT) {n : ℕ} (hqM : 0 + n + 1 < M)
    {a : Y} {MA : ℕ} {cA : Fin MA → D.Cell} {yA : Fin (MA + 1) → D.Dart}
    (hA : IsABand D a MA cA yA) {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < MA)
    (hA0 : cA ⟨j₀, by omega⟩ = cT ⟨0, by omega⟩) (hAl : cA ⟨j₀ + k, hjk⟩ = cT ⟨0 + n + 1, hqM⟩)
    (hmid : ∀ i (_ : 0 < i) (_ : i < k) q, cA ⟨j₀ + i, by omega⟩ ≠ cT q) : False := by
  have hT : IsTBand D M cT yT := hTann.1
  have hMA : 0 < MA := by omega
  have hAT : ∀ (i : Fin (MA + 1)) (x : D.Dart), D.IsZDart (tLetters S) x → x ≠ yA i :=
    fun i x hx he => not_isZDart_a_t (hA.1.isZ i) (he ▸ hx)
  have hAT' : ∀ (i : Fin (MA + 1)) (x : D.Dart), D.IsZDart (tLetters S) x →
      x ≠ D.pairing.edge (yA i) :=
    fun i x hx he => not_isZDart_a_t (isZDart_edge.mpr (hA.1.isZ i)) (he ▸ hx)
  -- the segment of `T`
  obtain ⟨cS, yS, hS, hcS, hyS⟩ : ∃ (cS : Fin (n + 2) → D.Cell) (yS : Fin (n + 3) → D.Dart),
      IsTBand D (n + 2) cS yS ∧ (∀ p (hp : p < n + 2), cS ⟨p, hp⟩ = cT ⟨0 + p, by omega⟩) ∧
        ∀ p (hp : p < n + 3), yS ⟨p, hp⟩ = yT ⟨0 + p, by omega⟩ :=
    ⟨_, _, hT.segment 0 (n + 1) (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
  -- the path of cells `A j₀, …, A (j₀ + k)`
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom' cA hMA j₀ i = cA ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom'_eq cA hMA (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom' yA j₀ i = yA ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom'_eq yA (by omega)
  have hmem : ∀ i < k, bandDartFrom' yA j₀ i ∈ D.cellDarts (bandCellFrom' cA hMA j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hA.1.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom' yA j₀ i) ∈ D.cellDarts (bandCellFrom' cA hMA j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hA.1.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom' cA hMA j₀ i = bandCellFrom' cA hMA j₀ j →
      i = j := by
    intro i j hi hj h
    rw [hfv i hi, hfv j hj] at h
    have := congrArg Fin.val (hA.1.injective h)
    simp only at this
    omega
  have hne : ∀ i j, i < k → j < k →
      D.pairing.edge (bandDartFrom' yA j₀ i) ≠ bandDartFrom' yA j₀ j := by
    intro i j hi hj
    rw [hgfv i hi.le, hgfv j hj.le]
    exact hA.1.edge_ne _ _
  have hgZ : ∀ i < k, ¬ D.IsZDart (tLetters S) (bandDartFrom' yA j₀ i) := by
    intro i hi
    rw [hgfv i hi.le]
    exact not_isZDart_a_t (hA.1.isZ _)
  have hS0 : cS 0 = bandCellFrom' cA hMA j₀ 0 := by
    rw [hfv 0 (by omega), show (0 : Fin (n + 2)) = ⟨0, by omega⟩ from Fin.ext (by simp), hcS]
    exact hA0.symm
  have hSl : cS (Fin.last _) = bandCellFrom' cA hMA j₀ k := by
    rw [hfv k le_rfl]
    have e : cT ⟨0 + (n + 1), by omega⟩ = cT ⟨0 + n + 1, hqM⟩ := rfl
    exact (hcS (n + 1) (by omega)).trans (e.trans hAl.symm)
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cS ⟨p, hp⟩ ≠ bandCellFrom' cA hMA j₀ j := by
    intro p hp h1 h2 j hj
    rw [hfv j hj, hcS]
    intro h
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have := congrArg Fin.val (hT.injective (h.trans hA0))
      simp only at this
      omega
    · rcases Nat.lt_or_ge j k with hjk' | hjk'
      · exact hmid j hj0 hjk' _ h.symm
      · obtain rfl : j = k := by omega
        have := congrArg Fin.val (hT.injective (h.trans hAl))
        simp only at this
        omega
  have hC := pathBigon_isCellCycle (Z := tLetters S) hk hmem hmem' hinj hne hgZ hS hS0 hSl hmid'
  set cellC := pathBigonCell D (bandCellFrom' cA hMA j₀) k cS with hcellC
  set gC := pathBigonDart D (bandDartFrom' yA j₀) k yS with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
  -- the cells of the cycle that are cells of `T`
  have hCT : ∀ t (q : Fin M), cellC t = cT q → q.val ≤ 0 + n + 1 := by
    intro t q h
    have ht' := t.isLt
    by_cases ht : t.val < k
    · rw [hcellC, pathBigonCell_of_lt t ht, hfv _ ht.le] at h
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · have h' : cA ⟨j₀, by omega⟩ = cT q := (congrArg cA (Fin.ext (by simp [ht0]))).trans h
        have := congrArg Fin.val (hT.injective (hA0.symm.trans h'))
        simp only at this
        omega
      · exact absurd h (hmid t.val ht0 ht q)
    · rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega), hcS] at h
      have := congrArg Fin.val (hT.injective h)
      simp only at this
      omega
  have hK0 : 0 < k + n + 1 := by omega
  have hkK : k < k + n + 1 := by omega
  -- the cells `T q`, `q ≤ n + 1`, are cells of the cycle
  have hTC : ∀ q : Fin M, q.val ≤ 0 + n + 1 → ∃ t, cellC t = cT q := by
    intro q hq
    rcases Nat.eq_zero_or_pos q.val with hq0 | hq0
    · refine ⟨⟨0, hK0⟩, ?_⟩
      rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega), hfv 0 (by omega)]
      exact hA0.trans (congrArg cT (Fin.ext (by simp [hq0])))
    · refine ⟨⟨k + n + 1 - q.val, by omega⟩, ?_⟩
      rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k + n + 1 - q.val by omega),
        bandCellN_eq _ (by simp only; omega), hcS]
      exact congrArg cT (Fin.ext (by
        show 0 + (k + n + 1 - (k + n + 1 - q.val)) = q.val
        omega))
  -- **the corner `A j₀ = T 0`**
  have hcell0 : cellC ⟨0, hK0⟩ = cA ⟨j₀, by omega⟩ := by
    rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega)]
    exact hfv 0 (by omega)
  have hg0 : gC ⟨0, hK0⟩ = yA ⟨j₀ + 1, by omega⟩ := by
    rw [hgC, pathBigonDart_of_lt _ (show 0 < k by omega)]
    exact hgfv 0 (by omega)
  have hin0 : inDart D gC ⟨0, hK0⟩ = yT ⟨0 + 1, by omega⟩ :=
    (pathBigon_inDart_zero _ rfl).trans (hyS 1 (by omega))
  have hstA0 := hA.1.step ⟨j₀, by omega⟩
  have hstT0 := hT.step ⟨0, by omega⟩
  have haA0 : D.pairing.edge (yA ⟨j₀, by omega⟩) ∈ D.cellDarts (cA ⟨j₀, by omega⟩) := hstA0.mem
  have hbA0 : yA ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cA ⟨j₀, by omega⟩) := hstA0.mem'
  have haT0 : D.pairing.edge (yT ⟨0, by omega⟩) ∈ D.cellDarts (cT ⟨0, by omega⟩) := hstT0.mem
  have hbT0 : yT ⟨0 + 1, by omega⟩ ∈ D.cellDarts (cT ⟨0, by omega⟩) := hstT0.mem'
  have huA0 : yT ⟨0 + 1, by omega⟩ ∈ D.cellDarts (cA ⟨j₀, by omega⟩) := by
    rw [hA0]
    exact hbT0
  have huT0 : yA ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cT ⟨0, by omega⟩) := by
    rw [← hA0]
    exact hbA0
  have hcycT0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨0, by omega⟩)) (yT ⟨0 + 1, by omega⟩)
        (yA ⟨j₀ + 1, by omega⟩)
      else arc (D.cellDarts (cT ⟨0, by omega⟩)) (yA ⟨j₀ + 1, by omega⟩)
        (yT ⟨0 + 1, by omega⟩)) := by
    have hc : cellC ⟨0, hK0⟩ = cT ⟨0, by omega⟩ := hcell0.trans hA0
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hg0, hin0, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycA0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif s then arc (D.cellDarts (cA ⟨j₀, by omega⟩)) (yA ⟨j₀ + 1, by omega⟩)
        (yT ⟨0 + 1, by omega⟩)
      else arc (D.cellDarts (cA ⟨j₀, by omega⟩)) (yT ⟨0 + 1, by omega⟩)
        (yA ⟨j₀ + 1, by omega⟩)) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcell0, hg0, hin0, Bool.cond_false,
      Bool.cond_true]
  -- **the corner `A (j₀ + k) = T (n + 1)`**
  have hcellk : cellC ⟨k, hkK⟩ = cA ⟨j₀ + k, hjk⟩ := by
    rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandCellN_eq _ (by omega), hcS]
    exact hAl.symm
  have hgk : gC ⟨k, hkK⟩ = D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) := by
    rw [hgC, pathBigonDart_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandDartN_eq _ (by omega)]
    exact congrArg D.pairing.edge (hyS (n + 1) (by omega))
  have hink : inDart D gC ⟨k, hkK⟩ = D.pairing.edge (yA ⟨j₀ + k, by omega⟩) := by
    rw [hgC, pathBigon_inDart _ (show 0 < k by omega) (show k ≤ k from le_rfl),
      hgfv (k - 1) (by omega)]
    exact congrArg (fun z => D.pairing.edge (yA z))
      (Fin.ext (by show j₀ + (k - 1) + 1 = j₀ + k; omega))
  have hstAk := hA.1.step ⟨j₀ + k, hjk⟩
  have hstTk := hT.step ⟨0 + n + 1, hqM⟩
  have haAk : D.pairing.edge (yA ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cA ⟨j₀ + k, hjk⟩) :=
    hstAk.mem
  have hbAk : yA ⟨j₀ + k + 1, by omega⟩ ∈ D.cellDarts (cA ⟨j₀ + k, hjk⟩) := hstAk.mem'
  have haTk : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cT ⟨0 + n + 1, hqM⟩) := hstTk.mem
  have hbTk : yT ⟨0 + n + 2, by omega⟩ ∈ D.cellDarts (cT ⟨0 + n + 1, hqM⟩) := hstTk.mem'
  have huAk : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cA ⟨j₀ + k, hjk⟩) := by
    rw [hAl]
    exact haTk
  have huTk : D.pairing.edge (yA ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cT ⟨0 + n + 1, hqM⟩) := by
    rw [← hAl]
    exact haAk
  have hcycTk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨0 + n + 1, hqM⟩)) (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))
      else arc (D.cellDarts (cT ⟨0 + n + 1, hqM⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))) := by
    have hc : cellC ⟨k, hkK⟩ = cT ⟨0 + n + 1, hqM⟩ := hcellk.trans hAl
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hgk, hink, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycAk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif s then arc (D.cellDarts (cA ⟨j₀ + k, hjk⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))
      else arc (D.cellDarts (cA ⟨j₀ + k, hjk⟩)) (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcellk, hgk, hink, Bool.cond_false,
      Bool.cond_true]
  have hu0t : D.IsZDart (tLetters S) (yT ⟨0 + 1, by omega⟩) := hT.isZ _
  have hukt : D.IsZDart (tLetters S) (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩)) :=
    isZDart_edge.mpr (hT.isZ _)
  -- the rule and the signs of `T` at the two corners
  have hTrule : ruleOf S (D.label (yT ⟨0 + 1, by omega⟩)).1 =
      ruleOf S (D.label (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))).1 := by
    rw [D.paired]
    exact (hP.rule_eq hT _).trans (hP.rule_eq hT _).symm
  have hTsign : (D.label (yT ⟨0 + 1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨0 + 1, by omega⟩, hT.sign_eq ⟨0 + n + 1, _⟩]
    cases (D.label (yT 0)).2 <;> simp
  have hmem0 : D.pairing.edge (yT 0) ∈ D.cellDarts (cellC ⟨0, hK0⟩) := by
    rw [hcell0, hA0]
    exact haT0
  have hmemk : yT ⟨0 + n + 2, by omega⟩ ∈ D.cellDarts (cellC ⟨k, hkK⟩) := by
    rw [hcellk, hAl]
    exact hbTk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `A`
    obtain rfl : k = 1 := by omega
    -- walking `T` backwards from `T 0` and forwards from `T (n + 1)`
    have walk1 : D.pairing.edge (yT 0) ∈ cycleArc D cellC gC s ⟨0, hK0⟩ →
        yT ⟨0 + n + 2, by omega⟩ ∈ cycleArc D cellC gC s ⟨1, hkK⟩ := by
      intro h
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      have hR := hT.reverse
      have hR0 : D.pairing.edge (yT (Fin.rev (⟨0, by omega⟩ : Fin (M + 1)))) =
          D.pairing.edge (yT 0) := by
        rw [show (Fin.rev (⟨0, by omega⟩ : Fin (M + 1))) = Fin.last M from
          Fin.ext (by simp), ← hTann.2.2]
      obtain ⟨w1, w2, w3⟩ := hC.walk_side (s := s) hR (p := 0) (by omega)
        (by rw [hR0]; exact hside)
        (by rw [hR0]; exact hg') (by rw [hR0]; exact he') (M - n - 2) (by omega) (by omega)
        (fun r' h' _ hr' j hj => by
          have h5 := hCT j _ hj
          simp only [Fin.val_rev] at h5
          omega)
      have hrv : (Fin.rev (⟨M - n - 2, by omega⟩ : Fin (M + 1))) = ⟨0 + n + 2, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      have w1' : Side hC.dualPath s (Sum.inl (D.pairing.edge (yT ⟨0 + n + 2, by omega⟩))) := by
        rw [← hrv]
        exact w1
      have w2' : ∀ j, gC j ≠ D.pairing.edge (yT ⟨0 + n + 2, by omega⟩) := by
        rw [← hrv]
        exact w2
      have w3' : ∀ j, D.pairing.edge (gC j) ≠ D.pairing.edge (yT ⟨0 + n + 2, by omega⟩) := by
        rw [← hrv]
        exact w3
      obtain ⟨v1, v2, v3⟩ := hC.side_edge w1' w2' w3'
      rw [D.pairing.edge_edge] at v1 v2 v3
      exact hC.mem_cycleArc_of_side hmemk (fun h => v3 _ h.symm) (fun h => v2 _ h.symm) v1
    have walk2 : yT ⟨0 + n + 2, by omega⟩ ∈ cycleArc D cellC gC s ⟨1, hkK⟩ →
        D.pairing.edge (yT 0) ∈ cycleArc D cellC gC s ⟨0, hK0⟩ := by
      intro h
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      obtain ⟨w1, w2, w3⟩ := hC.walk_side hT (p := 0 + n + 2) (by omega) hside hg' he' M
        (by omega) le_rfl (fun r' h' hr' _ j hj => by
          have h5 := hCT j _ hj
          simp only at h5
          omega)
      have hl : yT ⟨M, by omega⟩ = yT 0 := by
        rw [hTann.2.2]
        rfl
      rw [hl] at w1 w2 w3
      obtain ⟨v1, v2, v3⟩ := hC.side_edge w1 w2 w3
      exact hC.mem_cycleArc_of_side hmem0 (fun h => v3 _ h.symm) (fun h => v2 _ h.symm) v1
    have hstT0' : D.pairing.edge (yT 0) ≠ yT ⟨0 + 1, by omega⟩ := by
      have := hstT0.ne
      rwa [show (Fin.castSucc (⟨0, by omega⟩ : Fin M)) = 0 from Fin.ext rfl] at this
    by_cases hb0 : D.pairing.edge (yT 0) ∈ cycleArc D cellC gC s ⟨0, hK0⟩
    · -- both corners have the incoming θ-edge of `T` inside: the θ-edges of `T` on the two
      -- cells of `A` lie on the side `!s`
      have hbk := walk1 hb0
      have hside0 : yT ⟨0 + 1, by omega⟩ ∈ sideArc D cA yA (!s) ⟨j₀, by omega⟩ := by
        rcases corner_start' (D.cellDarts_isBoundary _).nodup haA0 hbA0 huA0 hstA0.ne
            (hAT' ⟨j₀, by omega⟩ _ (hT.isZ _)) (hAT ⟨j₀ + 1, by omega⟩ _ (hT.isZ _)) s with
          ⟨h1, h2⟩ | ⟨h1, -⟩
        · exfalso
          rw [hcycA0] at hb0
          have h3 := h2 hb0
          exact hstT0' (OneOf.eq_of_mem (IsABand.oneOf_t' hA s ⟨j₀, by omega⟩) h3 h1
            (isZDart_edge.mpr (hT.isZ _)) hu0t)
        · exact h1
      have hsidek : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
          sideArc D cA yA (!s) ⟨j₀ + 1, hjk⟩ := by
        rcases corner_end' (D.cellDarts_isBoundary _).nodup haAk hbAk huAk hstAk.ne
            (hAT' ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _)))
            (hAT ⟨j₀ + 1 + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))) s with
          ⟨h1, h2⟩ | ⟨h1, -⟩
        · exfalso
          rw [hcycAk] at hbk
          have h3 := h2 hbk
          exact hstTk.ne (OneOf.eq_of_mem (IsABand.oneOf_t' hA s ⟨j₀ + 1, hjk⟩) h1 h3 hukt
            (hT.isZ _))
        · exact h1
      exact not_adjacent_a' hD hA (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩)
        (fun h => absurd (congrArg Fin.val h) (by show j₀ ≠ j₀ + 1; omega))
        (hA.1.step ⟨j₀ + 1, hjk⟩).mem hside0 hu0t hsidek hukt hTrule hTsign
    · -- neither corner has the incoming θ-edge of `T` inside: the inner sides of the corners
      -- are empty, as the sides of `T` at a (θ,a)-cell consist of the a-edge only
      have hbk : yT ⟨0 + n + 2, by omega⟩ ∉ cycleArc D cellC gC s ⟨1, hkK⟩ :=
        fun h => hb0 (walk2 h)
      have hTA0 : IsTACell D (cT ⟨0, by omega⟩) := hA0 ▸ hA.2 ⟨j₀, by omega⟩
      have hTAk : IsTACell D (cT ⟨0 + n + 1, hqM⟩) := hAl ▸ hA.2 ⟨j₀ + 1, hjk⟩
      have hempty0 : ∀ x, x ∉ cycleArc D cellC gC s ⟨0, hK0⟩ := by
        rcases corner_start (D.cellDarts_isBoundary _).nodup haT0 hbT0 huT0 hstT0.ne
            (hAT ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ ⟨0, by omega⟩))).symm
            (hAT ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨0 + 1, by omega⟩)).symm (!s) with ⟨h1, h2⟩ | h
        · intro x hx
          obtain ⟨-, -, m3⟩ := hC.mem_cycleArc hx
          rw [hcycT0] at hx
          exact m3 ((IsTBand.eq_of_mem_sideArc' hT hTA0 (s := !s) (h2 hx) h1).trans hg0.symm)
        · exfalso
          rw [← hcycT0] at h
          exact hb0 (by
            rwa [show (⟨0, by omega⟩ : Fin (M + 1)) = 0 from Fin.ext rfl] at h)
      have hA0side : yT ⟨0 + 1, by omega⟩ ∈ sideArc D cA yA s ⟨j₀, by omega⟩ := by
        rcases corner_start (D.cellDarts_isBoundary _).nodup haA0 hbA0 huA0 hstA0.ne
            (hAT' ⟨j₀, by omega⟩ _ (hT.isZ _)) (hAT ⟨j₀ + 1, by omega⟩ _ (hT.isZ _)) s with
          ⟨h1, -⟩ | h
        · exact h1
        · rw [← hcycA0] at h
          exact absurd h (hempty0 _)
      have hemptyk : ∀ x, x ∉ cycleArc D cellC gC s ⟨1, hkK⟩ := by
        rcases corner_end (D.cellDarts_isBoundary _).nodup haTk hbTk huTk hstTk.ne
            (hAT' ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))).symm
            (hAT' ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨0 + n + 2, by omega⟩)).symm (!s) with
          ⟨h1, h2⟩ | h
        · intro x hx
          obtain ⟨-, m2, -⟩ := hC.mem_cycleArc hx
          rw [hcycTk] at hx
          exact m2 ((IsTBand.eq_of_mem_sideArc' hT hTAk (s := !s) (h2 hx) h1).trans hink.symm)
        · exfalso
          rw [← hcycTk] at h
          exact hbk h
      have hAkside : D.pairing.edge (yT ⟨0 + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
          sideArc D cA yA s ⟨j₀ + 1, hjk⟩ := by
        rcases corner_end (D.cellDarts_isBoundary _).nodup haAk hbAk huAk hstAk.ne
            (hAT' ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _)))
            (hAT ⟨j₀ + 1 + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))) s with ⟨h1, -⟩ | h
        · exact h1
        · rw [← hcycAk] at h
          exact absurd h (hemptyk _)
      exact not_adjacent_a' hD hA (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩)
        (fun h => absurd (congrArg Fin.val h) (by show j₀ ≠ j₀ + 1; omega))
        (hA.1.step ⟨j₀ + 1, hjk⟩).mem hA0side (hT.isZ _) hAkside (isZDart_edge.mpr (hT.isZ _))
        hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin MA, ∃ z, z ∈ sideArc D cA yA s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (IsABand.oneOf_t' hA s i)
  choose dA hdA using hex
  let d : Fin (k + n + 1) → D.Dart := fun t =>
    if h : 1 ≤ t.val ∧ t.val < k then dA ⟨j₀ + t.val, by omega⟩ else gC t
  have hd_good : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t = dA ⟨j₀ + t.val, by omega⟩ :=
    fun t h => dite_eq_left h
  have hcycA : ∀ t : Fin (k + n + 1), ∀ (h1 : 1 ≤ t.val) (h2 : t.val < k),
      cycleArc D cellC gC s t = sideArc D cA yA s ⟨j₀ + t.val, by omega⟩ := by
    intro t h1 h2
    rw [hcellC, hgC, pathBigon_cycleArc t h1 h2 s, hfv _ h2.le, hgfv _ h2.le,
      hgfv (t.val - 1) (by omega)]
    have e : (⟨j₀ + (t.val - 1) + 1, by omega⟩ : Fin (MA + 1)) =
        Fin.castSucc ⟨j₀ + t.val, by omega⟩ :=
      Fin.ext (by show j₀ + (t.val - 1) + 1 = j₀ + t.val; omega)
    rw [e]
    rfl
  have hd_mem : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t ∈ cycleArc D cellC gC s t := by
    intro t h
    rw [hcycA t h.1 h.2, hd_good t h]
    exact (hdA _).1
  have hd_t : ∀ t (h : 1 ≤ t.val ∧ t.val < k), isT S (D.label (d t)).1 = true := by
    intro t h
    rw [hd_good t h]
    exact (hdA _).2
  have hdall : ∀ t, d t ∈ D.cellDarts (cellC t) := by
    intro t
    by_cases h : 1 ≤ t.val ∧ t.val < k
    · exact (hC.mem_cycleArc (hd_mem t h)).1
    · rw [show d t = gC t from dite_eq_right h]
      exact hC.mem t
  let exc : D.Dart → Prop := fun x =>
    x = D.pairing.edge (yT 0) ∨ x = yT ⟨0 + n + 2, by omega⟩
  have hbad : ∀ t, ∀ x ∈ cycleArc D cellC gC s t, isT S (D.label x).1 = true →
      ((1 ≤ t.val ∧ t.val < k) ∧ x = d t) ∨ exc x := by
    intro t x hx hxt
    obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc hx
    by_cases ht : 1 ≤ t.val ∧ t.val < k
    · refine Or.inl ⟨ht, ?_⟩
      rw [hcycA t ht.1 ht.2] at hx
      rw [hd_good t ht]
      exact OneOf.eq_of_mem (IsABand.oneOf_t' hA s _) hx (hdA _).1 hxt (hdA _).2
    · right
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · obtain rfl : t = ⟨0, hK0⟩ := Fin.ext ht0
        rw [hcell0, hA0] at m1
        rcases hstT0.only x m1 hxt with h | h
        · left
          rw [h]
          rfl
        · exact absurd (h.trans hin0.symm) m2
      · by_cases htk : t.val = k
        · obtain rfl : t = ⟨k, hkK⟩ := Fin.ext htk
          rw [hcellk, hAl] at m1
          rcases hstTk.only x m1 hxt with h | h
          · exact absurd (h.trans hgk.symm) m3
          · right
            exact h
        · exfalso
          have htk' : k < t.val := by omega
          have hcellt : cellC t = cS ⟨k + n + 1 - t.val, by omega⟩ := by
            rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
          have hgt : gC t = D.pairing.edge (yS ⟨k + n + 1 - t.val, by omega⟩) := by
            rw [hgC, pathBigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
          have hint : inDart D gC t = yS ⟨k + n + 1 - t.val + 1, by omega⟩ := by
            rw [hgC, pathBigon_inDart_band t htk', bandDartN_eq _ (by omega)]
            exact congrArg yS (Fin.ext (by show k + n + 2 - t.val = k + n + 1 - t.val + 1; omega))
          rw [hcellt] at m1
          rcases (hS.step ⟨k + n + 1 - t.val, by omega⟩).only x m1 hxt with h | h
          · exact m3 (h.trans hgt.symm)
          · exact m2 (h.trans hint.symm)
  -- a θ-band from an inner cell of `A` does not end on a θ-edge of `T`
  have hexc : ∀ a : Fin (k + n + 1), 1 ≤ a.val ∧ a.val < k →
      ∀ (N : ℕ) (cI : Fin N → D.Cell) (yI : Fin (N + 1) → D.Dart), IsTBand D N cI yI →
        yI 0 = d a → (∀ i, CellInsideC hC s (cI i)) →
          exc (D.pairing.edge (yI (Fin.last N))) → False := by
    intro a ha N cI yI hW hy0 hin hx
    have hca : cellC a = cA ⟨j₀ + a.val, by omega⟩ := by
      rw [hcellC, pathBigonCell_of_lt a ha.2, hfv _ ha.2.le]
    have hne := IsAnnulus.walk_ne hTann (by omega : n + 1 < M) (Pin := CellInsideC hC s)
      (fun q hq => by
        by_contra hle
        obtain ⟨t, ht⟩ := hTC q (by omega)
        exact hC.not_cellInside_cell s t (ht ▸ hq))
      (c₀ := cellC a) (fun q h => hmid a.val (by omega) ha.2 q (hca ▸ h)) hW
      (by rw [hy0]; exact hdall a) hin
    rcases hx with h | h
    · exact hne.1 h
    · exact hne.2 (h.trans (congrArg yT (Fin.ext (by simp only; omega))))
  -- a chord from the cell `1`
  have h1good : 1 ≤ (⟨1, by omega⟩ : Fin (k + n + 1)).val ∧
      (⟨1, by omega⟩ : Fin (k + n + 1)).val < k := ⟨le_rfl, by show 1 < k; omega⟩
  obtain ⟨b, hbg, hb⟩ := exists_chordS' hP hC hs hbad (hd_mem _ h1good) (hd_t _ h1good)
    (hexc _ h1good)
  -- a chord of least length
  let G : ℕ → Prop := fun L => ∃ a : Fin (k + n + 1), 1 ≤ a.val ∧ a.val + L < k ∧
    IsChordS hC s d a ((finRotate (k + n + 1) ^ L) a)
  have hG : ∃ L, G L := by
    refine ⟨b.val - 1, ⟨1, by omega⟩, le_rfl,
      by show 1 + (b.val - 1) < k; have := hbg.1; have := hbg.2; omega, ?_⟩
    have e : (finRotate (k + n + 1) ^ (b.val - 1)) ⟨1, by omega⟩ = b := by
      apply Fin.ext
      have := hbg.1
      have := hbg.2
      rw [finRotate_pow_val_of_lt _ (by show 1 + (b.val - 1) < k + n + 1; omega)]
      show 1 + (b.val - 1) = b.val
      omega
    rw [e]
    exact hb
  classical
  obtain ⟨L, ⟨a, ha1, haL, hch⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · interval_cases L
    · exact hch.ne (by rw [pow_zero, Perm.one_apply])
    · have hv : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
        finRotate_pow_val_of_lt a (by omega)
      have hga : 1 ≤ a.val ∧ a.val < k := ⟨ha1, by omega⟩
      have hgb : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
          ((finRotate (k + n + 1) ^ 1) a).val < k := by
        rw [hv]
        omega
      have hrule := hch.rule hP
      have hsign := hch.sign
      rw [hd_good a hga, hd_good _ hgb] at hrule hsign
      have hx : D.pairing.edge (yA (Fin.succ ⟨j₀ + a.val, by omega⟩)) ∈
          D.cellDarts (cA ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩) := by
        have h := (hA.1.step ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩).mem
        have e : (Fin.castSucc ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩ :
            Fin (MA + 1)) = Fin.succ ⟨j₀ + a.val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        rwa [e] at h
      exact not_adjacent_a' hD hA (fun h => absurd (congrArg Fin.val h)
        (by show j₀ + a.val ≠ j₀ + ((finRotate (k + n + 1) ^ 1) a).val; omega)) hx
        (hdA _).1 (hdA _).2 (hdA _).1 (hdA _).2 hrule hsign
  · have hv1 : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
      finRotate_pow_val_of_lt a (by omega)
    have hg1 : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
        ((finRotate (k + n + 1) ^ 1) a).val < k := by
      rw [hv1]
      omega
    obtain ⟨e, -, hce⟩ := exists_chordS' hP hC hs hbad (hd_mem _ hg1) (hd_t _ hg1)
      (hexc _ hg1)
    have hvL : ((finRotate (k + n + 1) ^ L) a).val = a.val + L :=
      finRotate_pow_val_of_lt a (by omega)
    have hgL : 1 ≤ ((finRotate (k + n + 1) ^ L) a).val ∧
        ((finRotate (k + n + 1) ^ L) a).val < k := by
      rw [hvL]
      omega
    have hq : ∀ i < L, ¬ D.IsZDart (tLetters S) (gC ((finRotate (k + n + 1) ^ i) a)) := by
      intro i hi
      have hvi : ((finRotate (k + n + 1) ^ i) a).val = a.val + i :=
        finRotate_pow_val_of_lt a (by omega)
      rw [hgC, pathBigonDart_of_lt ((finRotate (k + n + 1) ^ i) a) (by omega),
        hgfv (((finRotate (k + n + 1) ^ i) a).val) (by omega)]
      exact not_isZDart_a_t (hA.1.isZ _)
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordS.inside hC hdall (by omega : 1 ≤ L) (by omega) hq hch
      (hd_mem _ hgL) (i := 1) one_pos (by omega) (hd_mem _ hg1) hce
    have hGj : G (j - 1) := by
      refine ⟨(finRotate (k + n + 1) ^ 1) a, hg1.1, by rw [hv1]; omega, ?_⟩
      have he : (finRotate (k + n + 1) ^ (j - 1)) ((finRotate (k + n + 1) ^ 1) a) =
          (finRotate (k + n + 1) ^ j) a := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **A θ-annulus and an a-band cross at most once** (W25 Lemma 8.3(b), W20 Lemma 8.1(2), for
θ-bands that close up): in a dipole-free diagram over a presentation with `IsSPres S P`, a
θ-annulus and any a-band have at most one common cell. -/
theorem IsSPres.tAnnulus_aBand_cross_at_most_once (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTann : D.IsAnnulus (tLetters S) M cT yT)
    {a : Y} {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' := by
  by_contra hne
  have hjne : j ≠ j' := by
    rintro rfl
    exact hne (hTann.1.injective (h.trans h'.symm))
  have hM := hTann.2.1
  classical
  let Sx : ℕ → Prop := fun n => ∃ b, ∃ (hb : b + n + 1 < m₂),
    (∃ q, cell₂ ⟨b, by omega⟩ = cT q) ∧ ∃ q, cell₂ ⟨b + n + 1, hb⟩ = cT q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · exact ⟨j'.val - j.val - 1, j.val, by omega, ⟨_, h.symm⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j.val + (j'.val - j.val - 1) + 1 = j'.val; omega))).trans h'.symm⟩⟩
    · exact ⟨j.val - j'.val - 1, j'.val, by omega, ⟨_, h'.symm⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j'.val + (j.val - j'.val - 1) + 1 = j.val; omega))).trans h.symm⟩⟩
  obtain ⟨b, hb, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := Nat.find_spec hS
  set n := Nat.find hS with hn
  have hmin : ∀ t (_ : 0 < t) (_ : t < n + 1) q, cell₂ ⟨b + t, by omega⟩ ≠ cT q := by
    intro t ht0 htn q hq
    have : Sx (t - 1) := ⟨b, by omega, ⟨qa, hqa⟩, ⟨q, (congrArg cell₂ (Fin.ext (by show b + (t - 1) + 1 = b + t; omega))).trans hq⟩⟩
    have := Nat.find_min' hS this
    omega
  have hqne : qa ≠ qb := by
    intro hq
    rw [hq, ← hqb] at hqa
    have := congrArg Fin.val (hB₂.1.injective hqa)
    simp only at this
    omega
  -- rotate the annulus so that `qa` becomes `0`
  obtain ⟨d, hdM, hd0, hdq⟩ : ∃ d, d < M ∧ 0 < d ∧ (d + qa.val) % M = qb.val := by
    have hv : qa.val ≠ qb.val := Fin.val_ne_of_ne hqne
    have hqb' := qb.isLt
    rcases Nat.lt_or_ge qa.val qb.val with h | h
    · exact ⟨qb.val - qa.val, by omega, by omega, by
        rw [show qb.val - qa.val + qa.val = qb.val by omega, Nat.mod_eq_of_lt hqb']⟩
    · exact ⟨qb.val + M - qa.val, by omega, by omega, by
        rw [show qb.val + M - qa.val + qa.val = qb.val + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hqb']⟩
  have hR := hTann.rotate qa.val
  refine hP.no_crossBigonA_ann hD hR (n := d - 1) (by omega) hB₂ (j₀ := b) (k := n + 1)
    (by omega) (by omega) ?_ ?_ ?_
  · exact hqa.trans (congrArg cT (Fin.ext (by simp [Nat.mod_eq_of_lt qa.isLt])))
  · refine ((congrArg cell₂ (Fin.ext rfl)).trans hqb).trans (congrArg cT (Fin.ext ?_))
    show qb.val = (0 + (d - 1) + 1 + qa.val) % M
    rw [show 0 + (d - 1) + 1 = d by omega, hdq]
  · intro i hi0 hik q hq
    exact hmin i hi0 hik _ hq


/-! ### Any θ-band -/

/-- **A θ-band and a q-band cross at most once** (W25 Lemma 8.3(a), W20 Lemma 8.1(1)): in a
dipole-free diagram over a presentation with `IsSPres S P`, any θ-band and any q-band have at most
one common cell. Neither band needs to end on the contour: the q-band may end on a hub or a disk,
and the θ-band is a segment of a θ-band running from the contour to the contour or of a
θ-annulus (`IsBand.exists_maximal_or_annulus`). -/
theorem IsSPres.anyTBand_qBand_cross_at_most_once (hP : IsSPres S P) (hD : D.DipoleFree)
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' := by
  obtain ⟨N, cell, y, off, hoff, hMA, hc⟩ := IsBand.exists_maximal_or_annulus (Z := tLetters S) hT
  have key : (⟨off + i.val, by omega⟩ : Fin N) = ⟨off + i'.val, by omega⟩ := by
    rcases hMA with hM | hA
    · obtain ⟨h0, hl⟩ := hM.ends_on_contour hP.forall_isBandCell_t
      exact hP.tBand_qBand_cross_at_most_once' hD hM.1 h0 hl hB₂ ((hc i).symm.trans h)
        ((hc i').symm.trans h')
    · exact hP.tAnnulus_qBand_cross_at_most_once hD hA hB₂ ((hc i).symm.trans h)
        ((hc i').symm.trans h')
  exact Fin.ext (by have := congrArg Fin.val key; simp only at this; omega)

/-- **A θ-band and an a-band cross at most once** (W25 Lemma 8.3(b), W20 Lemma 8.1(2)): in a
dipole-free diagram over a presentation with `IsSPres S P`, any θ-band and any a-band have at most
one common cell. -/
theorem IsSPres.anyTBand_aBand_cross_at_most_once (hP : IsSPres S P) (hD : D.DipoleFree) {a : Y}
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' := by
  obtain ⟨N, cell, y, off, hoff, hMA, hc⟩ := IsBand.exists_maximal_or_annulus (Z := tLetters S) hT
  have key : (⟨off + i.val, by omega⟩ : Fin N) = ⟨off + i'.val, by omega⟩ := by
    rcases hMA with hM | hA
    · obtain ⟨h0, hl⟩ := hM.ends_on_contour hP.forall_isBandCell_t
      exact hP.tBand_aBand_cross_at_most_once hD hM.1 h0 hl hB₂ ((hc i).symm.trans h)
        ((hc i').symm.trans h')
    · exact hP.tAnnulus_aBand_cross_at_most_once hD hA hB₂ ((hc i).symm.trans h)
        ((hc i').symm.trans h')
  exact Fin.ext (by have := congrArg Fin.val key; simp only at this; omega)

/-- **Lemma 8.3(a) of W25 over `M_Ω(S)`**: any θ-band and any q-band cross at most once. -/
theorem anyTBand_qBand_cross_at_most_once_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w}
    (hD : D.DipoleFree)
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_mΩPres Ω).anyTBand_qBand_cross_at_most_once hD hT hB₂ h h'

/-- **Lemma 8.3(b) of W25 over `M_Ω(S)`**: any θ-band and any a-band cross at most once. -/
theorem anyTBand_aBand_cross_at_most_once_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w}
    (hD : D.DipoleFree) {a : Y}
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_mΩPres Ω).anyTBand_aBand_cross_at_most_once hD hT hB₂ h h'

end SDiagram

section DiskPres

namespace SDiagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : RecSMachine Q Y R} [DecidableEq Y]
  {Ω : Set (FreeGroup Y)} {Dw : Set (SMachineEmulation.Word Q Y)} {w : Word S.Gen}

/-- **Lemma 8.3(a) of W25** (W20 Lemma 8.1(1)) over the disk presentation of `G_Ω(S)`: any
θ-band and any q-band cross at most once. -/
theorem anyTBand_qBand_cross_at_most_once_gΩDisk {D : Diagram (gΩDiskPres S Ω Dw) w}
    (hD : D.DipoleFree)
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gΩDiskPres S Ω Dw).anyTBand_qBand_cross_at_most_once hD hT hB₂ h h'

/-- **Lemma 8.3(b) of W25** (W20 Lemma 8.1(2)) over the disk presentation of `G_Ω(S)`: any
θ-band and any a-band cross at most once. -/
theorem anyTBand_aBand_cross_at_most_once_gΩDisk {D : Diagram (gΩDiskPres S Ω Dw) w}
    (hD : D.DipoleFree) {a : Y}
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gΩDiskPres S Ω Dw).anyTBand_aBand_cross_at_most_once hD hT hB₂ h h'

/-- **Lemma 8.3(a) of W25** over the disk presentation of `G(S)`. -/
theorem anyTBand_qBand_cross_at_most_once_gDisk {D : Diagram (gDiskPres S Dw) w}
    (hD : D.DipoleFree)
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gDiskPres S Dw).anyTBand_qBand_cross_at_most_once hD hT hB₂ h h'

/-- **Lemma 8.3(b) of W25** over the disk presentation of `G(S)`. -/
theorem anyTBand_aBand_cross_at_most_once_gDisk {D : Diagram (gDiskPres S Dw) w}
    (hD : D.DipoleFree) {a : Y}
    {L : ℕ} {cT : Fin L → D.Cell} {yT : Fin (L + 1) → D.Dart} (hT : IsTBand D L cT yT)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin L} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gDiskPres S Dw).anyTBand_aBand_cross_at_most_once hD hT hB₂ h h'

end SDiagram

end DiskPres

end

end BurnsideDehn
