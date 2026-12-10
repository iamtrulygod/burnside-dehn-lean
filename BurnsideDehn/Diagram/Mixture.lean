/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib

/-!
# Necklaces and mixtures

Necklaces and their `J`-mixtures, from W25 §8.3 and W20 §7.3 (W25 is Wagner, arXiv:2509.17841,
W20 is Wagner, arXiv:2010.05381); the papers take them from Ol'shanskii and Sapir, *Groups with
undecidable word problem and almost quadratic Dehn function* (J. Topology 5 (2012); W25 ref. [20],
W20 ref. [22]).

A necklace is a circle carrying finitely many beads, each white or black. Here it is the list of
the colours of the beads read counterclockwise, up to cyclic permutation (`Necklace`, a
`Cycle Bead`). For a list, the beads are indexed by their positions, and the counterclockwise arc
from position `i` to position `k` consists of the positions after `i`, continuing at the start of
the list after its end, up to `k` (`arcBeads`, the beads strictly between). `P_j` is the set of
ordered pairs `(o₁, o₂)` of distinct white beads such that the counterclockwise arc from `o₁` to
`o₂` contains at least `j` black beads (`pairsP`, as pairs of positions); its size does not depend
on where the list starts (`card_pairsP_rotate`), which gives `#P_j` of a necklace (`numP`). The
`J`-mixture is `μ_J(O) = ∑_{j=1}^{J} #P_j` (`mixture`). Equivalently it is the sum, over the
ordered pairs of distinct white beads, of `min(J, number of black beads on the arc)`
(`mixture_coe`).

## Main results

**W25 Lemma 8.5** (W20 Lemma 7.3; Lemma 6.1 of Ol'shanskii–Sapir, op. cit.), for a necklace `O`
with `x` white beads:

* (1) `mixture_le`: `μ_J(O) ≤ J (x² - x)`.
* (2) `numP_remove_white`, `mixture_remove_white`: if `O'` is obtained from `O` by removing one
  white bead, then `#P_j - 2x < #P'_j ≤ #P_j` for every `j`, and
  `μ_J(O) - 2Jx < μ_J(O') ≤ μ_J(O)` (the strict inequality for `J ≥ 1`).
* (3) `numP_remove_black`, `mixture_remove_black`: if `O'` is obtained from `O` by removing one
  black bead, then `#P'_j ≤ #P_j` for every `j`, and `μ_J(O') ≤ μ_J(O)`.
* (4) `mixture_remove_black_middle`: if `v₁, v₂, v₃` are black beads, in this counterclockwise
  order, such that the arc from `v₁` to `v₃` contains at most `J` black beads (not counting `v₁` and
  `v₃`), and `y₁`, `y₂` are the numbers of white beads on the arcs from `v₁` to `v₂` and from
  `v₂` to `v₃`, then removing `v₂` gives `μ_J(O') ≤ μ_J(O) - y₁ y₂`.

A removal is stated by writing the necklace as the cyclic list starting at the removed bead (every
bead of a necklace can be brought to the front by a cyclic permutation), and (4) by writing it as
`v₁ A v₂ B v₃ C`.

We also show that the mixture does not depend on the direction in which the circle is read
(`mixture_reverse`), so the orientation of a contour does not matter when the necklace of a diagram
is formed.
-/

namespace BurnsideDehn

/-- The colour of a bead of a necklace. -/
inductive Bead
  | white
  | black
  deriving DecidableEq

/-- A necklace (W25 §8.3, W20 §7.3): a circle carrying finitely many white and black beads, given
by the list of the colours of its beads read counterclockwise, up to cyclic permutation. -/
abbrev Necklace : Type := Cycle Bead

namespace Necklace

open Finset

/-! ### Necklaces given by lists -/

section Lists

variable (l : List Bead)

/-- The beads strictly between the positions `i` and `k` of `l`, read counterclockwise from `i` to
`k`: from position `i + 1` on, continuing at the start of the list after its end. -/
def arcBeads (i k : ℕ) : List Bead :=
  if i < k then (l.drop (i + 1)).take (k - i - 1) else l.drop (i + 1) ++ l.take k

/-- `i` and `k` are the positions of two distinct white beads of `l`. -/
def IsWhitePair (i k : ℕ) : Prop := i ≠ k ∧ l[i]? = some Bead.white ∧ l[k]? = some Bead.white

instance (i k : ℕ) : Decidable (IsWhitePair l i k) := by
  unfold IsWhitePair
  infer_instance

/-- The set `P_j` (W25 §8.3): the ordered pairs `(o₁, o₂)` of distinct white beads such that the
counterclockwise arc from `o₁` to `o₂` contains at least `j` black beads, as pairs of positions. -/
def pairsP (j : ℕ) : Finset (ℕ × ℕ) :=
  (range l.length ×ˢ range l.length).filter fun p =>
    IsWhitePair l p.1 p.2 ∧ j ≤ (arcBeads l p.1 p.2).count Bead.black

/-- The contribution of the pair of positions `(i, k)` to `pairSum l g`. -/
def pairTerm (g : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if IsWhitePair l i k then g ((arcBeads l i k).count Bead.black) else 0

/-- The sum, over the ordered pairs of distinct white beads, of `g` of the number of black beads on
the counterclockwise arc from the first to the second. -/
def pairSum (g : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range l.length, ∑ k ∈ range l.length, pairTerm l g i k

theorem card_pairsP (j : ℕ) :
    (pairsP l j).card = pairSum l (fun b => if j ≤ b then 1 else 0) := by
  rw [pairsP, card_filter, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  by_cases h : IsWhitePair l i k <;> simp [pairTerm, h]

theorem sum_pairSum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℕ) :
    ∑ j ∈ s, pairSum l (g j) = pairSum l (fun b => ∑ j ∈ s, g j b) := by
  simp only [pairSum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : IsWhitePair l i k <;> simp [pairTerm, h]

lemma sum_Icc_ite_le (J b : ℕ) : ∑ j ∈ Icc 1 J, (if j ≤ b then 1 else 0) = min J b := by
  rw [← card_filter]
  have : (Icc 1 J).filter (fun j => j ≤ b) = Icc 1 (min J b) := by
    ext j
    simp only [mem_filter, mem_Icc, le_min_iff]
    omega
  rw [this, Nat.card_Icc]
  omega

/-- The number of beads of a colour, counted by positions. -/
lemma sum_ite_getElem?_eq_count (c : Bead) (l : List Bead) :
    ∑ i ∈ range l.length, (if l[i]? = some c then 1 else 0) = l.count c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, ih,
      List.count_cons, beq_iff_eq]

lemma card_filter_getElem?_eq_count (c : Bead) (l : List Bead) :
    ((range l.length).filter fun i => l[i]? = some c).card = l.count c := by
  rw [card_filter]
  exact sum_ite_getElem?_eq_count c l

/-! #### Adding a bead at either end -/

variable {l}

/-- The beads between two positions after adding a bead `b` at the front: the bead `b` is on the
arc exactly when the arc passes the end of the list. -/
theorem count_arcBeads_cons (c b : Bead) (L : List Bead) (s t : ℕ) :
    (arcBeads (b :: L) (s + 1) (t + 1)).count c =
      (arcBeads L s t).count c + if t ≤ s ∧ b = c then 1 else 0 := by
  unfold arcBeads
  by_cases h : s < t
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega)]
    simp only [List.drop_succ_cons, Nat.add_sub_add_right, add_zero]
  · have hts : t ≤ s := by omega
    rw [ite_eq_right (by omega), ite_eq_right h]
    simp only [List.drop_succ_cons, List.take_succ_cons, List.count_append, List.count_cons,
      beq_iff_eq]
    by_cases hb : b = c <;> simp [hb, hts]
    omega

theorem arcBeads_snoc (b : Bead) {L : List Bead} {s t : ℕ} (hs : s < L.length)
    (ht : t < L.length) :
    arcBeads (L ++ [b]) s t = arcBeads (b :: L) (s + 1) (t + 1) := by
  unfold arcBeads
  by_cases h : s < t
  · rw [ite_eq_left h, ite_eq_left (by omega), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    simp
  · rw [ite_eq_right h, ite_eq_right (by omega), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
    simp

theorem arcBeads_snoc_last (b : Bead) {L : List Bead} {s : ℕ} (hs : s < L.length) :
    arcBeads (L ++ [b]) s L.length = arcBeads (b :: L) (s + 1) 0 := by
  unfold arcBeads
  rw [ite_eq_left hs, ite_eq_right (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
  simp

theorem arcBeads_last_snoc (b : Bead) {L : List Bead} {t : ℕ} (ht : t < L.length) :
    arcBeads (L ++ [b]) L.length t = arcBeads (b :: L) 0 (t + 1) := by
  unfold arcBeads
  rw [ite_eq_right (by omega), ite_eq_left (by omega), List.take_append_of_le_length ht.le]
  simp

/-- Moving the first bead to the end does not change the pair sums. -/
theorem pairSum_snoc (g : ℕ → ℕ) (b : Bead) (L : List Bead) :
    pairSum (L ++ [b]) g = pairSum (b :: L) g := by
  have e1 : ∀ i ∈ range L.length, ∀ k ∈ range L.length,
      pairTerm (L ++ [b]) g i k = pairTerm (b :: L) g (i + 1) (k + 1) := by
    intro i hi k hk
    rw [mem_range] at hi hk
    simp only [pairTerm, IsWhitePair, arcBeads_snoc b hi hk, List.getElem?_append_left hi,
      List.getElem?_append_left hk, List.getElem?_cons_succ, ne_eq, Nat.add_right_cancel_iff]
  have e2 : ∀ i ∈ range L.length,
      pairTerm (L ++ [b]) g i L.length = pairTerm (b :: L) g (i + 1) 0 := by
    intro i hi
    rw [mem_range] at hi
    have hne : i ≠ L.length := by omega
    simp only [pairTerm, IsWhitePair, arcBeads_snoc_last b hi, List.getElem?_append_left hi,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_concat_length, ne_eq, hne,
      Nat.add_one_ne_zero, not_false_eq_true, true_and]
  have e3 : ∀ k ∈ range L.length,
      pairTerm (L ++ [b]) g L.length k = pairTerm (b :: L) g 0 (k + 1) := by
    intro k hk
    rw [mem_range] at hk
    have hne : L.length ≠ k := by omega
    have hne' : (0 : ℕ) ≠ k + 1 := by omega
    simp only [pairTerm, IsWhitePair, arcBeads_last_snoc b hk, List.getElem?_append_left hk,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_concat_length, ne_eq, hne,
      hne', not_false_eq_true, true_and]
  have e4 : pairTerm (L ++ [b]) g L.length L.length = pairTerm (b :: L) g 0 0 := by
    simp [pairTerm, IsWhitePair]
  have hL : pairSum (L ++ [b]) g = ∑ i ∈ range L.length,
      (∑ k ∈ range L.length, pairTerm (L ++ [b]) g i k + pairTerm (L ++ [b]) g i L.length) +
      (∑ k ∈ range L.length, pairTerm (L ++ [b]) g L.length k +
        pairTerm (L ++ [b]) g L.length L.length) := by
    rw [pairSum, List.length_append, List.length_singleton, sum_range_succ]
    simp only [sum_range_succ]
  have hR : pairSum (b :: L) g = ∑ i ∈ range L.length,
      (∑ k ∈ range L.length, pairTerm (b :: L) g (i + 1) (k + 1) + pairTerm (b :: L) g (i + 1) 0) +
      (∑ k ∈ range L.length, pairTerm (b :: L) g 0 (k + 1) + pairTerm (b :: L) g 0 0) := by
    rw [pairSum, List.length_cons, sum_range_succ']
    simp only [sum_range_succ']
  rw [hL, hR, e4, sum_congr rfl e3]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [e2 i hi, sum_congr rfl (e1 i hi)]

/-- The pair sums do not depend on where the list starts. -/
theorem pairSum_rotate (g : ℕ → ℕ) (l : List Bead) (k : ℕ) :
    pairSum (l.rotate k) g = pairSum l g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, ← ih]
    generalize l.rotate k = l'
    cases l' with
    | nil => simp
    | cons b L =>
      have : (b :: L).rotate 1 = L ++ [b] := by simp [List.rotate_cons_succ]
      rw [this, pairSum_snoc]

theorem card_pairsP_rotate (l : List Bead) (k j : ℕ) :
    (pairsP (l.rotate k) j).card = (pairsP l j).card := by
  rw [card_pairsP, card_pairsP, pairSum_rotate]

/-! #### Removing the first bead -/

/-- The pair sums of `b :: L`: the pairs of beads of `L`, where `b` lies on the arcs passing the
end of `L`, and, if `b` is white, the pairs containing `b`. -/
theorem pairSum_cons (g : ℕ → ℕ) (b : Bead) (L : List Bead) :
    pairSum (b :: L) g =
      (∑ s ∈ range L.length, ∑ t ∈ range L.length, if IsWhitePair L s t then
        g ((arcBeads L s t).count Bead.black + if t ≤ s ∧ b = Bead.black then 1 else 0) else 0) +
      if b = Bead.white then
        (∑ s ∈ range L.length,
          if L[s]? = some Bead.white then g ((L.drop (s + 1)).count Bead.black) else 0) +
        ∑ t ∈ range L.length,
          if L[t]? = some Bead.white then g ((L.take t).count Bead.black) else 0
      else 0 := by
  have e1 : ∀ s t, pairTerm (b :: L) g (s + 1) (t + 1) = if IsWhitePair L s t then
      g ((arcBeads L s t).count Bead.black + if t ≤ s ∧ b = Bead.black then 1 else 0)
      else 0 := by
    intro s t
    simp only [pairTerm, IsWhitePair, count_arcBeads_cons, List.getElem?_cons_succ, ne_eq,
      Nat.add_right_cancel_iff]
  have e2 : ∀ s, pairTerm (b :: L) g (s + 1) 0 = if b = Bead.white then
      (if L[s]? = some Bead.white then g ((L.drop (s + 1)).count Bead.black) else 0) else 0 := by
    intro s
    by_cases hb : b = Bead.white <;> by_cases hs : L[s]? = some Bead.white <;>
      simp [pairTerm, IsWhitePair, arcBeads, hb, hs]
  have e3 : ∀ t, pairTerm (b :: L) g 0 (t + 1) = if b = Bead.white then
      (if L[t]? = some Bead.white then g ((L.take t).count Bead.black) else 0) else 0 := by
    intro t
    by_cases hb : b = Bead.white <;> by_cases ht : L[t]? = some Bead.white <;>
      simp [pairTerm, IsWhitePair, arcBeads, hb, ht]
  have e4 : pairTerm (b :: L) g 0 0 = 0 := by simp [pairTerm, IsWhitePair]
  rw [pairSum, List.length_cons, sum_range_succ']
  simp only [sum_range_succ', e1, e2, e3, e4, add_zero, sum_add_distrib]
  by_cases hb : b = Bead.white
  · simp only [hb, ite_true]
    ring
  · simp only [hb, ite_false, sum_const_zero, add_zero]

theorem pairSum_white_cons (g : ℕ → ℕ) (L : List Bead) :
    pairSum (Bead.white :: L) g = pairSum L g +
      ((∑ s ∈ range L.length,
          if L[s]? = some Bead.white then g ((L.drop (s + 1)).count Bead.black) else 0) +
        ∑ t ∈ range L.length,
          if L[t]? = some Bead.white then g ((L.take t).count Bead.black) else 0) := by
  rw [pairSum_cons]
  simp [pairSum, pairTerm]

theorem pairSum_black_cons (g : ℕ → ℕ) (L : List Bead) :
    pairSum (Bead.black :: L) g =
      ∑ s ∈ range L.length, ∑ t ∈ range L.length, if IsWhitePair L s t then
        g ((arcBeads L s t).count Bead.black + if t ≤ s then 1 else 0) else 0 := by
  rw [pairSum_cons]
  simp

lemma sum_white_le (g : ℕ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) (L : List Bead) (f : ℕ → ℕ) :
    ∑ s ∈ range L.length, (if L[s]? = some Bead.white then g (f s) else 0) ≤
      G * L.count Bead.white := by
  rw [← sum_ite_getElem?_eq_count, mul_sum]
  refine sum_le_sum fun s _ => ?_
  split_ifs <;> simp [hg]

/-- Removing a white bead from the front: `pairSum` decreases by at most `2 G (x - 1)` for `g ≤ G`. -/
theorem pairSum_white_cons_le (g : ℕ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) (L : List Bead) :
    pairSum L g ≤ pairSum (Bead.white :: L) g ∧
      pairSum (Bead.white :: L) g ≤ pairSum L g + 2 * G * L.count Bead.white := by
  rw [pairSum_white_cons]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have h1 := sum_white_le g hg L fun s => (L.drop (s + 1)).count Bead.black
  have h2 := sum_white_le g hg L fun t => (L.take t).count Bead.black
  nlinarith

/-- Removing a black bead from the front does not increase `pairSum` for monotone `g`. -/
theorem pairSum_le_black_cons {g : ℕ → ℕ} (hg : Monotone g) (L : List Bead) :
    pairSum L g ≤ pairSum (Bead.black :: L) g := by
  rw [pairSum_black_cons, pairSum]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  simp only [pairTerm]
  by_cases h : IsWhitePair L s t
  · rw [ite_eq_left h, ite_eq_left h]
    exact hg (Nat.le_add_right _ _)
  · rw [ite_eq_right h, ite_eq_right h]

end Lists

/-! ### Necklaces -/

/-- The number `#P_j` of ordered pairs `(o₁, o₂)` of distinct white beads of a necklace such that
the counterclockwise arc from `o₁` to `o₂` contains at least `j` black beads (W25 §8.3). -/
def numP (O : Necklace) (j : ℕ) : ℕ :=
  Quot.liftOn O (fun l => (pairsP l j).card) fun l l' (h : l ~r l') => by
    obtain ⟨k, rfl⟩ := h
    exact (card_pairsP_rotate l k j).symm

/-- The `J`-mixture `μ_J(O) = ∑_{j=1}^{J} #P_j` of a necklace (W25 §8.3, W20 §7.3). -/
def mixture (J : ℕ) (O : Necklace) : ℕ := ∑ j ∈ Icc 1 J, O.numP j

/-- The number of white beads of a necklace. -/
def whites (O : Necklace) : ℕ :=
  Quot.liftOn O (List.count Bead.white) fun _ _ (h : _ ~r _) => h.perm.count_eq _

/-- The number of black beads of a necklace. -/
def blacks (O : Necklace) : ℕ :=
  Quot.liftOn O (List.count Bead.black) fun _ _ (h : _ ~r _) => h.perm.count_eq _

@[simp] lemma numP_coe (l : List Bead) (j : ℕ) : numP (l : Necklace) j = (pairsP l j).card := rfl

@[simp] lemma whites_coe (l : List Bead) : whites (l : Necklace) = l.count Bead.white := rfl

@[simp] lemma blacks_coe (l : List Bead) : blacks (l : Necklace) = l.count Bead.black := rfl

/-- The `J`-mixture of the necklace of a list: the sum, over the ordered pairs of distinct white
beads, of the minimum of `J` and the number of black beads on the counterclockwise arc from the
first to the second. -/
theorem mixture_coe (J : ℕ) (l : List Bead) :
    mixture J (l : Necklace) = pairSum l (fun b => min J b) := by
  simp only [mixture, numP_coe, card_pairsP, sum_pairSum, sum_Icc_ite_le]

/-- **W25 Lemma 8.5 (1)** (W20 Lemma 7.3 (a); Ol'shanskii–Sapir 2012, Lemma 6.1): a necklace with
`x` white beads has `μ_J(O) ≤ J (x² - x)`. -/
theorem mixture_le (J : ℕ) (O : Necklace) : O.mixture J ≤ J * (O.whites ^ 2 - O.whites) := by
  induction O using Quot.ind with
  | mk l =>
  change mixture J (l : Necklace) ≤ J * (whites (l : Necklace) ^ 2 - whites (l : Necklace))
  set W := (range l.length).filter fun i => l[i]? = some Bead.white
  have hW : W.card = l.count Bead.white := card_filter_getElem?_eq_count _ l
  have hP : ∀ j, (pairsP l j).card ≤ l.count Bead.white ^ 2 - l.count Bead.white := by
    intro j
    rw [← hW, sq, ← offDiag_card]
    refine card_le_card ?_
    intro p hp
    rw [pairsP, mem_filter, mem_product, mem_range, mem_range] at hp
    simp only [IsWhitePair] at hp
    simp only [W, mem_offDiag, mem_filter, mem_range]
    exact ⟨⟨hp.1.1, hp.2.1.2.1⟩, ⟨hp.1.2, hp.2.1.2.2⟩, hp.2.1.1⟩
  calc mixture J (l : Necklace) = ∑ j ∈ Icc 1 J, (pairsP l j).card := rfl
    _ ≤ ∑ _j ∈ Icc 1 J, (l.count Bead.white ^ 2 - l.count Bead.white) := sum_le_sum fun j _ => hP j
    _ = J * (whites (l : Necklace) ^ 2 - whites (l : Necklace)) := by simp

/-- **W25 Lemma 8.5 (2)** (W20 Lemma 7.3 (b); Ol'shanskii–Sapir 2012, Lemma 6.1), for `#P_j`: if
`O'` is obtained from a necklace `O` with `x` white beads by removing one white bead, then
`#P_j - 2x < #P'_j ≤ #P_j`. The necklace `O` is written starting at the removed bead. -/
theorem numP_remove_white (L : List Bead) (j : ℕ) :
    numP (Bead.white :: L : List Bead) j < numP (L : Necklace) j +
        2 * whites (Bead.white :: L : List Bead) ∧
      numP (L : Necklace) j ≤ numP (Bead.white :: L : List Bead) j := by
  simp only [numP_coe, whites_coe, card_pairsP, List.count_cons_self]
  obtain ⟨h1, h2⟩ := pairSum_white_cons_le (fun b => if j ≤ b then 1 else 0) (G := 1)
    (fun b => by split_ifs <;> simp) L
  exact ⟨by omega, h1⟩

/-- **W25 Lemma 8.5 (2)** for the mixture: removing a white bead from a necklace with `x` white
beads gives `μ_J(O) - 2Jx < μ_J(O') ≤ μ_J(O)`, for `J ≥ 1` (for `J = 0` both mixtures are `0`
and only the second inequality holds). -/
theorem mixture_remove_white {J : ℕ} (hJ : 1 ≤ J) (L : List Bead) :
    mixture J (Bead.white :: L : List Bead) < mixture J (L : Necklace) +
        2 * J * whites (Bead.white :: L : List Bead) ∧
      mixture J (L : Necklace) ≤ mixture J (Bead.white :: L : List Bead) := by
  have hne : (Icc 1 J).Nonempty := ⟨1, by simp [hJ]⟩
  refine ⟨?_, sum_le_sum fun j _ => (numP_remove_white L j).2⟩
  calc mixture J (Bead.white :: L : List Bead)
      < ∑ j ∈ Icc 1 J, (numP (L : Necklace) j + 2 * whites (Bead.white :: L : List Bead)) :=
        sum_lt_sum_of_nonempty hne fun j _ => (numP_remove_white L j).1
    _ = mixture J (L : Necklace) + 2 * J * whites (Bead.white :: L : List Bead) := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mixture]
        ring

/-- **W25 Lemma 8.5 (3)** (W20 Lemma 7.3 (c); Ol'shanskii–Sapir 2012, Lemma 6.1), for `#P_j`:
removing one black bead does not increase `#P_j`. The necklace is written starting at the removed
bead. -/
theorem numP_remove_black (L : List Bead) (j : ℕ) :
    numP (L : Necklace) j ≤ numP (Bead.black :: L : List Bead) j := by
  simp only [numP_coe, card_pairsP]
  refine pairSum_le_black_cons (fun a b hab => ?_) L
  split_ifs <;> omega

/-- **W25 Lemma 8.5 (3)** for the mixture: removing one black bead gives `μ_J(O') ≤ μ_J(O)`. -/
theorem mixture_remove_black (J : ℕ) (L : List Bead) :
    mixture J (L : Necklace) ≤ mixture J (Bead.black :: L : List Bead) :=
  sum_le_sum fun j _ => numP_remove_black L j

lemma count_arcBeads_le_of_lt {B M A : List Bead} {s t : ℕ} (hs : (B ++ M).length ≤ s)
    (ht : t < B.length) :
    (arcBeads (B ++ M ++ A) s t).count Bead.black ≤
      A.count Bead.black + B.count Bead.black := by
  have hBM : B.length ≤ (B ++ M).length := by simp
  unfold arcBeads
  rw [ite_eq_right (by omega), List.count_append]
  have h1 : ((B ++ M ++ A).drop (s + 1)).count Bead.black ≤ A.count Bead.black := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    exact (List.drop_sublist _ _).count_le _
  have h2 : ((B ++ M ++ A).take t).count Bead.black ≤ B.count Bead.black := by
    rw [List.append_assoc, List.take_append_of_le_length ht.le]
    exact (List.take_sublist _ _).count_le _
  omega

/-- Removing the black bead at the front of `v₂ B M A`: every pair of a white bead of `A` and a
white bead of `B` loses one black bead on its arc, which passes `v₂` and has fewer than `J` black
beads. -/
theorem pairSum_black_middle {J : ℕ} (B M A : List Bead)
    (hJ : A.count Bead.black + 1 + B.count Bead.black ≤ J) :
    pairSum (B ++ M ++ A) (fun b => min J b) + A.count Bead.white * B.count Bead.white ≤
      pairSum (Bead.black :: (B ++ M ++ A)) (fun b => min J b) := by
  rw [pairSum_black_cons]
  have hBM : B.length ≤ (B ++ M).length := by simp
  have hlen : (B ++ M ++ A).length = (B ++ M).length + A.length := List.length_append
  have hlen' : (B ++ M ++ A).length = B.length + (M.length + A.length) := by
    simp
  -- the white beads of `A` and of `B`, by their positions in `B ++ M ++ A`
  have hfA : ∑ s ∈ range (B ++ M ++ A).length,
      (if (B ++ M).length ≤ s ∧ (B ++ M ++ A)[s]? = some Bead.white then 1 else 0) =
        A.count Bead.white := by
    rw [hlen, sum_range_add, ← sum_ite_getElem?_eq_count]
    have h0 : ∑ s ∈ range (B ++ M).length,
        (if (B ++ M).length ≤ s ∧ (B ++ M ++ A)[s]? = some Bead.white then 1 else 0) = 0 :=
      sum_eq_zero fun s hs => by
        rw [mem_range] at hs
        exact ite_eq_right fun h => absurd h.1 (by omega)
    rw [h0, zero_add]
    refine sum_congr rfl fun a _ => ?_
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp
  have hfB : ∑ t ∈ range (B ++ M ++ A).length,
      (if t < B.length ∧ (B ++ M ++ A)[t]? = some Bead.white then 1 else 0) =
        B.count Bead.white := by
    rw [hlen', sum_range_add, ← sum_ite_getElem?_eq_count]
    have h0 : ∑ a ∈ range (M.length + A.length),
        (if B.length + a < B.length ∧ (B ++ M ++ A)[B.length + a]? = some Bead.white then 1
          else 0) = 0 :=
      sum_eq_zero fun a _ => ite_eq_right fun h => absurd h.1 (by omega)
    rw [h0, add_zero]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [List.append_assoc, List.getElem?_append_left ht]
    simp [ht]
  -- termwise comparison
  have mono : ∀ s t, pairTerm (B ++ M ++ A) (fun b => min J b) s t ≤
      if IsWhitePair (B ++ M ++ A) s t then
        min J ((arcBeads (B ++ M ++ A) s t).count Bead.black + if t ≤ s then 1 else 0)
      else 0 := by
    intro s t
    rw [pairTerm]
    by_cases hW : IsWhitePair (B ++ M ++ A) s t
    · rw [ite_eq_left hW, ite_eq_left hW]
      exact min_le_min_left _ (Nat.le_add_right _ _)
    · rw [ite_eq_right hW, ite_eq_right hW]
  have key : ∀ s ∈ range (B ++ M ++ A).length, ∀ t ∈ range (B ++ M ++ A).length,
      pairTerm (B ++ M ++ A) (fun b => min J b) s t +
          (if (B ++ M).length ≤ s ∧ (B ++ M ++ A)[s]? = some Bead.white then 1 else 0) *
            (if t < B.length ∧ (B ++ M ++ A)[t]? = some Bead.white then 1 else 0) ≤
        if IsWhitePair (B ++ M ++ A) s t then
          min J ((arcBeads (B ++ M ++ A) s t).count Bead.black + if t ≤ s then 1 else 0)
        else 0 := by
    intro s _ t _
    by_cases hA : (B ++ M).length ≤ s ∧ (B ++ M ++ A)[s]? = some Bead.white
    · by_cases hB : t < B.length ∧ (B ++ M ++ A)[t]? = some Bead.white
      · have hW : IsWhitePair (B ++ M ++ A) s t := ⟨by omega, hA.2, hB.2⟩
        have hc := count_arcBeads_le_of_lt (A := A) hA.1 hB.1
        rw [pairTerm, ite_eq_left hW, ite_eq_left hW, ite_eq_left hA, ite_eq_left hB,
          ite_eq_left (by omega : t ≤ s), min_eq_right (by omega), min_eq_right (by omega)]
      · rw [ite_eq_right hB, mul_zero, add_zero]
        exact mono s t
    · rw [ite_eq_right hA, zero_mul, add_zero]
      exact mono s t
  calc pairSum (B ++ M ++ A) (fun b => min J b) + A.count Bead.white * B.count Bead.white
      = ∑ s ∈ range (B ++ M ++ A).length, ∑ t ∈ range (B ++ M ++ A).length,
          (pairTerm (B ++ M ++ A) (fun b => min J b) s t +
            (if (B ++ M).length ≤ s ∧ (B ++ M ++ A)[s]? = some Bead.white then 1 else 0) *
              (if t < B.length ∧ (B ++ M ++ A)[t]? = some Bead.white then 1 else 0)) := by
        rw [← hfA, ← hfB, sum_mul_sum, pairSum, ← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_add_distrib]
    _ ≤ _ := sum_le_sum fun s hs => sum_le_sum fun t ht => key s hs t ht

/-- **W25 Lemma 8.5 (4)** (W20 Lemma 7.3 (d); Ol'shanskii–Sapir 2012, Lemma 6.1): let `v₁, v₂, v₃`
be black beads, in this counterclockwise order, such that the counterclockwise arc from `v₁` to
`v₃` contains at most `J` black beads (not counting `v₁` and `v₃`), and let `y₁`, `y₂` be the
numbers of white beads on the arcs from `v₁` to `v₂` and from `v₂` to `v₃`. If `O'` is obtained
from `O` by removing `v₂`, then `μ_J(O') ≤ μ_J(O) - y₁ y₂`. The necklace is written
`v₁ A v₂ B v₃ C`, so the two arcs are `A` and `B`, and `y₁`, `y₂` are the numbers of white beads
of `A` and of `B`. -/
theorem mixture_remove_black_middle {J : ℕ} (A B C : List Bead)
    (hJ : A.count Bead.black + 1 + B.count Bead.black ≤ J) :
    mixture J ((Bead.black :: A) ++ B ++ (Bead.black :: C) : List Bead) +
        A.count Bead.white * B.count Bead.white ≤
      mixture J ((Bead.black :: A) ++ (Bead.black :: B) ++ (Bead.black :: C) : List Bead) := by
  -- bring `v₂` to the front
  have hO : ((Bead.black :: A) ++ (Bead.black :: B) ++ (Bead.black :: C) : List Bead) ~r
      Bead.black :: (B ++ (Bead.black :: (C ++ [Bead.black])) ++ A) := by
    have e : ((Bead.black :: B) ++ (Bead.black :: C)) ++ (Bead.black :: A) =
        Bead.black :: (B ++ (Bead.black :: (C ++ [Bead.black])) ++ A) := by simp
    rw [List.append_assoc, ← e]
    exact List.isRotated_append
  have hO' : ((Bead.black :: A) ++ B ++ (Bead.black :: C) : List Bead) ~r
      B ++ (Bead.black :: (C ++ [Bead.black])) ++ A := by
    have e : (B ++ (Bead.black :: C)) ++ (Bead.black :: A) =
        B ++ (Bead.black :: (C ++ [Bead.black])) ++ A := by simp
    rw [List.append_assoc, ← e]
    exact List.isRotated_append
  rw [Cycle.coe_eq_coe.mpr hO, Cycle.coe_eq_coe.mpr hO', mixture_coe, mixture_coe]
  exact pairSum_black_middle _ _ _ hJ

/-- **W25 Lemma 8.5 (4)**, in the form of the paper: `μ_J(O') ≤ μ_J(O) - y₁ y₂`. -/
theorem mixture_remove_black_middle' {J : ℕ} (A B C : List Bead)
    (hJ : A.count Bead.black + 1 + B.count Bead.black ≤ J) :
    (mixture J ((Bead.black :: A) ++ B ++ (Bead.black :: C) : List Bead) : ℤ) ≤
      mixture J ((Bead.black :: A) ++ (Bead.black :: B) ++ (Bead.black :: C) : List Bead) -
        A.count Bead.white * B.count Bead.white := by
  have := mixture_remove_black_middle A B C hJ
  omega

/-! ### Reading a necklace backwards -/

lemma take_drop_congr {α : Type*} (l : List α) {a b c d : ℕ} (h₁ : a = c) (h₂ : b = d) :
    (l.drop b).take a = (l.drop d).take c := by
  subst h₁ h₂
  rfl

/-- Read backwards, the arc from position `i` to position `k` is the reverse of the arc between
the same two beads read forwards, from the bead at `k` to the bead at `i`. -/
theorem arcBeads_reverse {l : List Bead} {i k : ℕ} (hi : i < l.length) (hk : k < l.length) :
    arcBeads l.reverse i k = (arcBeads l (l.length - 1 - k) (l.length - 1 - i)).reverse := by
  unfold arcBeads
  by_cases h : i < k
  · rw [ite_eq_left h, ite_eq_left (by omega : l.length - 1 - k < l.length - 1 - i),
      List.drop_reverse, List.take_reverse, List.length_take, List.drop_take]
    exact congrArg List.reverse (take_drop_congr l (by omega) (by omega))
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ l.length - 1 - k < l.length - 1 - i),
      List.drop_reverse, List.take_reverse, List.reverse_append,
      show l.length - (i + 1) = l.length - 1 - i by omega,
      show l.length - k = l.length - 1 - k + 1 by omega]

theorem pairTerm_reverse (g : ℕ → ℕ) {l : List Bead} {i k : ℕ} (hi : i < l.length)
    (hk : k < l.length) :
    pairTerm l.reverse g i k = pairTerm l g (l.length - 1 - k) (l.length - 1 - i) := by
  by_cases hik : i = k
  · subst hik
    simp [pairTerm, IsWhitePair]
  · have hne : l.length - 1 - k ≠ l.length - 1 - i := by omega
    have hc : (l.reverse[i]? = some Bead.white ∧ l.reverse[k]? = some Bead.white) ↔
        (l[l.length - 1 - k]? = some Bead.white ∧ l[l.length - 1 - i]? = some Bead.white) := by
      rw [List.getElem?_reverse hi, List.getElem?_reverse hk, and_comm]
    unfold pairTerm IsWhitePair
    rw [arcBeads_reverse hi hk, List.count_reverse]
    simp only [ne_eq, hik, hne, not_false_eq_true, true_and, hc]

/-- The pair sums do not depend on the direction in which the circle is read. -/
theorem pairSum_reverse (g : ℕ → ℕ) (l : List Bead) : pairSum l.reverse g = pairSum l g := by
  rw [pairSum, pairSum, List.length_reverse]
  calc ∑ i ∈ range l.length, ∑ k ∈ range l.length, pairTerm l.reverse g i k
      = ∑ i ∈ range l.length, ∑ k ∈ range l.length,
          pairTerm l g (l.length - 1 - k) (l.length - 1 - i) :=
        sum_congr rfl fun i hi => sum_congr rfl fun k hk =>
          pairTerm_reverse g (mem_range.mp hi) (mem_range.mp hk)
    _ = ∑ i ∈ range l.length, ∑ k ∈ range l.length, pairTerm l g k (l.length - 1 - i) :=
        sum_congr rfl fun i _ =>
          sum_range_reflect (fun k => pairTerm l g k (l.length - 1 - i)) l.length
    _ = ∑ i ∈ range l.length, ∑ k ∈ range l.length, pairTerm l g k i :=
        sum_range_reflect (fun i => ∑ k ∈ range l.length, pairTerm l g k i) l.length
    _ = ∑ k ∈ range l.length, ∑ i ∈ range l.length, pairTerm l g k i := sum_comm

/-- `#P_j` does not depend on the direction in which the necklace is read. -/
theorem numP_reverse (O : Necklace) (j : ℕ) : numP O.reverse j = numP O j := by
  induction O using Quot.ind with
  | mk l =>
  change numP (l : Necklace).reverse j = numP (l : Necklace) j
  rw [Cycle.reverse_coe, numP_coe, numP_coe, card_pairsP, card_pairsP, pairSum_reverse]

/-- The mixture does not depend on the direction in which the necklace is read. -/
theorem mixture_reverse (J : ℕ) (O : Necklace) : mixture J O.reverse = mixture J O :=
  sum_congr rfl fun j _ => numP_reverse O j

end Necklace

end BurnsideDehn
