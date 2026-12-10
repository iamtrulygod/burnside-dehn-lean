/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib

/-!
# Revolving and tight bases

W20 (Wagner, arXiv:2010.05381) §5 and §8.5, W25 (Wagner, arXiv:2509.17841) §9.6. A base (a word over
the base letters, with signs) is **revolving** if it starts and ends with the same letter and none of
its proper subwords does; it is **tight** if it has the form `u x v x` where `x v x` is revolving and
no letter of `u` occurs in `x v x`. A comb is tight if (C1) one of its maximal θ-bands has a tight base
read toward the handle and (C2) every maximal θ-band has a tight base or a base without tight prefix.

The papers state: *any tight base has length at most `K₀`, while any base of length at least `K₀` has
a tight prefix*, where `K₀ - 1` is the number of base letters (`K₀ = 22L + 1` in W20). This file proves
these statements over any finite alphabet `α`, with `K₀ = |α| + 1`:

* `exists_tight_prefix`: a word longer than `|α|` has a tight prefix of length at most `|α| + 1`
  without a tight proper prefix (the shortest prefix with a repeated letter);
* `length_le_of_not_tight_proper_prefix`: a word without a tight proper prefix has length at most
  `|α| + 1`.

The first claim is **false as printed** for words in general: `u` may repeat letters, so tight words
can be arbitrarily long (`not_forall_tight_length_le`, over `Bool`: `aⁿ b b`). Whether such words occur
as bases depends on the admissible bases of the machine. The use the papers make of the claim (the
basic width of a tight comb is at most `K₀`, W25 §9.7) is justified by the stronger condition

* (C2') no maximal θ-band has a base with a tight proper prefix,

which implies (C2) (`tightComb_of_noProper`) and bounds every base by `K₀`
(`length_le_of_not_tight_proper_prefix`). The proof of W20 Lemma 8.9 (W25 Lemma 9.21) produces a comb
satisfying (C2'): its last step excludes θ-bands with a tight proper prefix.

Revolving is read with "subword" meaning a subword of length at least `2` (a single letter starts and
ends with itself, so otherwise no word would be revolving).
-/

namespace BurnsideDehn

namespace TightBase

variable {α : Type*}

/-- A **revolving** word `x v x`: no proper subword (of length at least `2`) starts and ends with the
same letter. -/
def IsRevolving (B : List α) : Prop :=
  ∃ x v, B = x :: (v ++ [x]) ∧ ∀ (i j : ℕ) (hi : i < B.length) (hj : j < B.length), i < j →
    B[i] = B[j] → i = 0 ∧ j = B.length - 1

/-- A **tight** word `u x v x`: `x v x` is revolving and no letter of `u` occurs in `x v x`. -/
def IsTight (B : List α) : Prop :=
  ∃ u x v, B = u ++ x :: (v ++ [x]) ∧ IsRevolving (x :: (v ++ [x])) ∧ ∀ y ∈ u, y ∉ x :: (v ++ [x])

/-- `x v x` with `x v` without repetitions is revolving. -/
theorem isRevolving_of_nodup {x : α} {v : List α} (h : (x :: v).Nodup) :
    IsRevolving (x :: (v ++ [x])) := by
  refine ⟨x, v, rfl, fun i j hi hj hij heq => ?_⟩
  have hL : (x :: (v ++ [x])) = (x :: v) ++ [x] := rfl
  have hlen : (x :: (v ++ [x])).length = (x :: v).length + 1 := by simp
  by_cases hjl : j < (x :: v).length
  · exfalso
    have hil : i < (x :: v).length := by omega
    have h1 : (x :: (v ++ [x]))[i] = (x :: v)[i] := by
      simp only [hL]; exact List.getElem_append_left hil
    have h2 : (x :: (v ++ [x]))[j] = (x :: v)[j] := by
      simp only [hL]; exact List.getElem_append_left hjl
    rw [h1, h2] at heq
    have := (List.Nodup.getElem_inj_iff h).mp heq
    omega
  · have hj' : j = (x :: v).length := by omega
    refine ⟨?_, by omega⟩
    by_contra hi0
    have hxv : x ∉ v := (List.nodup_cons.mp h).1
    have hil : i < (x :: v).length := by omega
    have h1 : (x :: (v ++ [x]))[i] = (x :: v)[i] := by
      simp only [hL]; exact List.getElem_append_left hil
    have h2 : (x :: (v ++ [x]))[j] = x := by
      simp only [hL]
      rw [List.getElem_append_right (by omega)]
      simp [hj']
    rw [h1, h2] at heq
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [List.getElem_cons_succ] at heq
    exact hxv (heq ▸ List.getElem_mem _)

/-- A tight word has a repeated letter. -/
theorem IsTight.not_nodup {B : List α} (h : IsTight B) : ¬ B.Nodup := by
  obtain ⟨u, x, v, rfl, -, -⟩ := h
  intro hn
  have h1 := (List.nodup_append.mp hn).2.1
  have h2 : (x :: (v ++ [x])).Nodup := h1
  rw [List.nodup_cons] at h2
  exact h2.1 (by simp)

/-- A word whose letters are distinct has no tight prefix. -/
theorem not_tight_of_prefix_nodup {B B' : List α} (hB : B.Nodup) (h : B' <+: B) : ¬ IsTight B' :=
  fun ht => ht.not_nodup (hB.sublist h.sublist)

variable [Fintype α]

/-- **Any base of length at least `K₀ = |α| + 1` has a tight prefix** (W20 §8.5, W25 §9.6): the
shortest prefix with a repeated letter is tight, has length at most `|α| + 1`, and has no tight proper
prefix. -/
theorem exists_tight_prefix (B : List α) (hB : Fintype.card α < B.length) :
    ∃ B', B' <+: B ∧ IsTight B' ∧ B'.length ≤ Fintype.card α + 1 ∧
      ∀ B'', B'' <+: B' → B'' ≠ B' → ¬ IsTight B'' := by
  classical
  have hex : ∃ n, ¬ (B.take n).Nodup := by
    refine ⟨B.length, fun hn => ?_⟩
    rw [List.take_length] at hn
    have := hn.length_le_card
    omega
  set n := Nat.find hex with hn
  have hspec : ¬ (B.take n).Nodup := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, List.take_zero] at hspec
    exact hspec List.nodup_nil
  have hprev : (B.take (n - 1)).Nodup := by
    by_contra h
    exact Nat.find_min hex (show n - 1 < n by omega) h
  have hnl : n ≤ B.length := by
    by_contra h
    apply hspec
    have : B.take n = B.take B.length := by
      rw [List.take_of_length_le (by omega), List.take_length]
    have hB' : B.take (n - 1) = B := List.take_of_length_le (by omega)
    rw [this, List.take_length]
    rwa [hB'] at hprev
  have htake : B.take n = B.take (n - 1) ++ [B[n - 1]'(by omega)] := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact List.take_succ_eq_append_getElem (by omega)
  set l := B.take (n - 1) with hl
  set b := B[n - 1]'(by omega) with hb
  have hbl : b ∈ l := by
    by_contra hbl
    apply hspec
    rw [htake, List.nodup_append]
    exact ⟨hprev, List.nodup_singleton b, by simpa using fun y hy (hyb : y = b) => hbl (hyb ▸ hy)⟩
  obtain ⟨u, v, huv⟩ := List.append_of_mem hbl
  have hnd : (u ++ b :: v).Nodup := huv ▸ hprev
  have hbv : (b :: v).Nodup := (List.nodup_append.mp hnd).2.1
  refine ⟨B.take n, List.take_prefix _ _, ⟨u, b, v, ?_, isRevolving_of_nodup hbv, ?_⟩, ?_, ?_⟩
  · rw [htake, huv]
    simp
  · intro y hy hy'
    have hdis := (List.nodup_append.mp hnd).2.2
    have hy'' : y ∈ b :: v := by
      simp only [List.mem_cons, List.mem_append] at hy' ⊢
      tauto
    exact hdis y hy y hy'' rfl
  · have := hprev.length_le_card
    rw [List.length_take] at this ⊢
    omega
  · intro B'' h1 h2
    apply not_tight_of_prefix_nodup hprev
    rw [htake] at h1 h2
    obtain ⟨t, ht⟩ := h1
    rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
    · simp at ht
      exact absurd ht h2
    · refine ⟨t', ?_⟩
      have : B'' ++ t' ++ [c] = l ++ [b] := by simpa using ht
      exact (List.append_inj' this rfl).1

/-- A word with no tight prefix has length at most `|α|`. -/
theorem length_le_of_no_tight_prefix {B : List α} (h : ∀ B', B' <+: B → ¬ IsTight B') :
    B.length ≤ Fintype.card α := by
  by_contra hlt
  obtain ⟨B', hB', ht, -⟩ := exists_tight_prefix B (by omega)
  exact h B' hB' ht

/-- **A base without a tight proper prefix has length at most `K₀ = |α| + 1`.** This bounds the
basic width of a comb satisfying (C2'). -/
theorem length_le_of_not_tight_proper_prefix {B : List α}
    (h : ∀ B', B' <+: B → B' ≠ B → ¬ IsTight B') : B.length ≤ Fintype.card α + 1 := by
  by_contra hlt
  obtain ⟨B', hB', ht, hl, -⟩ := exists_tight_prefix B (by omega)
  exact h B' hB' (fun he => by rw [he] at hl; omega) ht

/-- A tight base without a tight proper prefix has length at most `K₀`. -/
theorem IsTight.length_le {B : List α} (_ : IsTight B)
    (h : ∀ B', B' <+: B → B' ≠ B → ¬ IsTight B') : B.length ≤ Fintype.card α + 1 :=
  length_le_of_not_tight_proper_prefix h

/-- The conditions (C1), (C2) of a tight comb on the bases of its maximal θ-bands (read toward the
handle). -/
def IsTightComb (bases : List (List α)) : Prop :=
  (∃ B ∈ bases, IsTight B) ∧ ∀ B ∈ bases, IsTight B ∨ ∀ B', B' <+: B → ¬ IsTight B'

/-- (C2'): no base has a tight proper prefix. -/
def NoProperTight (bases : List (List α)) : Prop :=
  ∀ B ∈ bases, ∀ B', B' <+: B → B' ≠ B → ¬ IsTight B'

omit [Fintype α] in
/-- (C1) and (C2') give a tight comb. -/
theorem tightComb_of_noProper {bases : List (List α)} (h1 : ∃ B ∈ bases, IsTight B)
    (h2 : NoProperTight bases) : IsTightComb bases := by
  refine ⟨h1, fun B hB => ?_⟩
  by_cases ht : IsTight B
  · exact Or.inl ht
  · refine Or.inr fun B' hB' ht' => ?_
    by_cases he : B' = B
    · exact ht (he ▸ ht')
    · exact h2 B hB B' hB' he ht'

/-- Under (C2') every base has length at most `K₀ = |α| + 1`: the basic width of the comb is at
most `K₀`. -/
theorem NoProperTight.length_le {bases : List (List α)} (h : NoProperTight bases) {B : List α}
    (hB : B ∈ bases) : B.length ≤ Fintype.card α + 1 :=
  length_le_of_not_tight_proper_prefix (h B hB)

omit [Fintype α] in
/-- `aⁿ b b` is tight for `a ≠ b`. -/
theorem isTight_replicate {a b : α} (hab : a ≠ b) (n : ℕ) :
    IsTight (List.replicate n a ++ [b, b]) := by
  refine ⟨List.replicate n a, b, [], rfl, isRevolving_of_nodup (by simp), fun y hy hy' => ?_⟩
  rw [List.eq_of_mem_replicate hy] at hy'
  simp [hab] at hy'

/-- **The printed claim "any tight base has length at most `K₀`" fails for words**: over a
two-letter alphabet (`K₀ = 3`) there are tight words of every length at least `2`. -/
theorem not_forall_tight_length_le :
    ¬ ∀ B : List Bool, IsTight B → B.length ≤ Fintype.card Bool + 1 := by
  intro h
  have := h _ (isTight_replicate Bool.false_ne_true 2)
  simp at this

end TightBase

end BurnsideDehn
