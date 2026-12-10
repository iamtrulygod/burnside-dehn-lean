/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Designs.Parity

/-!
# Designs in a disk: reaching another chord inside a region

The step of the proof of Lemma 8.3 of Ol'shanskii (arXiv:1710.00550): the end `o` of an arc lies
in a region `E` which is not a peripheral half-disk, the last chord crossed by the arc is `T`, and
the other arcs cut `E` into faces. The face containing `o` reaches the boundary of `E` along
another chord, so the arc can be extended to cross it (the paper argues with a path from `o` to the
nearest chord and a neighbourhood of an arc in its way).

In the model the boundary of `E` is described by keys; the pieces of the other arcs inside `E` are
a family `F` of pairwise non-interleaving key intervals, each joining two different chords
(different half-cells, `half`). Lemma `face` finds a new key `y` on a chord other than `T` such that
no interval of `F` separates `y` from the key `x` of the end of the arc: just inside the smallest
interval containing `x`, or, if there is none, just outside the interval with the leftmost
endpoint.
-/

namespace BurnsideDehn.Designs

lemma half_le (k : ℚ) : ((half k : ℤ) : ℚ) ≤ 2 * k := Int.floor_le _

lemma lt_half_add_one (k : ℚ) : 2 * k < ((half k : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _

/-- A fresh key just left of `k`, in the half-cell of `k`. -/
lemma exists_left (K : Finset ℚ) {k : ℚ} (hk : ((half k : ℤ) : ℚ) < 2 * k) :
    ∃ y, y < k ∧ half y = half k ∧ ((half y : ℤ) : ℚ) < 2 * y ∧ y ∉ K ∧
      ∀ k' ∈ K, k' < k → k' < y := by
  set L := insert (((half k : ℤ) : ℚ) / 2) (K.filter (· < k)) with hLdef
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  set m := L.max' hL with hmdef
  have hm : m < k := by
    rw [Finset.max'_lt_iff]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · exact (Finset.mem_filter.1 hz).2
  have hm2 : ((half k : ℤ) : ℚ) / 2 ≤ m := Finset.le_max' L _ (Finset.mem_insert_self _ _)
  have hk2 := lt_half_add_one k
  have hy : half ((m + k) / 2) = half k := by
    unfold half at *
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨(m + k) / 2, by linarith, hy, by rw [hy]; linarith, ?_, ?_⟩
  · intro hmem
    have : (m + k) / 2 ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hmem, by linarith⟩)
    have := Finset.le_max' L _ this
    linarith
  · intro k' hk' hlt
    have : k' ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hk', hlt⟩)
    have := Finset.le_max' L _ this
    linarith

/-- A fresh key just right of `k`, in the half-cell of `k`. -/
lemma exists_right (K : Finset ℚ) {k : ℚ} (hk : ((half k : ℤ) : ℚ) < 2 * k) :
    ∃ y, k < y ∧ half y = half k ∧ ((half y : ℤ) : ℚ) < 2 * y ∧ y ∉ K ∧
      ∀ k' ∈ K, k < k' → y < k' := by
  set L := insert ((((half k : ℤ) : ℚ) + 1) / 2) (K.filter (k < ·)) with hLdef
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  set m := L.min' hL with hmdef
  have hk2 := lt_half_add_one k
  have hm : k < m := by
    rw [Finset.lt_min'_iff]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · exact (Finset.mem_filter.1 hz).2
  have hm2 : m ≤ (((half k : ℤ) : ℚ) + 1) / 2 := Finset.min'_le L _ (Finset.mem_insert_self _ _)
  have hy : half ((k + m) / 2) = half k := by
    unfold half at *
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨(k + m) / 2, by linarith, hy, by rw [hy]; linarith, ?_, ?_⟩
  · intro hmem
    have : (k + m) / 2 ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hmem, by linarith⟩)
    have := Finset.min'_le L _ this
    linarith
  · intro k' hk' hlt
    have : k' ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hk', hlt⟩)
    have := Finset.min'_le L _ this
    linarith

/-- A fresh key in a given half-cell. -/
lemma exists_in_cell (K : Finset ℚ) (h : ℤ) :
    ∃ y, half y = h ∧ (h : ℚ) < 2 * y ∧ y ∉ K := by
  have h0 : half (((h : ℚ) + 1 / 2) / 2) = h := by
    unfold half
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  obtain ⟨y, -, hy1, hy2, hy3, -⟩ := exists_left K (k := ((h : ℚ) + 1 / 2) / 2)
    (by rw [h0]; linarith)
  exact ⟨y, hy1.trans h0, by rw [← h0, ← hy1]; exact hy2, hy3⟩

/-- **Reaching another chord.** `F` is a family of pairwise non-interleaving key intervals inside a
region, each joining two different half-cells; `x` is the key of the end of an arc. Then there is a
fresh key `y` in an admissible half-cell different from that of `x` which no interval of `F`
separates from `x`. -/
theorem face (K : Finset ℚ) (F : Finset (ℚ × ℚ)) (Good : ℤ → Prop) (x : ℚ)
    (hF1 : ∀ p ∈ F, p.1 < p.2)
    (hF2 : ∀ p ∈ F, ∀ q ∈ F, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2))
    (hF3 : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hF4 : ∀ p ∈ F, half p.1 ≠ half p.2)
    (hFK : ∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K)
    (hK : ∀ k ∈ K, ((half k : ℤ) : ℚ) < 2 * k)
    (hGood : ∀ p ∈ F, Good (half p.1) ∧ Good (half p.2))
    (hx : x ∈ K) (hxF : ∀ p ∈ F, x ≠ p.1 ∧ x ≠ p.2)
    (hex : ∃ h, Good h ∧ h ≠ half x) :
    ∃ y : ℚ, Good (half y) ∧ half y ≠ half x ∧ ((half y : ℤ) : ℚ) < 2 * y ∧ y ∉ K ∧
      ∀ p ∈ F, (p.1 < x ∧ x < p.2 ↔ p.1 < y ∧ y < p.2) := by
  by_cases hA : ∃ p ∈ F, p.1 < x ∧ x < p.2
  · -- the smallest interval containing `x`
    obtain ⟨p1, hp1F, hp1x⟩ := hA
    obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image (F.filter (fun p => p.1 < x ∧ x < p.2))
      (fun p => p.2 - p.1) ⟨p1, Finset.mem_filter.2 ⟨hp1F, hp1x⟩⟩
    rw [Finset.mem_filter] at hp0
    obtain ⟨hp0F, hp0a, hp0b⟩ := hp0
    have hmin' : ∀ q ∈ F, q.1 < x → x < q.2 → p0.2 - p0.1 ≤ q.2 - q.1 :=
      fun q hq a b => hmin q (Finset.mem_filter.2 ⟨hq, a, b⟩)
    by_cases hr : half p0.2 ≠ half x
    · obtain ⟨y, hyr, hy2, hy3, hy4, hy5⟩ := exists_left K (hK _ (hFK p0 hp0F).2)
      refine ⟨y, by rw [hy2]; exact (hGood p0 hp0F).2, by rw [hy2]; exact hr, hy3, hy4, ?_⟩
      have hxy : x < y := hy5 x hx hp0b
      have hly : p0.1 < y := hy5 _ (hFK p0 hp0F).1 (hF1 p0 hp0F)
      intro q hq
      by_cases hqp : q = p0
      · subst hqp
        exact ⟨fun _ => ⟨hly, hyr⟩, fun _ => ⟨hp0a, hp0b⟩⟩
      · have d := hF3 q hq p0 hp0F hqp
        have c1 := hF2 q hq p0 hp0F
        have c2 := hF2 p0 hp0F q hq
        have q1 := hF1 q hq
        constructor
        · rintro ⟨a, b⟩
          refine ⟨by linarith, ?_⟩
          by_contra hc
          push Not at hc
          have h1 : q.2 < p0.2 := by linarith
          have hm := hmin' q hq a b
          have h2 : q.1 < p0.1 := by linarith
          exact c1 ⟨h2, by linarith, h1⟩
        · rintro ⟨a, b⟩
          have hq2 : p0.2 < q.2 := by
            rcases lt_or_gt_of_ne d.2.2.2 with h | h
            · have := hy5 _ (hFK q hq).2 h
              linarith
            · exact h
          have hq1 : q.1 < p0.1 := by
            rcases lt_or_gt_of_ne d.1 with h | h
            · exact h
            · exact absurd ⟨h, by linarith, hq2⟩ c2
          exact ⟨by linarith, by linarith⟩
    · push Not at hr
      have hl : half p0.1 ≠ half x := fun h => hF4 p0 hp0F (h.trans hr.symm)
      obtain ⟨y, hy1, hy2, hy3, hy4, hy5⟩ := exists_right K (hK _ (hFK p0 hp0F).1)
      refine ⟨y, by rw [hy2]; exact (hGood p0 hp0F).1, by rw [hy2]; exact hl, hy3, hy4, ?_⟩
      have hyx : y < x := hy5 x hx hp0a
      have hyr : y < p0.2 := hy5 _ (hFK p0 hp0F).2 (hF1 p0 hp0F)
      intro q hq
      by_cases hqp : q = p0
      · subst hqp
        exact ⟨fun _ => ⟨hy1, hyr⟩, fun _ => ⟨hp0a, hp0b⟩⟩
      · have d := hF3 q hq p0 hp0F hqp
        have c1 := hF2 q hq p0 hp0F
        have c2 := hF2 p0 hp0F q hq
        have q1 := hF1 q hq
        constructor
        · rintro ⟨a, b⟩
          refine ⟨?_, by linarith⟩
          by_contra hc
          push Not at hc
          have h1 : p0.1 < q.1 := by linarith
          have hm := hmin' q hq a b
          have h2 : p0.2 < q.2 := by linarith
          exact c2 ⟨h1, by linarith, h2⟩
        · rintro ⟨a, b⟩
          have hq1 : q.1 < p0.1 := by
            rcases lt_or_gt_of_ne d.1 with h | h
            · exact h
            · have := hy5 _ (hFK q hq).1 h
              linarith
          have hq2 : p0.2 < q.2 := by
            rcases lt_or_gt_of_ne d.2.2.2 with h | h
            · exact absurd ⟨hq1, by linarith, h⟩ c1
            · exact h
          exact ⟨by linarith, by linarith⟩
  · push Not at hA
    have notx : ∀ q ∈ F, ¬ (q.1 < x ∧ x < q.2) := by
      rintro q hq ⟨a, b⟩
      have := hA q hq a
      linarith
    by_cases hFe : F = ∅
    · obtain ⟨h, hg, hne⟩ := hex
      obtain ⟨y, hy1, hy2, hy3⟩ := exists_in_cell K h
      exact ⟨y, by rw [hy1]; exact hg, by rw [hy1]; exact hne, by rw [hy1]; exact hy2, hy3,
        by simp [hFe]⟩
    · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image F (fun p => p.1)
        (Finset.nonempty_iff_ne_empty.2 hFe)
      by_cases hl : half p0.1 ≠ half x
      · obtain ⟨y, hy1, hy2, hy3, hy4, -⟩ := exists_left K (hK _ (hFK p0 hp0).1)
        refine ⟨y, by rw [hy2]; exact (hGood p0 hp0).1, by rw [hy2]; exact hl, hy3, hy4, ?_⟩
        intro q hq
        constructor
        · intro h
          exact absurd h (notx q hq)
        · rintro ⟨a, -⟩
          have := hmin q hq
          exact absurd a (by push Not; linarith)
      · push Not at hl
        have hr : half p0.2 ≠ half x := fun h => hF4 p0 hp0 (hl.trans h.symm)
        obtain ⟨y, hy1, hy2, hy3, hy4, hy5⟩ := exists_right K (hK _ (hFK p0 hp0).2)
        refine ⟨y, by rw [hy2]; exact (hGood p0 hp0).2, by rw [hy2]; exact hr, hy3, hy4, ?_⟩
        intro q hq
        constructor
        · intro h
          exact absurd h (notx q hq)
        · rintro ⟨a, b⟩
          exfalso
          by_cases hqp : q = p0
          · subst hqp
            linarith
          · have d := hF3 q hq p0 hp0 hqp
            have h1 : p0.1 < q.1 := lt_of_le_of_ne (hmin q hq) d.1.symm
            have h2 : q.1 < p0.2 := by
              rcases lt_or_gt_of_ne d.2.1 with h | h
              · exact h
              · have := hy5 _ (hFK q hq).1 h
                linarith
            exact hF2 p0 hp0 q hq ⟨h1, h2, by linarith⟩

end BurnsideDehn.Designs
