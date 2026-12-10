/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Designs.Walk

/-!
# Designs in a disk: disjoint arcs have non-interleaving ends

Two disjoint curves in a disk whose ends lie on the boundary circle cannot join interleaving pairs
of boundary points (Jordan). This file proves the combinatorial version used at the end of the
proof of Theorem 8.2 of Ol'shanskii (arXiv:1710.00550): for two arcs of a design, if neither arc
crosses the first or the last chord of the other one, then the keys of the ends of the two arcs do
not interleave (`Design.ends_noncross`).

The proof is a parity count. Write each arc as a broken line through the keys of its crossing
points: the keys of one crossing point seen from its two sides are joined by a *connector*, and
consecutive crossing points by a *piece* (`pieces`). For two broken lines whose vertices are all
different, the number of interleaving pairs (a segment of the first line, a segment of the second)
has the parity of the interleaving of their end pairs (`parity_core`, via `I2`). Pieces of
different arcs never interleave (`Design.noncross'`), and connectors contribute an even number.
-/

namespace BurnsideDehn.Designs

/-! ### Parity of interleaving -/

/-- `1` if `a < b`, as an element of `ZMod 2`. -/
def lt2 (a b : ℚ) : ZMod 2 := if a < b then 1 else 0

/-- `1` if `z` lies strictly between `u` and `v` (for `z ∉ {u, v}`). -/
def btw2 (u v z : ℚ) : ZMod 2 := lt2 u z + lt2 v z

/-- The interleaving of two pairs, as an element of `ZMod 2`. -/
def I2 (p q : ℚ × ℚ) : ZMod 2 := btw2 q.1 q.2 p.1 + btw2 q.1 q.2 p.2

instance (u v z : ℚ) : Decidable (Between u v z) :=
  inferInstanceAs (Decidable ((u < z ∧ z < v) ∨ (v < z ∧ z < u)))

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl h

lemma btw2_eq {u v z : ℚ} (hu : z ≠ u) (hv : z ≠ v) :
    btw2 u v z = if Between u v z then 1 else 0 := by
  unfold btw2 lt2 Between
  rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2 <;>
    simp [h1, h2, not_lt.2 h1.le, not_lt.2 h2.le, zmod2_one_add_one]

lemma lt2_swap {a b : ℚ} (h : a ≠ b) : lt2 b a = 1 + lt2 a b := by
  unfold lt2
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt.2 h.le, zmod2_one_add_one]

lemma I2_comm {p q : ℚ × ℚ} (h11 : p.1 ≠ q.1) (h12 : p.1 ≠ q.2) (h21 : p.2 ≠ q.1)
    (h22 : p.2 ≠ q.2) : I2 p q = I2 q p := by
  unfold I2 btw2
  rw [lt2_swap h11, lt2_swap h12, lt2_swap h21, lt2_swap h22]
  have h4 : (4 : ZMod 2) = 0 := rfl
  linear_combination h4

lemma crosses_iff_I2 {p q : ℚ × ℚ} (h11 : p.1 ≠ q.1) (h12 : p.1 ≠ q.2) (h21 : p.2 ≠ q.1)
    (h22 : p.2 ≠ q.2) : Crosses p q ↔ I2 p q = 1 := by
  unfold Crosses I2
  rw [btw2_eq h11 h12, btw2_eq h21 h22]
  by_cases a : Between q.1 q.2 p.1 <;> by_cases b : Between q.1 q.2 p.2 <;>
    simp [a, b, Xor, zmod2_one_add_one]

/-- For pairs with four different points, interleaving is symmetric. -/
lemma crosses_comm {p q : ℚ × ℚ} (h11 : p.1 ≠ q.1) (h12 : p.1 ≠ q.2) (h21 : p.2 ≠ q.1)
    (h22 : p.2 ≠ q.2) : Crosses p q ↔ Crosses q p := by
  rw [crosses_iff_I2 h11 h12 h21 h22, crosses_iff_I2 h11.symm h21.symm h12.symm h22.symm,
    I2_comm h11 h12 h21 h22]

/-! ### Sums over lists in `ZMod 2` -/

/-- A sum over a list. -/
def lsum {α : Type*} (L : List α) (f : α → ZMod 2) : ZMod 2 := (L.map f).sum

@[simp] lemma lsum_nil {α : Type*} (f : α → ZMod 2) : lsum [] f = 0 := rfl

@[simp] lemma lsum_cons {α : Type*} (a : α) (L : List α) (f : α → ZMod 2) :
    lsum (a :: L) f = f a + lsum L f := rfl

lemma lsum_append {α : Type*} (L₁ L₂ : List α) (f : α → ZMod 2) :
    lsum (L₁ ++ L₂) f = lsum L₁ f + lsum L₂ f := by
  simp [lsum]

lemma lsum_map {α β : Type*} (L : List α) (g : α → β) (f : β → ZMod 2) :
    lsum (L.map g) f = lsum L (f ∘ g) := by
  simp [lsum]

lemma lsum_add {α : Type*} (L : List α) (f g : α → ZMod 2) :
    lsum L (fun a => f a + g a) = lsum L f + lsum L g := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [lsum_cons, ih]; ring

lemma lsum_congr {α : Type*} {L : List α} {f g : α → ZMod 2} (h : ∀ a ∈ L, f a = g a) :
    lsum L f = lsum L g := by
  unfold lsum
  rw [List.map_congr_left h]

lemma lsum_eq_zero {α : Type*} {L : List α} {f : α → ZMod 2} (h : ∀ a ∈ L, f a = 0) :
    lsum L f = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [lsum_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      add_zero]

lemma lsum_comm {α β : Type*} (L₁ : List α) (L₂ : List β) (f : α → β → ZMod 2) :
    lsum L₁ (fun a => lsum L₂ (f a)) = lsum L₂ (fun b => lsum L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil => simp [lsum_eq_zero]
  | cons a L ih =>
    simp only [lsum_cons, ih]
    rw [← lsum_add]

/-! ### Broken lines through the keys of an arc -/

/-- The connector of a crossing: its keys seen from the two sides. -/
def conn (s : Step) : ℚ × ℚ := (s.keyBefore, s.keyAfter)

/-- The segments of the broken line of an arc: connectors and pieces, in order. -/
def pieces : List Step → List (ℚ × ℚ)
  | [] => []
  | s :: l => conn s :: (match l with
      | [] => []
      | t :: _ => (s.keyAfter, t.keyBefore) :: pieces l)

/-- The key of the first end of an arc. -/
def firstKey (l : List Step) : ℚ :=
  match l with
  | [] => 0
  | s :: _ => s.keyBefore

/-- The key of the second end of an arc. -/
def lastKey (l : List Step) : ℚ :=
  match l.getLast? with
  | none => 0
  | some s => s.keyAfter

lemma lastKey_cons_cons (s t : Step) (l : List Step) : lastKey (s :: t :: l) = lastKey (t :: l) := by
  simp [lastKey, List.getLast?_cons_cons]

lemma lsum_pieces (l : List Step) (F : ℚ × ℚ → ZMod 2) :
    lsum (pieces l) F = lsum l (fun s => F (conn s)) + lsum (segs l) (fun e => F (segKey e)) := by
  induction l with
  | nil => simp [pieces]
  | cons s l ih =>
    cases l with
    | nil => simp [pieces]
    | cons t l =>
      simp only [pieces, lsum_cons, segs_cons_cons] at ih ⊢
      rw [ih]
      simp only [segKey]
      ring

/-- Telescoping along a broken line. -/
lemma lsum_pieces_telescope (g : ℚ → ZMod 2) : ∀ (l : List Step), l ≠ [] →
    lsum (pieces l) (fun p => g p.1 + g p.2) = g (firstKey l) + g (lastKey l)
  | [], h => absurd rfl h
  | [s], _ => by simp [pieces, conn, firstKey, lastKey]
  | s :: t :: l, _ => by
    have ih := lsum_pieces_telescope g (t :: l) (List.cons_ne_nil _ _)
    simp only [pieces, lsum_cons] at ih ⊢
    rw [ih, lastKey_cons_cons]
    simp only [conn, firstKey]
    linear_combination (g s.keyAfter + g t.keyBefore) * zmod2_two

lemma mem_pieces {l : List Step} {p : ℚ × ℚ} (hp : p ∈ pieces l) :
    (∃ s ∈ l, s.IsKey p.1) ∧ (∃ s ∈ l, s.IsKey p.2) := by
  induction l with
  | nil => simp [pieces] at hp
  | cons s l ih =>
    cases l with
    | nil =>
      simp only [pieces, List.mem_singleton] at hp
      subst hp
      exact ⟨⟨s, by simp, Or.inl rfl⟩, ⟨s, by simp, Or.inr rfl⟩⟩
    | cons t l =>
      simp only [pieces, List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨⟨s, by simp, Or.inl rfl⟩, ⟨s, by simp, Or.inr rfl⟩⟩
      · exact ⟨⟨s, by simp, Or.inr rfl⟩, ⟨t, by simp, Or.inl rfl⟩⟩
      · obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := ih (by simpa [pieces] using hp)
        exact ⟨⟨a, List.mem_cons_of_mem _ ha, h1⟩, ⟨b, List.mem_cons_of_mem _ hb, h2⟩⟩

lemma firstKey_isKey {l : List Step} (h : l ≠ []) : ∃ s ∈ l, s.IsKey (firstKey l) := by
  obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨s, by simp, Or.inl rfl⟩

lemma lastKey_isKey {l : List Step} (h : l ≠ []) : ∃ s ∈ l, s.IsKey (lastKey l) := by
  refine ⟨l.getLast h, List.getLast_mem h, Or.inr ?_⟩
  simp [lastKey, List.getLast?_eq_some_getLast h]

/-- The parity argument: two broken lines with all vertices different, whose pieces do not
interleave, whose connectors do not interleave, and whose connectors do not separate the ends of
the other line, have non-interleaving end pairs. -/
theorem parity_core (A B : List Step) (hA : A ≠ []) (hB : B ≠ [])
    (hdist : ∀ s ∈ A, ∀ t ∈ B, ∀ x, s.IsKey x → ¬ t.IsKey x)
    (hss : ∀ e ∈ segs A, ∀ e' ∈ segs B, ¬ Crosses (segKey e) (segKey e'))
    (hcc : ∀ s ∈ A, ∀ t ∈ B, ¬ Crosses (conn s) (conn t))
    (hAend : ∀ t ∈ B, ¬ Between t.keyBefore t.keyAfter (firstKey A) ∧
      ¬ Between t.keyBefore t.keyAfter (lastKey A))
    (hBend : ∀ s ∈ A, ¬ Between s.keyBefore s.keyAfter (firstKey B) ∧
      ¬ Between s.keyBefore s.keyAfter (lastKey B)) :
    ¬ Crosses (firstKey A, lastKey A) (firstKey B, lastKey B) := by
  -- all keys of `A` differ from all keys of `B`
  have dist : ∀ x y, (∃ s ∈ A, s.IsKey x) → (∃ t ∈ B, t.IsKey y) → x ≠ y := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩ rfl
    exact hdist s hs t ht x hx hy
  obtain ⟨fa, hfa, kfa⟩ := firstKey_isKey hA
  obtain ⟨la, hla, kla⟩ := lastKey_isKey hA
  obtain ⟨fb, hfb, kfb⟩ := firstKey_isKey hB
  obtain ⟨lb, hlb, klb⟩ := lastKey_isKey hB
  have dA : ∀ q ∈ pieces B, firstKey A ≠ q.1 ∧ firstKey A ≠ q.2 ∧ lastKey A ≠ q.1 ∧
      lastKey A ≠ q.2 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_pieces hq
    exact ⟨dist _ _ ⟨fa, hfa, kfa⟩ h1, dist _ _ ⟨fa, hfa, kfa⟩ h2, dist _ _ ⟨la, hla, kla⟩ h1,
      dist _ _ ⟨la, hla, kla⟩ h2⟩
  have dB : ∀ p ∈ pieces A, firstKey B ≠ p.1 ∧ firstKey B ≠ p.2 ∧ lastKey B ≠ p.1 ∧
      lastKey B ≠ p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_pieces hp
    exact ⟨(dist _ _ h1 ⟨fb, hfb, kfb⟩).symm, (dist _ _ h2 ⟨fb, hfb, kfb⟩).symm,
      (dist _ _ h1 ⟨lb, hlb, klb⟩).symm, (dist _ _ h2 ⟨lb, hlb, klb⟩).symm⟩
  have dPP : ∀ p ∈ pieces A, ∀ q ∈ pieces B, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨a1, a2⟩ := mem_pieces hp
    obtain ⟨b1, b2⟩ := mem_pieces hq
    exact ⟨dist _ _ a1 b1, dist _ _ a1 b2, dist _ _ a2 b1, dist _ _ a2 b2⟩
  have e11 : firstKey A ≠ firstKey B := dist _ _ ⟨fa, hfa, kfa⟩ ⟨fb, hfb, kfb⟩
  have e12 : firstKey A ≠ lastKey B := dist _ _ ⟨fa, hfa, kfa⟩ ⟨lb, hlb, klb⟩
  have e21 : lastKey A ≠ firstKey B := dist _ _ ⟨la, hla, kla⟩ ⟨fb, hfb, kfb⟩
  have e22 : lastKey A ≠ lastKey B := dist _ _ ⟨la, hla, kla⟩ ⟨lb, hlb, klb⟩
  -- summing over `A` first telescopes
  have tA : ∀ q, lsum (pieces A) (fun p => I2 p q) = I2 (firstKey A, lastKey A) q := fun q =>
    lsum_pieces_telescope (fun z => btw2 q.1 q.2 z) A hA
  -- the sum of the interleavings of all pairs of segments, computed in two ways
  have T1 : lsum (pieces B) (fun q => I2 (firstKey A, lastKey A) q) =
      I2 (firstKey A, lastKey A) (firstKey B, lastKey B) := by
    have h1 : lsum (pieces B) (fun q => I2 (firstKey A, lastKey A) q) =
        lsum (pieces B) (fun q => I2 q (firstKey A, lastKey A)) :=
      lsum_congr (fun q hq => I2_comm (dA q hq).1 (dA q hq).2.1 (dA q hq).2.2.1 (dA q hq).2.2.2)
    rw [h1]
    exact (lsum_pieces_telescope (fun z => btw2 (firstKey A) (lastKey A) z) B hB).trans
      (I2_comm (p := (firstKey B, lastKey B)) (q := (firstKey A, lastKey A))
        e11.symm e21.symm e12.symm e22.symm)
  have four : ∀ p q : ℚ × ℚ, (∃ s ∈ A, s.IsKey p.1) → (∃ s ∈ A, s.IsKey p.2) →
      (∃ t ∈ B, t.IsKey q.1) → (∃ t ∈ B, t.IsKey q.2) →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
    fun p q a1 a2 b1 b2 => ⟨dist _ _ a1 b1, dist _ _ a1 b2, dist _ _ a2 b1, dist _ _ a2 b2⟩
  have T0 : lsum (pieces B) (fun q => I2 (firstKey A, lastKey A) q) = 0 := by
    have split : lsum (pieces B) (fun q => I2 (firstKey A, lastKey A) q) =
        lsum B (fun t => I2 (firstKey A, lastKey A) (conn t)) +
          lsum (segs B) (fun e => I2 (firstKey A, lastKey A) (segKey e)) := lsum_pieces B _
    -- the connectors of `B` do not separate the ends of `A`
    have c0 : lsum B (fun t => I2 (firstKey A, lastKey A) (conn t)) = 0 := by
      apply lsum_eq_zero
      intro t ht
      have d1 : firstKey A ≠ t.keyBefore := dist _ _ ⟨fa, hfa, kfa⟩ ⟨t, ht, Or.inl rfl⟩
      have d2 : firstKey A ≠ t.keyAfter := dist _ _ ⟨fa, hfa, kfa⟩ ⟨t, ht, Or.inr rfl⟩
      have d3 : lastKey A ≠ t.keyBefore := dist _ _ ⟨la, hla, kla⟩ ⟨t, ht, Or.inl rfl⟩
      have d4 : lastKey A ≠ t.keyAfter := dist _ _ ⟨la, hla, kla⟩ ⟨t, ht, Or.inr rfl⟩
      simp only [I2, conn]
      rw [btw2_eq d1 d2, btw2_eq d3 d4, if_neg (hAend t ht).1, if_neg (hAend t ht).2, add_zero]
    -- a piece of `B` meets the broken line of `A` only in connectors
    have s1 : ∀ e ∈ segs B, I2 (firstKey A, lastKey A) (segKey e) =
        lsum A (fun s => I2 (conn s) (segKey e)) := by
      intro e he
      have hsplit : lsum (pieces A) (fun p => I2 p (segKey e)) =
          lsum A (fun s => I2 (conn s) (segKey e)) +
            lsum (segs A) (fun e' => I2 (segKey e') (segKey e)) := lsum_pieces A _
      have z : lsum (segs A) (fun e' => I2 (segKey e') (segKey e)) = 0 := by
        apply lsum_eq_zero
        intro e' he'
        apply zmod2_eq_zero_of_ne_one
        intro h
        have f := four (segKey e') (segKey e) ⟨e'.1, (mem_of_mem_segs he').1, Or.inr rfl⟩
          ⟨e'.2, (mem_of_mem_segs he').2, Or.inl rfl⟩ ⟨e.1, (mem_of_mem_segs he).1, Or.inr rfl⟩
          ⟨e.2, (mem_of_mem_segs he).2, Or.inl rfl⟩
        exact hss e' he' e he ((crosses_iff_I2 f.1 f.2.1 f.2.2.1 f.2.2.2).2 h)
      rw [← tA, hsplit, z, add_zero]
    have s2 : lsum (segs B) (fun e => I2 (firstKey A, lastKey A) (segKey e)) =
        lsum A (fun s => lsum (segs B) (fun e => I2 (conn s) (segKey e))) := by
      rw [lsum_congr s1]
      exact lsum_comm (segs B) A (fun e s => I2 (conn s) (segKey e))
    -- a connector of `A` meets the broken line of `B` only in pieces, an even number of times
    have s3 : ∀ s ∈ A, lsum (segs B) (fun e => I2 (conn s) (segKey e)) = 0 := by
      intro s hs
      have hsplit : lsum (pieces B) (fun q => I2 (conn s) q) =
          lsum B (fun t => I2 (conn s) (conn t)) +
            lsum (segs B) (fun e => I2 (conn s) (segKey e)) := lsum_pieces B _
      have full : lsum (pieces B) (fun q => I2 (conn s) q) = 0 := by
        have h1 : lsum (pieces B) (fun q => I2 (conn s) q) =
            lsum (pieces B) (fun q => I2 q (conn s)) := by
          apply lsum_congr
          intro q hq
          obtain ⟨b1, b2⟩ := mem_pieces hq
          have f := four (conn s) q ⟨s, hs, Or.inl rfl⟩ ⟨s, hs, Or.inr rfl⟩ b1 b2
          exact I2_comm f.1 f.2.1 f.2.2.1 f.2.2.2
        rw [h1]
        refine (lsum_pieces_telescope (fun z => btw2 (conn s).1 (conn s).2 z) B hB).trans ?_
        have d1 : firstKey B ≠ s.keyBefore := (dist _ _ ⟨s, hs, Or.inl rfl⟩ ⟨fb, hfb, kfb⟩).symm
        have d2 : firstKey B ≠ s.keyAfter := (dist _ _ ⟨s, hs, Or.inr rfl⟩ ⟨fb, hfb, kfb⟩).symm
        have d3 : lastKey B ≠ s.keyBefore := (dist _ _ ⟨s, hs, Or.inl rfl⟩ ⟨lb, hlb, klb⟩).symm
        have d4 : lastKey B ≠ s.keyAfter := (dist _ _ ⟨s, hs, Or.inr rfl⟩ ⟨lb, hlb, klb⟩).symm
        simp only [conn]
        rw [btw2_eq d1 d2, btw2_eq d3 d4, if_neg (hBend s hs).1, if_neg (hBend s hs).2,
          add_zero]
      have cc : lsum B (fun t => I2 (conn s) (conn t)) = 0 := by
        apply lsum_eq_zero
        intro t ht
        apply zmod2_eq_zero_of_ne_one
        intro h
        have f := four (conn s) (conn t) ⟨s, hs, Or.inl rfl⟩ ⟨s, hs, Or.inr rfl⟩
          ⟨t, ht, Or.inl rfl⟩ ⟨t, ht, Or.inr rfl⟩
        exact hcc s hs t ht ((crosses_iff_I2 f.1 f.2.1 f.2.2.1 f.2.2.2).2 h)
      rw [hsplit, cc, zero_add] at full
      exact full
    rw [split, c0, s2, lsum_eq_zero s3, add_zero]
  rw [T1] at T0
  intro hc
  have := (crosses_iff_I2 (p := (firstKey A, lastKey A)) (q := (firstKey B, lastKey B))
    e11 e12 e21 e22).1 hc
  rw [T0] at this
  exact absurd this (by decide)

/-! ### Arcs of a design -/

lemma firstKey_eq_head {l : List Step} (h : l ≠ []) : firstKey l = (l.head h).keyBefore := by
  obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil h
  rfl

lemma lastKey_eq_getLast {l : List Step} (h : l ≠ []) : lastKey l = (l.getLast h).keyAfter := by
  simp [lastKey, List.getLast?_eq_some_getLast h]

lemma outKey_lt_inKey (V : Chord) {t : ℚ} (h1 : t < 1) : outKey V t < inKey V t := by
  unfold outKey inKey
  linarith

lemma between_conn {S : ChordSystem} {t : Step} (ht : t.Valid S) {x : ℚ} :
    Between t.keyBefore t.keyAfter x ↔ outKey t.chord t.pos < x ∧ x < inKey t.chord t.pos := by
  have h := outKey_lt_inKey t.chord ht.2.2
  unfold Between Step.keyBefore Step.keyAfter
  cases hi : t.inward
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exfalso
        linarith
      · exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      exact Or.inr ⟨a, b⟩
  · simp only [ite_true]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨a, b⟩
      · exfalso
        linarith
    · rintro ⟨a, b⟩
      exact Or.inl ⟨a, b⟩

/-- A connector lies in the unit interval of its chord, so it does not separate keys of other
chords. -/
lemma not_between_of_chord_ne {S : ChordSystem} {s t : Step} (hs : s.Valid S) (ht : t.Valid S)
    (hne : s.chord ≠ t.chord) {x : ℚ} (hx : s.IsKey x) : ¬ Between t.keyBefore t.keyAfter x := by
  rw [between_conn ht]
  rintro ⟨a, b⟩
  have m := hx.mem hs
  have o := outKey_mem ht.2.1 ht.2.2 t.chord
  have i := inKey_mem ht.2.1 ht.2.2 t.chord
  obtain ⟨n1, -, -, -⟩ := S.ne _ hs.1 _ ht.1 hne
  rcases lt_or_gt_of_ne n1 with h | h
  · have := cast_add_one_le h
    linarith
  · have := cast_add_one_le h
    linarith

/-- Connectors of different crossing points do not interleave: on a common chord they are
nested. -/
lemma not_crosses_conn {S : ChordSystem} {s t : Step} (hs : s.Valid S) (ht : t.Valid S)
    (h : s.chord = t.chord → s.pos ≠ t.pos) : ¬ Crosses (conn s) (conn t) := by
  unfold Crosses conn
  simp only
  by_cases hc : s.chord = t.chord
  · have a1 := hs.2.2
    have b1 := ht.2.2
    have hp := h hc
    have k1 : outKey t.chord t.pos < outKey s.chord s.pos ∧
        outKey s.chord s.pos < inKey t.chord t.pos ↔ t.pos < s.pos := by
      rw [hc]
      unfold outKey inKey
      constructor
      · rintro ⟨u, -⟩
        linarith
      · intro u
        constructor <;> linarith
    have k2 : outKey t.chord t.pos < inKey s.chord s.pos ∧
        inKey s.chord s.pos < inKey t.chord t.pos ↔ t.pos < s.pos := by
      rw [hc]
      unfold outKey inKey
      constructor
      · rintro ⟨-, u⟩
        linarith
      · intro u
        constructor <;> linarith
    have e1 : Between t.keyBefore t.keyAfter s.keyBefore ↔ t.pos < s.pos := by
      rw [between_conn ht]
      unfold Step.keyBefore
      cases hi : s.inward <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      exacts [k2, k1]
    have e2 : Between t.keyBefore t.keyAfter s.keyAfter ↔ t.pos < s.pos := by
      rw [between_conn ht]
      unfold Step.keyAfter
      cases hi : s.inward <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      exacts [k1, k2]
    rw [e1, e2]
    simp [Xor]
  · simp [Xor, not_between_of_chord_ne hs ht hc (Or.inl rfl),
      not_between_of_chord_ne hs ht hc (Or.inr rfl)]

namespace Design

variable {ι : Type*} (d : Design ι)

/-- Two arcs of a design, neither of which crosses the first or the last chord of the other one,
have non-interleaving end keys. -/
theorem ends_noncross {i j : ι} (hij : i ≠ j) (hA : (d.arc i).steps ≠ [])
    (hB : (d.arc j).steps ≠ [])
    (hA1 : ∀ t ∈ (d.arc j).steps, t.chord ≠ ((d.arc i).steps.head hA).chord)
    (hA2 : ∀ t ∈ (d.arc j).steps, t.chord ≠ ((d.arc i).steps.getLast hA).chord)
    (hB1 : ∀ s ∈ (d.arc i).steps, s.chord ≠ ((d.arc j).steps.head hB).chord)
    (hB2 : ∀ s ∈ (d.arc i).steps, s.chord ≠ ((d.arc j).steps.getLast hB).chord) :
    ¬ Crosses (firstKey (d.arc i).steps, lastKey (d.arc i).steps)
      (firstKey (d.arc j).steps, lastKey (d.arc j).steps) := by
  apply parity_core _ _ hA hB
  · intro s hs t ht x hx hx'
    exact d.key_ne hij hs ht hx hx'
  · intro e he e' he'
    exact d.noncross' hij he he'
  · intro s hs t ht
    exact not_crosses_conn (d.steps_valid i s hs) (d.steps_valid j t ht)
      (d.distinct i j hij s hs t ht)
  · intro t ht
    have v0 := d.steps_valid i _ (List.head_mem hA)
    have v1 := d.steps_valid i _ (List.getLast_mem hA)
    have vt := d.steps_valid j t ht
    rw [firstKey_eq_head hA, lastKey_eq_getLast hA]
    exact ⟨not_between_of_chord_ne v0 vt (hA1 t ht).symm (Or.inl rfl),
      not_between_of_chord_ne v1 vt (hA2 t ht).symm (Or.inr rfl)⟩
  · intro s hs
    have v0 := d.steps_valid j _ (List.head_mem hB)
    have v1 := d.steps_valid j _ (List.getLast_mem hB)
    have vs := d.steps_valid i s hs
    rw [firstKey_eq_head hB, lastKey_eq_getLast hB]
    exact ⟨not_between_of_chord_ne v0 vs (hB1 s hs).symm (Or.inl rfl),
      not_between_of_chord_ne v1 vs (hB2 s hs).symm (Or.inr rfl)⟩

end Design

end BurnsideDehn.Designs
