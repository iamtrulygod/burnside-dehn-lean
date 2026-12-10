/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Designs.Reduce
import BurnsideDehn.Designs.Outerplanar

/-!
# Designs in a disk: Theorem 8.2

Theorem 8.2 of Ol'shanskii (arXiv:1710.00550): for `λ ∈ (0, 1)` and `n`, a design with
Property `P(λ, n)` has `ℓ(Q) ≤ c(λ, n) · #T`; here `c(λ, n) = (2n - 1)/λ`
(`Design.theorem_8_2`, `Design.exists_const`).

The proof follows the paper. Every chord `T` gets the weight `min(cnt T, 2n - 1)`, where
`cnt T` is the number of arcs crossing `T`, and we show `λ ℓ(Q) ≤ ν(Q)`, the total weight, by
induction on the set of arcs (`Design.key`). If an arc `C` crosses at least `λ|C|` chords of weight
`< 2n - 1`, remove it. Otherwise every arc `C` has a subarc `D` from its first to its last chord of
weight `2n - 1`, with `|D| > (1 - λ)|C|`. Keep only these subarcs and the chords they cross
(`Design.reduce`) and extend them to arcs joining peripheral half-disks (Lemma 8.3). The chord of a
peripheral half-disk is the first or the last chord of some `D`, so it has weight `2n - 1`: at least
`2n - 1` of the extended arcs end in that half-disk. If `n` of them ended in the same other
half-disk, the corresponding subarcs, ordered by length, would be parallel (`prefix_of_infix`),
contradicting `P(λ, n)`. So every peripheral half-disk is joined to three others; the ends of
different arcs do not interleave (`Design.ends_noncross`), and the outerplanar graph on the
peripheral half-disks would have no vertex of degree `≤ 2` (`exists_le_two_neighbours`).

Vertices of that graph are the half-cells (`half`) of the keys of the ends of the arcs; the
half-cell of a peripheral half-disk is `cell V E`, computed from its chord.
-/

namespace BurnsideDehn.Designs

/-- The half-cell of the keys of the crossings of the chord `V` seen from the region `E`. -/
def cell (V : Chord) (E : Finset Chord) : ℤ := if V ∈ E then 2 * V.1 + 1 else 2 * V.1

lemma lt_of_half_lt {x y : ℚ} (h : half x < half y) : x < y := by
  have h1 := lt_half_add_one x
  have h2 := half_le y
  have := cast_add_one_le h
  linarith

/-- Keys in interleaving half-cells interleave. -/
lemma crosses_of_halves {x1 x2 y1 y2 : ℚ} {a b c d : ℤ}
    (hab : (half x1 = a ∧ half x2 = b) ∨ (half x1 = b ∧ half x2 = a))
    (hcd : (half y1 = c ∧ half y2 = d) ∨ (half y1 = d ∧ half y2 = c))
    (h : a < c ∧ c < b ∧ b < d) : Crosses (x1, x2) (y1, y2) := by
  obtain ⟨h1, h2, h3⟩ := h
  have lt : ∀ u v : ℚ, half u < half v → u < v := fun u v => lt_of_half_lt
  have nb : ∀ z, half z = a → ¬ Between y1 y2 z := by
    intro z hz
    unfold Between
    rcases hcd with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := lt z y1 (by omega)
      have := lt z y2 (by omega)
      rintro (⟨h5, h6⟩ | ⟨h5, h6⟩) <;> linarith
    · have := lt z y1 (by omega)
      have := lt z y2 (by omega)
      rintro (⟨h5, h6⟩ | ⟨h5, h6⟩) <;> linarith
  have bb : ∀ z, half z = b → Between y1 y2 z := by
    intro z hz
    unfold Between
    rcases hcd with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨lt y1 z (by omega), lt z y2 (by omega)⟩
    · exact Or.inr ⟨lt y2 z (by omega), lt z y1 (by omega)⟩
  unfold Crosses
  rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨bb x2 e2, nb x1 e1⟩
  · exact Or.inl ⟨bb x1 e1, nb x2 e2⟩

namespace ChordSystem

variable {S : ChordSystem}

/-- The two regions next to the chord of a crossing are the regions before and after it. -/
lemma side {E : Finset Chord} {V : Chord} (hV : V ∈ S.boundary E) {u : Step} (hu : u.chord = V) :
    S.before u = E ∨ S.after u = E := by
  obtain ⟨-, hE⟩ := Finset.mem_filter.1 hV
  subst hu
  rcases before_after_cases (S := S) u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hE with hE | hE
  · exact Or.inl (h1.trans hE)
  · exact Or.inr (h2.trans hE)
  · exact Or.inr (h2.trans hE)
  · exact Or.inl (h1.trans hE)

/-- Different peripheral half-disks (indeed, different regions) have different cells. -/
lemma cell_inj {E E' : Finset Chord} {V V' : Chord} (hV : V ∈ S.boundary E)
    (hV' : V' ∈ S.boundary E') (h : cell V E = cell V' E') : E = E' := by
  obtain ⟨hVc, hE⟩ := Finset.mem_filter.1 hV
  obtain ⟨hVc', hE'⟩ := Finset.mem_filter.1 hV'
  by_cases hVV : V = V'
  · subst hVV
    have i1 := self_mem_regionIn hVc
    have o1 := self_not_mem_regionOut (S := S) V
    rcases hE with rfl | rfl <;> rcases hE' with rfl | rfl
    · rfl
    · simp [cell, i1, o1] at h
    · simp [cell, i1, o1] at h
    · rfl
  · obtain ⟨n1, -, -, -⟩ := S.ne _ hVc _ hVc' hVV
    unfold cell at h
    split_ifs at h <;> omega

/-- The first and the last key of a nonempty arc. -/
lemma ends_cell {C : Arc} (hv : S.ArcValid C) (hne : C.steps ≠ []) :
    ((C.steps.head hne).chord ∈ S.boundary C.src ∧
      half (firstKey C.steps) = cell (C.steps.head hne).chord C.src) ∧
    ((C.steps.getLast hne).chord ∈ S.boundary (S.endRegion C) ∧
      half (lastKey C.steps) = cell (C.steps.getLast hne).chord (S.endRegion C)) := by
  obtain ⟨-, hw, -, hval⟩ := hv
  have hval' : ∀ s ∈ C.steps, s.Valid S := hval
  obtain ⟨E, l⟩ := C
  simp only at hne hw hval' ⊢
  obtain ⟨u, Q, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hu := hval' u List.mem_cons_self
  have hb : S.before u = E := hw.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.head_cons, ← hb]
    exact chord_mem_boundary_before hu.1
  · rw [List.head_cons, firstKey_eq_head (List.cons_ne_nil u Q), List.head_cons,
      Step.half_keyBefore hu, hb]
    rfl
  · obtain ⟨P, t, hPt⟩ := (List.eq_nil_or_concat (u :: Q)).resolve_left hne
    rw [List.concat_eq_append] at hPt
    have ht : t ∈ u :: Q := by rw [hPt]; simp
    have htv := hval' t ht
    have hlast : (u :: Q).getLast hne = t := by simp [hPt]
    have he : S.endRegion ⟨E, u :: Q⟩ = S.after t := by
      unfold endRegion
      simp only
      rw [hPt, lastRegion_concat]
    rw [hlast, he, lastKey_eq_getLast hne, hlast, Step.half_keyAfter htv]
    exact ⟨chord_mem_boundary_after htv.1, rfl⟩

/-- An arc crossing the chord of a peripheral half-disk starts or ends there. -/
lemma touch {C : Arc} (hv : S.ArcValid C) {u : Step} (hu : u ∈ C.steps) {E : Finset Chord}
    (hE : S.IsLeaf E) (h : S.before u = E ∨ S.after u = E) :
    (C.src = E ∧ half (firstKey C.steps) = cell u.chord E) ∨
      (S.endRegion C = E ∧ half (lastKey C.steps) = cell u.chord E) := by
  obtain ⟨-, hw, hn, hval⟩ := hv
  have hval' : ∀ s ∈ C.steps, s.Valid S := hval
  have huv := hval' u hu
  rcases h with h | h
  · obtain ⟨Q, hQ⟩ := eq_cons_of_isLeaf_before hw hval' hn hu (h ▸ hE)
    left
    rw [hQ] at hw
    refine ⟨hw.1.symm.trans h, ?_⟩
    rw [hQ]
    simp only [firstKey]
    rw [Step.half_keyBefore huv, h]
    rfl
  · obtain ⟨P, hP⟩ := eq_concat_of_isLeaf_after hw hval' hn hu (h ▸ hE)
    right
    refine ⟨?_, ?_⟩
    · unfold endRegion
      rw [hP, lastRegion_concat, h]
    · rw [hP]
      simp only [lastKey, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      rw [Step.half_keyAfter huv, h]
      rfl

end ChordSystem

/-! ### Weights -/

namespace Design

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Design ι)

/-- The number of arcs from `s` crossing the chord `T`. -/
def cnt (s : Finset ι) (T : Chord) : ℕ := (s.filter fun i => T ∈ (d.arc i).chordList).card

/-- The number of chords of weight `< M` crossed by the arc `i`. -/
def light (s : Finset ι) (M : ℕ) (i : ι) : ℕ :=
  (d.S.chords.filter fun T => T ∈ (d.arc i).chordList ∧ d.cnt s T < M).card

/-- The number of chords of weight `M` crossed by the arc `i`. -/
def heavy (s : Finset ι) (M : ℕ) (i : ι) : ℕ :=
  (d.S.chords.filter fun T => T ∈ (d.arc i).chordList ∧ M ≤ d.cnt s T).card

/-- The total weight `ν`, every chord weighted by `min(cnt T, M)`. -/
def weight (s : Finset ι) (M : ℕ) : ℕ := ∑ T ∈ d.S.chords, min (d.cnt s T) M

omit [Fintype ι] [DecidableEq ι] in
lemma mem_chords_of_mem_chordList {i : ι} {T : Chord} (h : T ∈ (d.arc i).chordList) :
    T ∈ d.S.chords := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  exact (d.steps_valid i s hs).1

omit [Fintype ι] [DecidableEq ι] in
lemma light_add_heavy (s : Finset ι) (M : ℕ) (i : ι) :
    d.light s M i + d.heavy s M i = (d.arc i).length := by
  set X := d.S.chords.filter (· ∈ (d.arc i).chordList)
  have hX : X.card = (d.arc i).length := by
    have : X = (d.arc i).chordList.toFinset := by
      ext T
      simp only [X, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨d.mem_chords_of_mem_chordList h, h⟩⟩
    rw [this, List.toFinset_card_of_nodup (show (d.arc i).chordList.Nodup from d.nodup i)]
    simp [Arc.chordList, Arc.length]
  rw [← hX, ← Finset.card_filter_add_card_filter_not (p := fun T => d.cnt s T < M)]
  unfold light heavy
  simp only [X, Finset.filter_filter, not_lt]

omit [Fintype ι] in
lemma weight_erase {s : Finset ι} {i : ι} (hi : i ∈ s) (M : ℕ) :
    d.weight (s.erase i) M + d.light s M i ≤ d.weight s M := by
  unfold weight light
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro T _
  have hc : d.cnt s T = d.cnt (s.erase i) T + if T ∈ (d.arc i).chordList then 1 else 0 := by
    unfold cnt
    rw [Finset.filter_erase]
    split_ifs with h
    · have hm : i ∈ s.filter fun i => T ∈ (d.arc i).chordList := Finset.mem_filter.2 ⟨hi, h⟩
      rw [Finset.card_erase_of_mem hm]
      have := Finset.card_pos.2 ⟨i, hm⟩
      omega
    · rw [Finset.erase_eq_of_notMem (by simp [h])]
      simp
  rw [hc]
  by_cases hT : T ∈ (d.arc i).chordList <;>
    simp only [hT, true_and, false_and, ↓reduceIte, Nat.min_def, add_zero] <;>
    split_ifs <;> omega

omit [Fintype ι] [DecidableEq ι] in
lemma weight_le (s : Finset ι) (M : ℕ) : d.weight s M ≤ M * d.S.chords.card := by
  unfold weight
  calc ∑ T ∈ d.S.chords, min (d.cnt s T) M ≤ ∑ _T ∈ d.S.chords, M :=
        Finset.sum_le_sum fun T _ => min_le_right _ _
    _ = M * d.S.chords.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The contradiction in the proof of Theorem 8.2.** If every arc of a nonempty family `s`
crosses fewer than `λ|C|` chords of weight `< 2n - 1`, Property `P(λ, n)` fails. -/
theorem no_heavy_family {lam : ℝ} {n : ℕ} (hP : d.PropertyP lam n) (hn : 1 ≤ n) (h1 : lam < 1)
    {s : Finset ι} (hs : s.Nonempty)
    (hA : ∀ i ∈ s, (d.light s (2 * n - 1) i : ℝ) < lam * (d.arc i).length) : False := by
  set M := 2 * n - 1 with hM
  -- every arc of `s` crosses a chord of weight `M`
  have hheavy : ∀ i ∈ s, ∃ st ∈ (d.arc i).steps, M ≤ d.cnt s st.chord := by
    intro i hi
    have hlh := d.light_add_heavy s M i
    have hpos : 0 < d.heavy s M i := by
      by_contra h0
      have e : (d.light s M i : ℝ) = (d.arc i).length := by
        have : d.light s M i = (d.arc i).length := by omega
        exact_mod_cast this
      have := hA i hi
      rw [e] at this
      have hl : (0 : ℝ) ≤ (d.arc i).length := Nat.cast_nonneg _
      nlinarith
    obtain ⟨T, hT⟩ := Finset.card_pos.1 hpos
    obtain ⟨-, hTc, hTM⟩ := Finset.mem_filter.1 hT
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hTc
    exact ⟨st, hst, hTM⟩
  -- the subarcs from the first to the last chord of weight `M`
  have hspan : ∀ i, ∃ A D B : List Step, (d.arc i).steps = A ++ D ++ B ∧
      (i ∈ s → D ≠ [] ∧ (∀ v R, D = v :: R → M ≤ d.cnt s v.chord) ∧
        (∀ R v, D = R ++ [v] → M ≤ d.cnt s v.chord) ∧
        ∀ a ∈ (d.arc i).steps, M ≤ d.cnt s a.chord → a ∈ D) ∧ (i ∉ s → D = []) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨A, D, B, h1, h2, h3, h4, h5⟩ :=
        exists_span (fun st : Step => M ≤ d.cnt s st.chord) _ (hheavy i hi)
      exact ⟨A, D, B, h1, fun _ => ⟨h2, h3, h4, h5⟩, fun h => absurd hi h⟩
    · exact ⟨[], [], (d.arc i).steps, by simp, fun h => absurd h hi, fun _ => rfl⟩
  choose A D B hABD hDs hDn using hspan
  -- the design of the subarcs, and its maximal extension (Lemma 8.3)
  set r := d.reduce A D B hABD with hr
  obtain ⟨i0, hi0⟩ := hs
  have hTne : r.S.chords.Nonempty := by
    obtain ⟨u, Q, hQ⟩ := List.exists_cons_of_ne_nil (hDs i0 hi0).1
    exact ⟨u.chord, mem_subChords (by rw [hQ]; exact List.mem_cons_self)⟩
  obtain ⟨r', hr'S, hr'⟩ := r.exists_maximal hTne
  set S' := r.S with hS'
  have hv' : ∀ k, S'.ArcValid (r'.arc k) := fun k => by rw [← hr'S]; exact r'.valid k
  have hext : ∀ k, ∃ P Q, (r'.arc k).steps = P ++ D k ++ Q := fun k => by
    obtain ⟨P, Q, h, -⟩ := (hr' k).1
    exact ⟨P, Q, h⟩
  have hne : ∀ k, (r'.arc k).steps ≠ [] := fun k => (hr' k).2.1
  have hsrcL : ∀ k, S'.IsLeaf (r'.arc k).src := fun k => (hr' k).2.2.1
  have hendL : ∀ k, S'.IsLeaf (S'.endRegion (r'.arc k)) := fun k => (hr' k).2.2.2.1
  have hse : ∀ k, (r'.arc k).src ≠ S'.endRegion (r'.arc k) := fun k => (hr' k).2.2.2.2
  -- the chord of a peripheral half-disk has weight `M`
  have heavyLeaf : ∀ E V, S'.IsLeaf E → V ∈ S'.boundary E → M ≤ d.cnt s V := by
    intro E V hE hV
    have hVT : V ∈ subChords D := (Finset.mem_filter.1 hV).1
    obtain ⟨j, u, hu, rfl⟩ := exists_of_mem_subChords hVT
    have hj : j ∈ s := by
      by_contra hj
      rw [hDn j hj] at hu
      simp at hu
    have rv := r.valid j
    have hval : ∀ st : Step, st ∈ (r.arc j).steps → st.Valid S' := fun st hst => rv.2.2.2 st hst
    rcases ChordSystem.side hV rfl with h | h
    · obtain ⟨Q, hQ⟩ :=
        ChordSystem.eq_cons_of_isLeaf_before rv.2.1 hval rv.2.2.1 hu (by rw [h]; exact hE)
      exact (hDs j hj).2.1 u Q hQ
    · obtain ⟨P, hP⟩ :=
        ChordSystem.eq_concat_of_isLeaf_after rv.2.1 hval rv.2.2.1 hu (by rw [h]; exact hE)
      exact (hDs j hj).2.2.1 P u hP
  -- the graph on the half-cells of the ends of the arcs
  obtain ⟨a, ha⟩ : ∃ a : ι → ℤ, ∀ k, a k = half (firstKey (r'.arc k).steps) := ⟨_, fun k => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ι → ℤ, ∀ k, b k = half (lastKey (r'.arc k).steps) := ⟨_, fun k => rfl⟩
  have hends := fun k => ChordSystem.ends_cell (hv' k) (hne k)
  set Vtx : Finset ℤ := s.biUnion fun k => {a k, b k} with hVtx
  have memV : ∀ k ∈ s, a k ∈ Vtx ∧ b k ∈ Vtx := fun k hk =>
    ⟨Finset.mem_biUnion.2 ⟨k, hk, by simp⟩, Finset.mem_biUnion.2 ⟨k, hk, by simp⟩⟩
  set adj : ℤ → ℤ → Prop := fun x y => ∃ k ∈ s, (x = a k ∧ y = b k) ∨ (x = b k ∧ y = a k)
    with hadj
  have hsymm : ∀ x ∈ Vtx, ∀ y ∈ Vtx, adj x y → adj y x := by
    rintro x - y - ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨k, hk, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨k, hk, Or.inl ⟨h2, h1⟩⟩
  have hab : ∀ k, a k ≠ b k := by
    intro k h
    obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩⟩ := hends k
    rw [ha, hb, e1, e2] at h
    exact hse k (ChordSystem.cell_inj c1 c2 h)
  have hirr : ∀ x ∈ Vtx, ¬ adj x x := by
    rintro x - ⟨k, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hab k (h1.symm.trans h2)
    · exact hab k (h2.symm.trans h1)
  -- an arc does not cross the end chords of an arc with different ends
  have avoid : ∀ k k', (a k ≠ a k' ∧ a k ≠ b k' ∧ b k ≠ a k' ∧ b k ≠ b k') →
      (∀ t ∈ (r'.arc k').steps, t.chord ≠ ((r'.arc k).steps.head (hne k)).chord) ∧
      (∀ t ∈ (r'.arc k').steps, t.chord ≠ ((r'.arc k).steps.getLast (hne k)).chord) := by
    intro k k' hd
    obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩⟩ := hends k
    constructor
    · intro t ht htc
      rcases ChordSystem.touch (hv' k') ht (hsrcL k) (ChordSystem.side c1 htc) with
        ⟨-, h⟩ | ⟨-, h⟩
      · exact hd.1 (by rw [ha, ha, e1, h, htc])
      · exact hd.2.1 (by rw [ha, hb, e1, h, htc])
    · intro t ht htc
      rcases ChordSystem.touch (hv' k') ht (hendL k) (ChordSystem.side c2 htc) with
        ⟨-, h⟩ | ⟨-, h⟩
      · exact hd.2.2.1 (by rw [hb, ha, e2, h, htc])
      · exact hd.2.2.2 (by rw [hb, hb, e2, h, htc])
  -- edges do not interleave
  have hnc : ∀ x ∈ Vtx, ∀ y ∈ Vtx, ∀ z ∈ Vtx, ∀ w ∈ Vtx, adj x y → adj z w →
      ¬ (x < z ∧ z < y ∧ y < w) := by
    rintro x - y - z - w - ⟨k, -, hxy⟩ ⟨k', -, hzw⟩ hlt
    have hkk : k ≠ k' := by
      rintro rfl
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hzw with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have d1 : a k ≠ a k' ∧ a k ≠ b k' ∧ b k ≠ a k' ∧ b k ≠ b k' := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hzw with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have d2 : a k' ≠ a k ∧ a k' ≠ b k ∧ b k' ≠ a k ∧ b k' ≠ b k :=
      ⟨d1.1.symm, d1.2.2.1.symm, d1.2.1.symm, d1.2.2.2.symm⟩
    apply r'.ends_noncross hkk (hne k) (hne k') (avoid k k' d1).1 (avoid k k' d1).2
      (avoid k' k d2).1 (avoid k' k d2).2
    refine crosses_of_halves (a := x) (b := y) (c := z) (d := w) ?_ ?_ hlt
    · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(ha k).symm.trans h1.symm, (hb k).symm.trans h2.symm⟩
      · exact Or.inr ⟨(ha k).symm.trans h2.symm, (hb k).symm.trans h1.symm⟩
    · rcases hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(ha k').symm.trans h1.symm, (hb k').symm.trans h2.symm⟩
      · exact Or.inr ⟨(ha k').symm.trans h2.symm, (hb k').symm.trans h1.symm⟩
  -- every peripheral half-disk is joined to three others
  have nbrs : ∀ E V, S'.IsLeaf E → V ∈ S'.boundary E → ∃ x ∈ Vtx, ∃ y ∈ Vtx, ∃ z ∈ Vtx,
      adj (cell V E) x ∧ adj (cell V E) y ∧ adj (cell V E) z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro E V hE hV
    set G := s.filter fun k => V ∈ (d.arc k).chordList with hG
    have hGc : M ≤ G.card := heavyLeaf E V hE hV
    -- the arcs of `G` have an end in `E`
    have hGend : ∀ k ∈ G, ((r'.arc k).src = E ∧ a k = cell V E) ∨
        (S'.endRegion (r'.arc k) = E ∧ b k = cell V E) := by
      intro k hk
      obtain ⟨hks, hkV⟩ := Finset.mem_filter.1 hk
      obtain ⟨w, hw, hwV⟩ := List.mem_map.1 hkV
      have hwD : w ∈ D k := (hDs k hks).2.2.2 w hw (by rw [hwV]; exact hGc)
      obtain ⟨P, Q, hPQ⟩ := hext k
      have hwE : w ∈ (r'.arc k).steps := by rw [hPQ]; simp [hwD]
      rcases ChordSystem.touch (hv' k) hwE hE (ChordSystem.side hV hwV) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by rw [ha, h2, hwV]⟩
      · exact Or.inr ⟨h1, by rw [hb, h2, hwV]⟩
    -- the other end
    obtain ⟨R, hR⟩ : ∃ R : ι → Finset Chord, ∀ k, R k =
        if (r'.arc k).src = E then S'.endRegion (r'.arc k) else (r'.arc k).src :=
      ⟨_, fun k => rfl⟩
    obtain ⟨oc, hoc⟩ : ∃ oc : ι → ℤ, ∀ k, oc k = if (r'.arc k).src = E then b k else a k :=
      ⟨_, fun k => rfl⟩
    have hocA : ∀ k ∈ G, adj (cell V E) (oc k) ∧ oc k ∈ Vtx := by
      intro k hk
      have hks := (Finset.mem_filter.1 hk).1
      rcases hGend k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hoc]
        simp only [h1, ↓reduceIte]
        exact ⟨⟨k, hks, Or.inl ⟨h2.symm, rfl⟩⟩, (memV k hks).2⟩
      · have : (r'.arc k).src ≠ E := fun h => hse k (h.trans h1.symm)
        rw [hoc]
        simp only [this, ↓reduceIte]
        exact ⟨⟨k, hks, Or.inr ⟨h2.symm, rfl⟩⟩, (memV k hks).1⟩
    have hocR : ∀ k, ∃ W ∈ S'.boundary (R k), oc k = cell W (R k) := by
      intro k
      obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩⟩ := hends k
      rw [hR, hoc]
      split_ifs
      · exact ⟨_, c2, by rw [hb, e2]⟩
      · exact ⟨_, c1, by rw [ha, e1]⟩
    -- at most `n - 1` arcs of `G` end in the same half-disk
    have hfib : ∀ R0 ∈ G.image R, (G.filter fun k => R k = R0).card ≤ n - 1 := by
      intro R0 _
      by_contra hbig
      push Not at hbig
      set F := G.filter fun k => R k = R0 with hF
      have hFn : n ≤ F.card := by omega
      have hFG : ∀ k ∈ F, k ∈ G ∧ R k = R0 := fun k hk => Finset.mem_filter.1 hk
      -- the arcs oriented from `E`
      obtain ⟨O, hO⟩ : ∃ O : ι → Arc, ∀ k, O k =
          if (r'.arc k).src = E then r'.arc k else (r'.arc k).rev S' := ⟨_, fun k => rfl⟩
      have hOv : ∀ k, S'.ArcValid (O k) := by
        intro k
        rw [hO]
        split_ifs
        · exact hv' k
        · exact ChordSystem.arcValid_rev (hv' k)
      have hOsrc : ∀ k ∈ G, (O k).src = E := by
        intro k hk
        rw [hO]
        split_ifs with h
        · exact h
        · rcases hGend k hk with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 h
          · exact h1
      have hOend : ∀ k ∈ F, S'.endRegion (O k) = R0 := by
        intro k hk
        rw [← (hFG k hk).2, hR, hO]
        split_ifs with h
        · rfl
        · exact ChordSystem.endRegion_rev (hv' k).2.1
      -- they all cross the same chords (the regions form a tree)
      have hX : ∀ k ∈ F, ∀ k' ∈ F, (O k).chordList = (O k').chordList := by
        intro k hk k' hk'
        have v := hOv k
        have v' := hOv k'
        have s1 := hOsrc k (hFG k hk).1
        have s2 := hOsrc k' (hFG k' hk').1
        have w : S'.IsWalk E (O k).steps := by rw [← s1]; exact v.2.1
        have w' : S'.IsWalk E (O k').steps := by rw [← s2]; exact v'.2.1
        have e1 : S'.lastRegion E (O k).steps = R0 := by rw [← s1]; exact hOend k hk
        have e2 : S'.lastRegion E (O k').steps = R0 := by rw [← s2]; exact hOend k' hk'
        exact ChordSystem.map_chord_eq_of_lastRegion_eq w w' (fun st h => v.2.2.2 st h)
          (fun st h => v'.2.2.2 st h) v.2.2.1 v'.2.2.1 (e1.trans e2.symm)
      -- the oriented subarcs are prefixes of the common chord list
      obtain ⟨Y, hY⟩ : ∃ Y : ι → List Chord, ∀ k, Y k = if (r'.arc k).src = E then
          (D k).map Step.chord else ((D k).map Step.chord).reverse := ⟨_, fun k => rfl⟩
      have hYp : ∀ k ∈ F, Y k <+: (O k).chordList := by
        intro k hk
        have hkG := (hFG k hk).1
        obtain ⟨hks, hkV⟩ := Finset.mem_filter.1 hkG
        obtain ⟨w, hw, hwV⟩ := List.mem_map.1 hkV
        have hwD : w ∈ D k := (hDs k hks).2.2.2 w hw (by rw [hwV]; exact hGc)
        have hVD : V ∈ (D k).map Step.chord := hwV ▸ List.mem_map_of_mem hwD
        have hVY : V ∈ Y k := by
          rw [hY]
          split_ifs
          · exact hVD
          · exact List.mem_reverse.2 hVD
        obtain ⟨P, Q, hPQ⟩ := hext k
        have base : (D k).map Step.chord <:+: (r'.arc k).chordList :=
          ⟨P.map Step.chord, Q.map Step.chord, by simp [Arc.chordList, hPQ]⟩
        have hinf : Y k <:+: (O k).chordList := by
          rw [hY, hO]
          split_ifs
          · exact base
          · rw [ChordSystem.chordList_rev]
            exact base.reverse
        have v := hOv k
        have hne' : (O k).steps ≠ [] := by
          rw [hO]
          split_ifs
          · exact hne k
          · simpa [Arc.rev, revSteps] using hne k
        obtain ⟨u, U, hU⟩ := List.exists_cons_of_ne_nil hne'
        have hub : S'.before u = E := by
          have := v.2.1
          rw [hU] at this
          rw [← hOsrc k hkG]
          exact this.1
        have huc : u.chord ∈ S'.chords := (v.2.2.2 u (by rw [hU]; exact List.mem_cons_self)).1
        have huV : u.chord = V :=
          hE.eq (by rw [← hub]; exact ChordSystem.chord_mem_boundary_before huc) hV
        exact prefix_of_infix v.2.2.1 hinf hVY (X' := U.map Step.chord)
          (by simp [Arc.chordList, hU, huV])
      -- so the subarcs, ordered by length, are parallel
      have hpar : ∀ k ∈ F, ∀ k' ∈ F, (D k).length ≤ (D k').length →
          Parallel ((D k).map Step.chord) ((D k').map Step.chord) := by
        intro k hk k' hk' hle T hT
        have p1 := hYp k hk
        have p2 := hYp k' hk'
        rw [hX k hk k' hk'] at p1
        have hlen : (Y k).length ≤ (Y k').length := by
          rw [hY, hY]
          split_ifs <;> simpa using hle
        have pre := List.prefix_of_prefix_length_le p1 p2 hlen
        have hTY : T ∈ Y k := by
          rw [hY]
          split_ifs
          · exact hT
          · exact List.mem_reverse.2 hT
        have := pre.subset hTY
        rw [hY] at this
        split_ifs at this
        · exact this
        · exact List.mem_reverse.1 this
      -- sort `F` by the lengths of the subarcs
      set L := F.toList.mergeSort (fun x y => decide ((D x).length ≤ (D y).length)) with hL
      have hLp : L.Pairwise (fun x y => decide ((D x).length ≤ (D y).length) = true) :=
        List.pairwise_mergeSort
          (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
          (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
      have hLn : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList F)
      have hLl : L.length = F.card := by rw [hL, List.length_mergeSort, Finset.length_toList]
      have hLm : ∀ x ∈ L, x ∈ F := fun x hx => by
        rw [hL, List.mem_mergeSort, Finset.mem_toList] at hx
        exact hx
      let C : Fin n → ι := fun j => L[j.1]'(by have := j.2; omega)
      have hCF : ∀ j, C j ∈ F := fun j => hLm _ (List.getElem_mem _)
      have hCinj : Function.Injective C := fun j j' h => Fin.ext (hLn.getElem_inj_iff.1 h)
      apply hP C hCinj (fun j => (D (C j)).map Step.chord)
      · intro j
        exact ⟨(A (C j)).map Step.chord, (B (C j)).map Step.chord,
          by simp [Arc.chordList, hABD (C j)]⟩
      · intro j
        have hks : C j ∈ s := (Finset.mem_filter.1 (hFG _ (hCF j)).1).1
        have h1 := hA _ hks
        have h2 := d.light_add_heavy s M (C j)
        have h3 : d.heavy s M (C j) ≤ (D (C j)).length := by
          unfold heavy
          calc _ ≤ ((D (C j)).map Step.chord).toFinset.card := by
                apply Finset.card_le_card
                intro T hT
                obtain ⟨-, hTc, hTM⟩ := Finset.mem_filter.1 hT
                obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hTc
                exact List.mem_toFinset.2 (List.mem_map_of_mem ((hDs _ hks).2.2.2 w hw hTM))
            _ ≤ _ := List.toFinset_card_le _
            _ = _ := List.length_map _
        rw [List.length_map]
        have e : (d.light s M (C j) : ℝ) + (d.heavy s M (C j) : ℝ) = (d.arc (C j)).length := by
          exact_mod_cast h2
        have e3 : (d.heavy s M (C j) : ℝ) ≤ (D (C j)).length := by exact_mod_cast h3
        linarith
      · intro k hk
        have := List.pairwise_iff_getElem.1 hLp k (k + 1) (by omega) (by omega) (by omega)
        simp only [decide_eq_true_eq] at this
        exact hpar _ (hCF _) _ (hCF _) this
    have hcard := Finset.card_le_mul_card_image_of_maps_to
      (fun k hk => Finset.mem_image_of_mem R hk) (n - 1) hfib
    have h3 : 2 < (G.image R).card := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left (n - 1) h
      omega
    obtain ⟨R1, hR1, R2, hR2, R3, hR3, h12, h13, h23⟩ := Finset.two_lt_card.1 h3
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.1 hR1
    obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.1 hR2
    obtain ⟨k3, hk3, rfl⟩ := Finset.mem_image.1 hR3
    have dist : ∀ k k', R k ≠ R k' → oc k ≠ oc k' := by
      intro k k' hkk h
      obtain ⟨W, hW, e⟩ := hocR k
      obtain ⟨W', hW', e'⟩ := hocR k'
      rw [e, e'] at h
      exact hkk (ChordSystem.cell_inj hW hW' h)
    exact ⟨oc k1, (hocA k1 hk1).2, oc k2, (hocA k2 hk2).2, oc k3, (hocA k3 hk3).2,
      (hocA k1 hk1).1, (hocA k2 hk2).1, (hocA k3 hk3).1, dist _ _ h12, dist _ _ h13,
      dist _ _ h23⟩
  -- the outerplanar graph has a vertex with at most two neighbours: contradiction
  have hVne : Vtx.Nonempty := ⟨a i0, (memV i0 hi0).1⟩
  obtain ⟨v, hv, hdeg⟩ := exists_le_two_neighbours Vtx hVne adj hsymm hirr hnc
  obtain ⟨k, hk, hvk⟩ : ∃ k ∈ s, v = a k ∨ v = b k := by
    rw [hVtx, Finset.mem_biUnion] at hv
    obtain ⟨k, hk, hv⟩ := hv
    exact ⟨k, hk, by simpa using hv⟩
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩⟩ := hends k
  rcases hvk with rfl | rfl
  · obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, n1, n2, n3⟩ := nbrs _ _ (hsrcL k) c1
    rw [← e1, ← ha] at h1 h2 h3
    rcases hdeg x hx y hy z hz h1 h2 h3 with h | h | h <;> contradiction
  · obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, n1, n2, n3⟩ := nbrs _ _ (hendL k) c2
    rw [← e2, ← hb] at h1 h2 h3
    rcases hdeg x hx y hy z hz h1 h2 h3 with h | h | h <;> contradiction

/-- The weight inequality `λ ℓ ≤ ν` for every set of arcs, by induction on the set. -/
theorem lam_mul_sum_le_weight {lam : ℝ} {n : ℕ} (hP : d.PropertyP lam n) (h1 : lam < 1) (hn : 1 ≤ n) (s : Finset ι) :
    lam * (∑ i ∈ s, ((d.arc i).length : ℝ)) ≤ d.weight s (2 * n - 1) := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hA : ∃ i ∈ s, lam * (d.arc i).length ≤ d.light s (2 * n - 1) i
  · obtain ⟨i, hi, hl⟩ := hA
    have ih' := ih (s.erase i) (Finset.erase_ssubset hi)
    have hw : ((d.weight (s.erase i) (2 * n - 1) + d.light s (2 * n - 1) i : ℕ) : ℝ) ≤
        d.weight s (2 * n - 1) := by exact_mod_cast d.weight_erase hi _
    push_cast at hw
    rw [← Finset.add_sum_erase s _ hi, mul_add]
    linarith
  · push Not at hA
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact (d.no_heavy_family hP hn h1 hs hA).elim

/-- **Theorem 8.2.** For `0 < λ < 1`, a design with Property `P(λ, n)` satisfies
`ℓ(Q) ≤ c(λ, n) · #T` with `c(λ, n) = (2n - 1)/λ`. -/
theorem theorem_8_2 {lam : ℝ} {n : ℕ} (h0 : 0 < lam) (h1 : lam < 1) (hP : d.PropertyP lam n) :
    (d.totalLength : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) / lam * d.S.chords.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hP Fin.elim0 (fun a => a.elim0) Fin.elim0 (fun k => k.elim0) (fun k => k.elim0)
      (fun k h => absurd h (Nat.not_lt_zero _))).elim
  have hk := d.lam_mul_sum_le_weight hP h1 hn Finset.univ
  have hw : (d.weight Finset.univ (2 * n - 1) : ℝ) ≤
      ((2 * n - 1 : ℕ) : ℝ) * d.S.chords.card := by exact_mod_cast d.weight_le _ _
  rw [totalLength, Nat.cast_sum, div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith

end Design

/-- **Theorem 8.2**, as stated in the paper: for `λ ∈ (0, 1)` and `n` there is a constant
`c = c(λ, n)` such that `ℓ(Q) ≤ c · #T` for every design with Property `P(λ, n)`. -/
theorem exists_const (lam : ℝ) (n : ℕ) (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ c : ℝ, ∀ {ι : Type*} [Fintype ι] (d : Design ι), d.PropertyP lam n →
      (d.totalLength : ℝ) ≤ c * d.S.chords.card :=
  ⟨((2 * n - 1 : ℕ) : ℝ) / lam, fun d hP => by classical exact d.theorem_8_2 h0 h1 hP⟩

end BurnsideDehn.Designs
