/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Designs.Face

/-!
# Designs in a disk: maximal extensions (Lemma 8.3)

Lemma 8.3 of Ol'shanskii (arXiv:1710.00550): the arcs of a design can be extended, keeping a
design, until every arc starts and ends in peripheral half-disks (`Design.exists_maximal`); the two
ends of such an arc lie in different peripheral half-disks, and such an arc cannot be extended
further (`ChordSystem.Extends.eq_of_isLeaf`).

An arc `C'` *extends* `C` (`ChordSystem.Extends`) if the crossings of `C` form a contiguous part of
the crossings of `C'`, and `C'` passes through the region where `C` starts (this matters only for
an arc without crossings).

The extension step is the paper's: an end of an arc lying in a region which is not a peripheral
half-disk can be joined, inside that region and avoiding the other arcs, to a chord on its
boundary different from the last chord crossed (`Face.lean`); the arc is then extended across that
chord. Since the chord system is a tree of regions, the arc never returns to a chord it crossed.
Extending the other end is the same after reversing the arcs (`Design.reverse`).
-/

namespace BurnsideDehn.Designs

/-- The arc `C` run backwards. -/
def Arc.rev (S : ChordSystem) (C : Arc) : Arc := ⟨S.lastRegion C.src C.steps, revSteps C.steps⟩

/-- The arc `C'` extends the arc `C`: the crossings of `C` form a contiguous part of those of `C'`,
and `C'` passes through the region where `C` starts. -/
def ChordSystem.Extends (S : ChordSystem) (C C' : Arc) : Prop :=
  ∃ P Q, C'.steps = P ++ C.steps ++ Q ∧ S.lastRegion C'.src P = C.src

namespace ChordSystem

variable {S : ChordSystem}

lemma isRegion_after {s : Step} (hs : s.chord ∈ S.chords) : S.IsRegion (S.after s) := by
  unfold IsRegion after
  right
  refine ⟨s.chord, hs, ?_⟩
  split_ifs <;> simp

lemma isRegion_lastRegion : ∀ {E : Finset Chord} {l : List Step}, S.IsRegion E →
    (∀ s ∈ l, s.chord ∈ S.chords) → S.IsRegion (S.lastRegion E l)
  | _, [], h, _ => h
  | _, s :: l, _, hl => by
    rw [lastRegion_cons]
    exact isRegion_lastRegion (isRegion_after (hl s List.mem_cons_self))
      (fun t ht => hl t (List.mem_cons_of_mem _ ht))

lemma Extends.refl (C : Arc) : S.Extends C C := ⟨[], [], by simp, rfl⟩

lemma Extends.trans {C C' C'' : Arc} (h : S.Extends C C') (h' : S.Extends C' C'') :
    S.Extends C C'' := by
  obtain ⟨P, Q, h1, h2⟩ := h
  obtain ⟨P', Q', h1', h2'⟩ := h'
  refine ⟨P' ++ P, Q ++ Q', by rw [h1', h1]; simp, ?_⟩
  rw [lastRegion_append, h2', h2]

/-- Appending crossings at the end extends an arc. -/
lemma extends_append (C : Arc) (Q : List Step) : S.Extends C ⟨C.src, C.steps ++ Q⟩ :=
  ⟨[], Q, by simp, rfl⟩

lemma arcValid_rev {C : Arc} (h : S.ArcValid C) : S.ArcValid (C.rev S) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨isRegion_lastRegion h1 (fun s hs => (h4 s hs).1), (isWalk_revSteps h2).1, ?_, ?_⟩
  · simp only [Arc.chordList, Arc.rev, map_chord_revSteps, List.nodup_reverse]
    exact h3
  · intro s hs
    have := h4 _ (mem_revSteps.1 hs)
    simpa using this

lemma rev_rev {C : Arc} (h : S.IsWalk C.src C.steps) : (C.rev S).rev S = C := by
  obtain ⟨E, l⟩ := C
  simp only [Arc.rev, revSteps_revSteps, (isWalk_revSteps h).2]

lemma endRegion_rev {C : Arc} (h : S.IsWalk C.src C.steps) : S.endRegion (C.rev S) = C.src :=
  (isWalk_revSteps h).2

lemma chordList_rev (C : Arc) : (C.rev S).chordList = C.chordList.reverse :=
  map_chord_revSteps _

lemma Extends.rev {C C' : Arc} (hw : S.IsWalk C'.src C'.steps) (h : S.Extends C C') :
    S.Extends (C.rev S) (C'.rev S) := by
  obtain ⟨P, Q, h1, h2⟩ := h
  refine ⟨revSteps Q, revSteps P, by simp [Arc.rev, h1, revSteps_append], ?_⟩
  rw [h1] at hw
  have hQ : S.IsWalk (S.lastRegion C'.src (P ++ C.steps)) Q := (isWalk_append.1 hw).2
  have := (isWalk_revSteps hQ).2
  simp only [Arc.rev, h1]
  rw [lastRegion_append, lastRegion_append] at *
  rw [h2] at this ⊢
  exact this

/-- A nonempty arc whose two ends lie in peripheral half-disks cannot be extended. -/
lemma Extends.eq_of_isLeaf {C C' : Arc} (h : S.Extends C C') (hv : S.ArcValid C')
    (hne : C.steps ≠ []) (h1 : S.IsLeaf C.src) (h2 : S.IsLeaf (S.endRegion C)) : C' = C := by
  obtain ⟨P, Q, hPQ, hsrc⟩ := h
  obtain ⟨-, hw, hn, hval⟩ := hv
  have hval' : ∀ s ∈ C'.steps, s.Valid S := fun s hs => hval s hs
  unfold Arc.chordList at hn
  rw [hPQ] at hw hn hval'
  have hwC : S.IsWalk C.src C.steps := by
    have := hw.infix
    rwa [hsrc] at this
  obtain ⟨a, A, hA⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨B, b, hB⟩ := (List.eq_nil_or_concat C.steps).resolve_left hne
  rw [List.concat_eq_append] at hB
  have hP : P = [] := by
    by_contra hP
    obtain ⟨P0, p, rfl⟩ := (List.eq_nil_or_concat P).resolve_left hP
    have hp : S.after p = C.src := by
      have := hsrc
      simpa [List.concat_eq_append] using this
    have ha : S.before a = C.src := by
      rw [hA] at hwC
      exact hwC.1
    have hpv := hval' p (by simp)
    have hav := hval' a (by simp [hA])
    have e1 := chord_mem_boundary_after (S := S) hpv.1
    have e2 := chord_mem_boundary_before (S := S) hav.1
    rw [hp] at e1
    rw [ha] at e2
    have heq := h1.eq e1 e2
    rw [hA] at hn
    refine chord_ne_of_sublist hn ?_ heq
    simp only [List.concat_eq_append, List.append_assoc, List.cons_append]
    exact List.sublist_append_of_sublist_right
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have hQ : Q = [] := by
    by_contra hQ
    obtain ⟨q, Q0, rfl⟩ := List.exists_cons_of_ne_nil hQ
    have hb : S.after b = S.endRegion C := by
      unfold endRegion
      rw [hB, lastRegion_concat]
    have hq : S.before q = S.after b := by
      rw [hP, hB] at hw
      have := (isWalk_append.1 hw).2
      simpa using this.1
    have hbv := hval' b (by simp [hB])
    have hqv := hval' q (by simp)
    have e1 := chord_mem_boundary_after (S := S) hbv.1
    have e2 := chord_mem_boundary_before (S := S) hqv.1
    rw [hb] at e1
    rw [hq, hb] at e2
    have heq := h2.eq e1 e2
    rw [hB, hP] at hn
    refine chord_ne_of_sublist hn ?_ heq
    simp only [List.nil_append, List.append_assoc, List.cons_append]
    exact List.sublist_append_of_sublist_right
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
  obtain ⟨E', l'⟩ := C'
  obtain ⟨E, l⟩ := C
  simp only [hP, hQ, List.nil_append, List.append_nil] at hPQ hsrc
  simp only [hPQ, Arc.mk.injEq, and_true]
  exact hsrc

end ChordSystem

namespace Design

variable {ι : Type*}

/-- Replace one arc of a design. -/
def replace [DecidableEq ι] (d : Design ι) (i : ι) (C : Arc) (hv : d.S.ArcValid C)
    (hd : ∀ j, j ≠ i → ∀ s ∈ C.steps, ∀ s' ∈ (d.arc j).steps, s.chord = s'.chord →
      s.pos ≠ s'.pos)
    (hn : ∀ j, j ≠ i → ∀ e ∈ segs C.steps, ∀ e' ∈ segs (d.arc j).steps,
      d.S.after e.1 = d.S.after e'.1 →
        ¬ Crosses (segKey e) (segKey e') ∧ ¬ Crosses (segKey e') (segKey e)) :
    Design ι where
  S := d.S
  arc := Function.update d.arc i C
  valid j := by
    by_cases h : j = i
    · subst h
      simpa using hv
    · simpa [Function.update_of_ne h] using d.valid j
  distinct j k hjk := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_of_ne (Ne.symm hjk)]
      exact hd k (Ne.symm hjk)
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self, Function.update_of_ne hj]
        intro s hs s' hs' hc hp
        exact hd j hj s' hs' s hs hc.symm hp.symm
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact d.distinct j k hjk
  noncross j k hjk := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_of_ne (Ne.symm hjk)]
      intro e he e' he' hr
      exact (hn k (Ne.symm hjk) e he e' he' hr).1
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self, Function.update_of_ne hj]
        intro e he e' he' hr
        exact (hn j hj e' he' e he hr.symm).2
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact d.noncross j k hjk

@[simp] lemma replace_S [DecidableEq ι] (d : Design ι) (i : ι) (C : Arc) hv hd hn :
    (d.replace i C hv hd hn).S = d.S := rfl

lemma replace_arc [DecidableEq ι] (d : Design ι) (i : ι) (C : Arc) hv hd hn (j : ι) :
    (d.replace i C hv hd hn).arc j = if j = i then C else d.arc j := by
  simp only [replace, Function.update_apply]

/-- Run all arcs of a design backwards. -/
def reverse (d : Design ι) : Design ι where
  S := d.S
  arc i := (d.arc i).rev d.S
  valid i := ChordSystem.arcValid_rev (d.valid i)
  distinct i j hij s hs s' hs' := by
    have := d.distinct i j hij _ (mem_revSteps.1 hs) _ (mem_revSteps.1 hs')
    simpa using this
  noncross i j hij e he e' he' _ := by
    have h := d.noncross' hij (mem_segs_revSteps.1 he) (mem_segs_revSteps.1 he')
    simp only [segKey, Step.keyAfter_flip, Step.keyBefore_flip] at h
    unfold segKey
    rwa [crosses_swap_left, crosses_swap_right] at h

@[simp] lemma reverse_S (d : Design ι) : d.reverse.S = d.S := rfl

@[simp] lemma reverse_arc (d : Design ι) (i : ι) : d.reverse.arc i = (d.arc i).rev d.S := rfl

end Design

/-! ### Keys on the boundary of a region -/

/-- The half-cells of the boundary of the region `E`, seen from `E`. -/
def ChordSystem.Good (S : ChordSystem) (E : Finset Chord) (h : ℤ) : Prop :=
  ∃ U ∈ S.chords, (S.regionOut U = E ∧ h = 2 * U.1) ∨ (S.regionIn U = E ∧ h = 2 * U.1 + 1)

/-- A pair of keys, sorted. -/
def sortPair (p : ℚ × ℚ) : ℚ × ℚ := if p.1 ≤ p.2 then p else (p.2, p.1)

lemma crosses_sortPair_left {p q : ℚ × ℚ} : Crosses (sortPair p) q ↔ Crosses p q := by
  unfold sortPair
  split_ifs
  · rfl
  · exact crosses_swap_left

lemma crosses_sortPair_right {p q : ℚ × ℚ} : Crosses p (sortPair q) ↔ Crosses p q := by
  unfold sortPair
  split_ifs
  · rfl
  · exact crosses_swap_right

lemma sortPair_mem {p : ℚ × ℚ} {z : ℚ} :
    (z = (sortPair p).1 ∨ z = (sortPair p).2) ↔ (z = p.1 ∨ z = p.2) := by
  unfold sortPair
  split_ifs <;> simp only [or_comm]

lemma sortPair_lt {p : ℚ × ℚ} (h : p.1 ≠ p.2) : (sortPair p).1 < (sortPair p).2 := by
  unfold sortPair
  split_ifs with h'
  · exact lt_of_le_of_ne h' h
  · push Not at h'
    exact h'

lemma half_sortPair {p : ℚ × ℚ} (h : half p.1 ≠ half p.2) :
    half (sortPair p).1 ≠ half (sortPair p).2 := by
  unfold sortPair
  split_ifs
  · exact h
  · exact Ne.symm h

lemma not_crosses_of_iff {x y : ℚ} {p : ℚ × ℚ} (hp : p.1 < p.2)
    (h : (p.1 < x ∧ x < p.2) ↔ (p.1 < y ∧ y < p.2)) : ¬ Crosses (x, y) p := by
  have e : ∀ z, Between p.1 p.2 z ↔ (p.1 < z ∧ z < p.2) := by
    intro z
    unfold Between
    constructor
    · rintro (h | ⟨a, b⟩)
      · exact h
      · linarith
    · exact Or.inl
  unfold Crosses
  simp only [e, h, _root_.xor_self, not_false_eq_true]

lemma half_lt_of_isKey {S : ChordSystem} {s : Step} (hs : s.Valid S) {k : ℚ} (hk : s.IsKey k) :
    ((half k : ℤ) : ℚ) < 2 * k := by
  obtain ⟨-, h0, h1⟩ := hs
  have ho : ((half (outKey s.chord s.pos) : ℤ) : ℚ) < 2 * outKey s.chord s.pos := by
    rw [half_outKey h0 h1]
    push_cast
    unfold outKey
    linarith
  have hi : ((half (inKey s.chord s.pos) : ℤ) : ℚ) < 2 * inKey s.chord s.pos := by
    rw [half_inKey h0 h1]
    push_cast
    unfold inKey
    linarith
  rcases hk with rfl | rfl <;> simp only [Step.keyBefore, Step.keyAfter] <;> split_ifs <;>
    assumption

lemma isKey_of_eq {s s' : Step} (hc : s.chord = s'.chord) (hp : s.pos = s'.pos) :
    s.IsKey s'.keyBefore := by
  unfold Step.IsKey Step.keyBefore Step.keyAfter
  rw [hc, hp]
  cases s.inward <;> cases s'.inward <;> simp

namespace ChordSystem

variable {S : ChordSystem}

lemma good_eq {E : Finset Chord} {U : Chord} {h : ℤ} (hU : U ∈ S.chords)
    (hg : (S.regionOut U = E ∧ h = 2 * U.1) ∨ (S.regionIn U = E ∧ h = 2 * U.1 + 1)) :
    h = if U ∈ E then 2 * U.1 + 1 else 2 * U.1 := by
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [self_not_mem_regionOut U]
  · simp [self_mem_regionIn hU]

lemma good_keyAfter {s : Step} (hs : s.Valid S) : S.Good (S.after s) (half s.keyAfter) := by
  refine ⟨s.chord, hs.1, ?_⟩
  rw [Step.half_keyAfter hs]
  rcases before_after_cases (S := S) s with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]
    simp [self_mem_regionIn hs.1]
  · rw [h]
    simp

lemma good_keyBefore {s : Step} (hs : s.Valid S) : S.Good (S.before s) (half s.keyBefore) := by
  have := good_keyAfter (S := S) (s := s.flip) hs
  simpa [after_flip] using this

/-- A new crossing of the chord `U`, entered from the region `E` next to it at a given key. -/
lemma exists_step {E : Finset Chord} {U : Chord} {y : ℚ} (hU : U ∈ S.chords)
    (hg : (S.regionOut U = E ∧ half y = 2 * U.1) ∨ (S.regionIn U = E ∧ half y = 2 * U.1 + 1))
    (hy : ((half y : ℤ) : ℚ) < 2 * y) :
    ∃ s : Step, s.chord = U ∧ s.Valid S ∧ S.before s = E ∧ s.keyBefore = y := by
  have hy2 := lt_half_add_one y
  rcases hg with ⟨hE, hh⟩ | ⟨hE, hh⟩
  · rw [hh] at hy hy2
    push_cast at hy hy2
    refine ⟨⟨U, 2 * (y - U.1), true⟩, rfl, ⟨hU, by linarith, by linarith⟩, ?_, ?_⟩
    · simp [before, hE]
    · simp only [Step.keyBefore, ite_true, outKey]
      ring
  · rw [hh] at hy hy2
    push_cast at hy hy2
    refine ⟨⟨U, 2 * (U.1 + 1 - y), false⟩, rfl, ⟨hU, by linarith, by linarith⟩, ?_, ?_⟩
    · simp [before, hE]
    · simp only [Step.keyBefore, Bool.false_eq_true, ite_false, inKey]
      ring

/-- Every region has a chord on its boundary. -/
lemma boundary_nonempty (hS : S.chords.Nonempty) {E : Finset Chord} (hE : S.IsRegion E) :
    (S.boundary E).Nonempty := by
  rcases hE with rfl | ⟨V, hV, rfl | rfl⟩
  · obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image S.chords (fun P => P.1) hS
    refine ⟨W, Finset.mem_filter.2 ⟨hW, Or.inl ?_⟩⟩
    ext P
    simp only [mem_regionOut, Finset.notMem_empty, iff_false, not_and]
    intro hP h1
    exact absurd (hmin P hP) (not_le.2 h1)
  · exact ⟨V, Finset.mem_filter.2 ⟨hV, Or.inr rfl⟩⟩
  · exact ⟨V, Finset.mem_filter.2 ⟨hV, Or.inl rfl⟩⟩

lemma good_of_mem_boundary {E : Finset Chord} {U : Chord} (hU : U ∈ S.boundary E) :
    ∃ h, S.Good E h ∧ (h = 2 * U.1 ∨ h = 2 * U.1 + 1) := by
  obtain ⟨hU, h | h⟩ := Finset.mem_filter.1 hU
  · exact ⟨2 * U.1, ⟨U, hU, Or.inl ⟨h, rfl⟩⟩, Or.inl rfl⟩
  · exact ⟨2 * U.1 + 1, ⟨U, hU, Or.inr ⟨h, rfl⟩⟩, Or.inr rfl⟩

/-- A walk does not cross a chord on the boundary of its last region other than its last chord:
the regions form a tree. -/
lemma chord_not_mem {E₀ : Finset Chord} {l : List Step} (hw : S.IsWalk E₀ l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {t : Step} (ht : ∃ P, l = P ++ [t])
    {s' : Step} (hb : S.before s' = S.lastRegion E₀ l) (hne : s'.chord ≠ t.chord) :
    s'.chord ∉ l.map Step.chord := by
  intro hmem
  obtain ⟨u, hu, huc⟩ := List.mem_map.1 hmem
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
  have hw' : S.IsWalk (S.lastRegion E₀ A) (u :: B) := (isWalk_append.1 hw).2
  have hv' : ∀ s ∈ u :: B, s.Valid S := fun s hs => hv s (List.mem_append_right _ hs)
  have hn' : ((u :: B).map Step.chord).Nodup :=
    nodup_of_sublist hn (List.sublist_append_right _ _)
  have hlast : S.lastRegion E₀ (A ++ u :: B) = S.lastRegion (S.after u) B := by
    rw [lastRegion_append, lastRegion_cons]
  rw [hlast] at hb
  have hbu : S.before u = S.lastRegion E₀ A := hw'.1
  have cases' : S.before s' = S.before u ∨ S.before s' = S.after u := by
    rcases before_after_cases (S := S) u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases before_after_cases (S := S) s' with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [huc] at h1 h2
    · exact Or.inl (h3.trans h1.symm)
    · exact Or.inr (h3.trans h2.symm)
    · exact Or.inr (h3.trans h2.symm)
    · exact Or.inl (h3.trans h1.symm)
  rcases cases' with h | h
  · have := lastRegion_ne hw' hv' hn' (List.cons_ne_nil _ _)
    rw [lastRegion_cons, ← hb, h, hbu] at this
    exact this rfl
  · by_cases hB : B = []
    · subst hB
      obtain ⟨P, hP⟩ := ht
      have := congrArg List.getLast? hP
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at this
      exact hne (by rw [← huc, this])
    · have := lastRegion_ne hw'.2 (fun s hs => hv' s (List.mem_cons_of_mem _ hs))
        (List.nodup_cons.1 hn').2 hB
      rw [← hb, h] at this
      exact this rfl

end ChordSystem

/-! ### One extension step -/

namespace Design

variable {ι : Type*} [Fintype ι]

/-- All keys of the crossing points of the arcs of a design. -/
def keys (d : Design ι) : Finset ℚ :=
  Finset.univ.biUnion fun j =>
    ((d.arc j).steps.map Step.keyBefore ++ (d.arc j).steps.map Step.keyAfter).toFinset

lemma mem_keys (d : Design ι) {j : ι} {s : Step} (hs : s ∈ (d.arc j).steps) {k : ℚ}
    (hk : s.IsKey k) : k ∈ d.keys := by
  unfold keys
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_univ _, ?_⟩
  rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map]
  rcases hk with rfl | rfl
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨s, hs, rfl⟩

lemma exists_of_mem_keys (d : Design ι) {k : ℚ} (hk : k ∈ d.keys) :
    ∃ j, ∃ s ∈ (d.arc j).steps, s.IsKey k := by
  unfold keys at hk
  rw [Finset.mem_biUnion] at hk
  obtain ⟨j, -, hj⟩ := hk
  rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map] at hj
  rcases hj with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact ⟨j, s, hs, Or.inl rfl⟩
  · exact ⟨j, s, hs, Or.inr rfl⟩

/-- Extending an arc by one crossing at its end. -/
lemma extend_end [DecidableEq ι] (d : Design ι) (i : ι) (s' : Step) (hs' : s'.Valid d.S)
    (hb : d.S.before s' = d.S.endRegion (d.arc i)) (hc : s'.chord ∉ (d.arc i).chordList)
    (hk : s'.keyBefore ∉ d.keys)
    (hseg : ∀ t, (∃ P, (d.arc i).steps = P ++ [t]) → ∀ j, j ≠ i → ∀ e' ∈ segs (d.arc j).steps,
      d.S.after e'.1 = d.S.after t →
        ¬ Crosses (t.keyAfter, s'.keyBefore) (segKey e') ∧
          ¬ Crosses (segKey e') (t.keyAfter, s'.keyBefore)) :
    ∃ d' : Design ι, d'.S = d.S ∧ d'.arc i = ⟨(d.arc i).src, (d.arc i).steps ++ [s']⟩ ∧
      ∀ j, j ≠ i → d'.arc j = d.arc j := by
  have hv : d.S.ArcValid ⟨(d.arc i).src, (d.arc i).steps ++ [s']⟩ := by
    obtain ⟨h1, h2, h3, h4⟩ := d.valid i
    refine ⟨h1, ChordSystem.isWalk_append.2 ⟨h2, ChordSystem.isWalk_cons.2 ⟨hb, trivial⟩⟩, ?_, ?_⟩
    · unfold Arc.chordList at h3 hc ⊢
      rw [List.map_append, List.nodup_append]
      refine ⟨h3, List.nodup_singleton _, ?_⟩
      intro a ha b hb'
      rw [List.map_singleton, List.mem_singleton] at hb'
      rintro rfl
      exact hc (hb' ▸ ha)
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h4 s hs
      · rw [List.mem_singleton] at hs
        subst hs
        exact hs'
  have hd : ∀ j, j ≠ i → ∀ s ∈ (d.arc i).steps ++ [s'], ∀ s'' ∈ (d.arc j).steps,
      s.chord = s''.chord → s.pos ≠ s''.pos := by
    intro j hj s hs s'' hs'' hcs hps
    rcases List.mem_append.1 hs with hs | hs
    · exact d.distinct i j (Ne.symm hj) s hs s'' hs'' hcs hps
    · rw [List.mem_singleton] at hs
      subst hs
      exact hk (d.mem_keys hs'' (isKey_of_eq hcs.symm hps.symm))
  have hn : ∀ j, j ≠ i → ∀ e ∈ segs ((d.arc i).steps ++ [s']), ∀ e' ∈ segs (d.arc j).steps,
      d.S.after e.1 = d.S.after e'.1 →
        ¬ Crosses (segKey e) (segKey e') ∧ ¬ Crosses (segKey e') (segKey e) := by
    intro j hj e he e' he' hr
    rcases mem_segs_concat.1 he with he | ⟨h2, ht⟩
    · exact ⟨d.noncross i j (Ne.symm hj) e he e' he' hr,
        d.noncross j i hj e' he' e he hr.symm⟩
    · have := hseg e.1 ht j hj e' he' hr.symm
      unfold segKey
      rw [h2]
      exact this
  refine ⟨d.replace i _ hv hd hn, rfl, ?_, fun j hj => ?_⟩
  · rw [replace_arc]
    simp
  · rw [replace_arc]
    simp [hj]

lemma crosses_of_interleave {p q : ℚ × ℚ} (h : p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) :
    Crosses q p := by
  obtain ⟨h1, h2, h3⟩ := h
  exact Or.inl ⟨Or.inl ⟨h1, h2⟩, by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith⟩

omit [Fintype ι] in
/-- Facts about a piece of an arc. -/
lemma seg_facts (d : Design ι) {j : ι} {e : Step × Step} (he : e ∈ segs (d.arc j).steps) :
    half (segKey e).1 ≠ half (segKey e).2 ∧
      (∀ z, (z = (segKey e).1 ∨ z = (segKey e).2) → ∃ s ∈ (d.arc j).steps, s.IsKey z) ∧
      d.S.Good (d.S.after e.1) (half (segKey e).1) ∧
      d.S.Good (d.S.after e.1) (half (segKey e).2) := by
  obtain ⟨h1, h2⟩ := mem_of_mem_segs he
  have v1 := d.steps_valid j _ h1
  have v2 := d.steps_valid j _ h2
  have hne : e.1.chord ≠ e.2.chord := by
    obtain ⟨P, Q, h⟩ := mem_segs_iff.1 he
    have hn := d.nodup j
    rw [h] at hn
    exact chord_ne_of_sublist hn (List.sublist_append_of_sublist_right
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have hb : d.S.before e.2 = d.S.after e.1 := (d.isWalk j).before_snd he
  refine ⟨?_, ?_, ChordSystem.good_keyAfter v1, ?_⟩
  · obtain ⟨n1, -, -, -⟩ := d.S.ne _ v1.1 _ v2.1 hne
    unfold segKey
    rw [Step.half_keyAfter v1, Step.half_keyBefore v2]
    split_ifs <;> omega
  · rintro z (rfl | rfl)
    · exact ⟨e.1, h1, Or.inr rfl⟩
    · exact ⟨e.2, h2, Or.inl rfl⟩
  · rw [← hb]
    exact ChordSystem.good_keyBefore v2

variable [DecidableEq ι]

/-- The pieces of the arcs other than `i` inside the region `E`, as sorted pairs of keys. -/
def facePairs (d : Design ι) (i : ι) (E : Finset Chord) : Finset (ℚ × ℚ) :=
  (Finset.univ.filter (· ≠ i)).biUnion fun j =>
    (((segs (d.arc j).steps).toFinset.filter fun e => d.S.after e.1 = E).image
      fun e => sortPair (segKey e))

lemma mem_facePairs (d : Design ι) (i : ι) (E : Finset Chord) (p : ℚ × ℚ) :
    p ∈ d.facePairs i E ↔ ∃ j, j ≠ i ∧ ∃ e ∈ segs (d.arc j).steps,
      d.S.after e.1 = E ∧ sortPair (segKey e) = p := by
  simp only [facePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, List.mem_toFinset, and_assoc]

/-- **One extension step.** An arc without crossings, or ending in a region which is not a
peripheral half-disk, can be extended by one crossing, keeping a design. -/
theorem exists_extend (d : Design ι) (i : ι) (hS : d.S.chords.Nonempty)
    (hi : (d.arc i).steps = [] ∨ ¬ d.S.IsLeaf (d.S.endRegion (d.arc i))) :
    ∃ s' : Step, ∃ d' : Design ι, d'.S = d.S ∧
      d'.arc i = ⟨(d.arc i).src, (d.arc i).steps ++ [s']⟩ ∧ ∀ j, j ≠ i → d'.arc j = d.arc j := by
  by_cases h0 : (d.arc i).steps = []
  · have hE : d.S.IsRegion (d.S.endRegion (d.arc i)) := by
      unfold ChordSystem.endRegion
      rw [h0]
      exact (d.valid i).1
    obtain ⟨U, hU⟩ := ChordSystem.boundary_nonempty hS hE
    obtain ⟨h, ⟨U', hU', hg⟩, -⟩ := ChordSystem.good_of_mem_boundary hU
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_in_cell d.keys h
    obtain ⟨s', -, hv, hb, hk⟩ := ChordSystem.exists_step hU' (by rw [hy1]; exact hg)
      (by rw [hy1]; exact hy2)
    obtain ⟨d', h1, h2, h3⟩ := d.extend_end i s' hv hb
      (by unfold Arc.chordList; rw [h0]; simp) (by rw [hk]; exact hy3)
      (by rintro t ⟨P, hP⟩; rw [h0] at hP; simp at hP)
    exact ⟨s', d', h1, h2, h3⟩
  have hleaf := hi.resolve_left h0
  obtain ⟨P0, t, hP0⟩ := (List.eq_nil_or_concat _).resolve_left h0
  rw [List.concat_eq_append] at hP0
  set E := d.S.endRegion (d.arc i) with hEdef
  have hEt : E = d.S.after t := by
    rw [hEdef]
    unfold ChordSystem.endRegion
    rw [hP0, ChordSystem.lastRegion_concat]
  have ht : t ∈ (d.arc i).steps := by
    rw [hP0]
    simp
  have htv := d.steps_valid i t ht
  have hT : t.chord ∈ d.S.boundary E := by
    rw [hEt]
    exact ChordSystem.chord_mem_boundary_after htv.1
  have hcard : 1 < (d.S.boundary E).card := by
    have := Finset.card_pos.2 ⟨_, hT⟩
    unfold ChordSystem.IsLeaf at hleaf
    omega
  obtain ⟨U, hU, hUT⟩ := Finset.exists_mem_ne hcard t.chord
  have hUc : U ∈ d.S.chords := (Finset.mem_filter.1 hU).1
  have hx : t.keyAfter ∈ d.keys := d.mem_keys ht (Or.inr rfl)
  have hhx := Step.half_keyAfter htv (S := d.S)
  rw [← hEt] at hhx
  -- the facts needed for the face lemma
  have pf : ∀ p ∈ d.facePairs i E, ∃ j, j ≠ i ∧ ∃ e ∈ segs (d.arc j).steps,
      d.S.after e.1 = E ∧ sortPair (segKey e) = p := fun p hp => (mem_facePairs d i E p).1 hp
  have ends : ∀ p ∈ d.facePairs i E, ∃ j, j ≠ i ∧ ∀ z, (z = p.1 ∨ z = p.2) →
      ∃ s ∈ (d.arc j).steps, s.IsKey z := by
    intro p hp
    obtain ⟨j, hj, e, he, -, rfl⟩ := pf p hp
    exact ⟨j, hj, fun z hz => (d.seg_facts he).2.1 z (sortPair_mem.1 hz)⟩
  have hF4 : ∀ p ∈ d.facePairs i E, half p.1 ≠ half p.2 := by
    intro p hp
    obtain ⟨j, -, e, he, -, rfl⟩ := pf p hp
    exact half_sortPair (d.seg_facts he).1
  have hF1 : ∀ p ∈ d.facePairs i E, p.1 < p.2 := by
    intro p hp
    obtain ⟨j, -, e, he, -, rfl⟩ := pf p hp
    exact sortPair_lt (fun h => (d.seg_facts he).1 (by rw [h]))
  have same : ∀ p ∈ d.facePairs i E, ∀ q ∈ d.facePairs i E, p ≠ q →
      ∃ j j', j ≠ j' ∧ (∃ e ∈ segs (d.arc j).steps, sortPair (segKey e) = p) ∧
        (∃ e' ∈ segs (d.arc j').steps, sortPair (segKey e') = q) := by
    intro p hp q hq hpq
    obtain ⟨j, -, e, he, hr, rfl⟩ := pf p hp
    obtain ⟨j', -, e', he', hr', rfl⟩ := pf q hq
    refine ⟨j, j', fun hjj => hpq ?_, ⟨e, he, rfl⟩, ⟨e', he', rfl⟩⟩
    subst hjj
    rw [ChordSystem.seg_unique (d.isWalk j) (d.steps_valid j) (d.nodup j) he he'
      (hr.trans hr'.symm)]
  have hF3 : ∀ p ∈ d.facePairs i E, ∀ q ∈ d.facePairs i E, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq hpq
    obtain ⟨j, j', hjj, ⟨e, he, rfl⟩, ⟨e', he', rfl⟩⟩ := same p hp q hq hpq
    have k1 := fun z hz => (d.seg_facts he).2.1 z (sortPair_mem.1 hz)
    have k2 := fun z hz => (d.seg_facts he').2.1 z (sortPair_mem.1 hz)
    have dd : ∀ a b, (a = (sortPair (segKey e)).1 ∨ a = (sortPair (segKey e)).2) →
        (b = (sortPair (segKey e')).1 ∨ b = (sortPair (segKey e')).2) → a ≠ b := by
      rintro a b ha hb rfl
      obtain ⟨s1, hs1, k1'⟩ := k1 a ha
      obtain ⟨s2, hs2, k2'⟩ := k2 a hb
      exact d.key_ne hjj hs1 hs2 k1' k2'
    exact ⟨dd _ _ (Or.inl rfl) (Or.inl rfl), dd _ _ (Or.inl rfl) (Or.inr rfl),
      dd _ _ (Or.inr rfl) (Or.inl rfl), dd _ _ (Or.inr rfl) (Or.inr rfl)⟩
  have hF2 : ∀ p ∈ d.facePairs i E, ∀ q ∈ d.facePairs i E,
      ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) := by
    intro p hp q hq hc
    by_cases hpq : p = q
    · subst hpq
      linarith [hc.1]
    obtain ⟨j, j', hjj, ⟨e, he, rfl⟩, ⟨e', he', rfl⟩⟩ := same p hp q hq hpq
    have := crosses_of_interleave hc
    rw [crosses_sortPair_left, crosses_sortPair_right] at this
    exact d.noncross' (Ne.symm hjj) he' he this
  have hFK : ∀ p ∈ d.facePairs i E, p.1 ∈ d.keys ∧ p.2 ∈ d.keys := by
    intro p hp
    obtain ⟨j, -, hz⟩ := ends p hp
    obtain ⟨s1, hs1, k1⟩ := hz p.1 (Or.inl rfl)
    obtain ⟨s2, hs2, k2⟩ := hz p.2 (Or.inr rfl)
    exact ⟨d.mem_keys hs1 k1, d.mem_keys hs2 k2⟩
  have hK : ∀ k ∈ d.keys, ((half k : ℤ) : ℚ) < 2 * k := by
    intro k hk
    obtain ⟨j, s, hs, hk'⟩ := d.exists_of_mem_keys hk
    exact half_lt_of_isKey (d.steps_valid j s hs) hk'
  have hGood : ∀ p ∈ d.facePairs i E, d.S.Good E (half p.1) ∧ d.S.Good E (half p.2) := by
    intro p hp
    obtain ⟨j, -, e, he, hr, rfl⟩ := pf p hp
    have g := d.seg_facts he
    rw [hr] at g
    unfold sortPair
    split_ifs
    · exact ⟨g.2.2.1, g.2.2.2⟩
    · exact ⟨g.2.2.2, g.2.2.1⟩
  have hxF : ∀ p ∈ d.facePairs i E, t.keyAfter ≠ p.1 ∧ t.keyAfter ≠ p.2 := by
    intro p hp
    obtain ⟨j, hj, hz⟩ := ends p hp
    have dd : ∀ z, (z = p.1 ∨ z = p.2) → t.keyAfter ≠ z := by
      rintro z hz' rfl
      obtain ⟨s1, hs1, k1⟩ := hz _ hz'
      exact d.key_ne (Ne.symm hj) ht hs1 (Or.inr rfl) k1
    exact ⟨dd _ (Or.inl rfl), dd _ (Or.inr rfl)⟩
  have hex : ∃ h, d.S.Good E h ∧ h ≠ half t.keyAfter := by
    obtain ⟨h, hg, hh⟩ := ChordSystem.good_of_mem_boundary hU
    refine ⟨h, hg, ?_⟩
    obtain ⟨n1, -, -, -⟩ := d.S.ne _ hUc _ htv.1 hUT
    rw [hhx]
    split_ifs <;> omega
  obtain ⟨y, hyg, hyx, hy2, hyK, hyF⟩ := face d.keys (d.facePairs i E) (d.S.Good E) t.keyAfter
    hF1 hF2 hF3 hF4 hFK hK hGood hx hxF hex
  obtain ⟨U', hU', hg⟩ := hyg
  obtain ⟨s', hc, hv, hb, hk⟩ := ChordSystem.exists_step hU' hg hy2
  have hU'T : s'.chord ≠ t.chord := by
    rw [hc]
    intro hUT'
    apply hyx
    rw [ChordSystem.good_eq hU' hg, hhx, hUT']
  have hnot : s'.chord ∉ (d.arc i).chordList :=
    ChordSystem.chord_not_mem (d.isWalk i) (d.steps_valid i) (d.nodup i) ⟨P0, hP0⟩ hb hU'T
  suffices hseg : ∀ t', (∃ P, (d.arc i).steps = P ++ [t']) → ∀ j, j ≠ i →
      ∀ e' ∈ segs (d.arc j).steps, d.S.after e'.1 = d.S.after t' →
        ¬ Crosses (t'.keyAfter, s'.keyBefore) (segKey e') ∧
          ¬ Crosses (segKey e') (t'.keyAfter, s'.keyBefore) by
    obtain ⟨d', h1, h2, h3⟩ := d.extend_end i s' hv hb hnot (by rw [hk]; exact hyK) hseg
    exact ⟨s', d', h1, h2, h3⟩
  rintro t' ⟨P, hP⟩ j hj e' he' hr
  have htt : t' = t := by
    have := congrArg List.getLast? (hP.symm.trans hP0)
    simpa using this
  subst htt
  have hpF : sortPair (segKey e') ∈ d.facePairs i E :=
    (mem_facePairs d i E _).2 ⟨j, hj, e', he', hr.trans hEt.symm, rfl⟩
  have c1 := not_crosses_of_iff (hF1 _ hpF) (hyF _ hpF)
  rw [crosses_sortPair_right] at c1
  rw [hk]
  refine ⟨c1, fun c2 => c1 ?_⟩
  have kk : ∀ z, (z = (segKey e').1 ∨ z = (segKey e').2) → z ≠ t'.keyAfter ∧ z ≠ y := by
    intro z hz
    obtain ⟨s1, hs1, k1⟩ := (d.seg_facts he').2.1 z hz
    refine ⟨fun h => d.key_ne hj hs1 ht k1 (Or.inr h), fun h => hyK ?_⟩
    rw [← h]
    exact d.mem_keys hs1 k1
  exact (crosses_comm (kk _ (Or.inl rfl)).1 (kk _ (Or.inl rfl)).2 (kk _ (Or.inr rfl)).1
    (kk _ (Or.inr rfl)).2).1 c2

/-- The room left for extensions: an arc crosses every chord at most once. -/
def room (d : Design ι) : ℕ := ∑ j, (d.S.chords.card - (d.arc j).steps.length)

omit [DecidableEq ι] [Fintype ι] in
lemma length_le_card (d : Design ι) (j : ι) : (d.arc j).steps.length ≤ d.S.chords.card := by
  have hn := d.nodup j
  have : (d.arc j).steps.length = ((d.arc j).steps.map Step.chord).toFinset.card := by
    rw [List.toFinset_card_of_nodup hn, List.length_map]
  rw [this]
  apply Finset.card_le_card
  intro c hc
  rw [List.mem_toFinset, List.mem_map] at hc
  obtain ⟨s, hs, rfl⟩ := hc
  exact (d.steps_valid j s hs).1

/-- Extending the arcs at their ends until all of them end in peripheral half-disks. -/
theorem exists_end_maximal (d : Design ι) (hS : d.S.chords.Nonempty) :
    ∃ d' : Design ι, d'.S = d.S ∧ ∀ i, (d'.arc i).src = (d.arc i).src ∧
      (∃ Q, (d'.arc i).steps = (d.arc i).steps ++ Q) ∧ (d'.arc i).steps ≠ [] ∧
      d.S.IsLeaf (d.S.endRegion (d'.arc i)) := by
  suffices H : ∀ m, ∀ d : Design ι, d.room = m → d.S.chords.Nonempty →
      ∃ d' : Design ι, d'.S = d.S ∧ ∀ i, (d'.arc i).src = (d.arc i).src ∧
        (∃ Q, (d'.arc i).steps = (d.arc i).steps ++ Q) ∧ (d'.arc i).steps ≠ [] ∧
        d.S.IsLeaf (d.S.endRegion (d'.arc i)) from H _ d rfl hS
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d h hS
  by_cases hall : ∀ i, (d.arc i).steps ≠ [] ∧ d.S.IsLeaf (d.S.endRegion (d.arc i))
  · exact ⟨d, rfl, fun i => ⟨rfl, ⟨[], by simp⟩, (hall i).1, (hall i).2⟩⟩
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hi' : (d.arc i).steps = [] ∨ ¬ d.S.IsLeaf (d.S.endRegion (d.arc i)) := by
    by_cases h0 : (d.arc i).steps = []
    · exact Or.inl h0
    · exact Or.inr (hi h0)
  obtain ⟨s', d1, hS1, h1i, h1j⟩ := d.exists_extend i hS hi'
  have hlt : d1.room < m := by
    rw [← h]
    unfold room
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst hj
        rw [h1i, hS1]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [h1j j hj, hS1]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      have := d1.length_le_card i
      rw [h1i, hS1] at this ⊢
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
  obtain ⟨d2, hS2, h2⟩ := ih _ hlt d1 rfl (hS1 ▸ hS)
  refine ⟨d2, hS2.trans hS1, fun j => ?_⟩
  obtain ⟨a, ⟨Q, hQ⟩, b, c⟩ := h2 j
  rw [hS1] at c
  by_cases hj : j = i
  · subst hj
    rw [h1i] at a hQ
    exact ⟨a, ⟨[s'] ++ Q, by rw [hQ]; simp⟩, b, c⟩
  · rw [h1j j hj] at a hQ
    exact ⟨a, ⟨Q, hQ⟩, b, c⟩

/-- **Lemma 8.3 (maximal extensions).** If there are chords, the arcs of a design can be extended,
keeping a design, so that every arc starts and ends in peripheral half-disks; the two ends lie in
different peripheral half-disks. (Such arcs cannot be extended further:
`ChordSystem.Extends.eq_of_isLeaf`.) -/
theorem exists_maximal (d : Design ι) (hS : d.S.chords.Nonempty) :
    ∃ d' : Design ι, d'.S = d.S ∧ ∀ i, d.S.Extends (d.arc i) (d'.arc i) ∧
      (d'.arc i).steps ≠ [] ∧ d.S.IsLeaf (d'.arc i).src ∧
      d.S.IsLeaf (d.S.endRegion (d'.arc i)) ∧ (d'.arc i).src ≠ d.S.endRegion (d'.arc i) := by
  obtain ⟨d1, e1, h1⟩ := exists_end_maximal d hS
  obtain ⟨d3, e3, h3⟩ := exists_end_maximal d1.reverse (by rw [reverse_S, e1]; exact hS)
  have e31 : d3.S = d.S := e3.trans e1
  refine ⟨d3.reverse, e31, fun i => ?_⟩
  obtain ⟨a1, ⟨Q1, q1⟩, b1, c1⟩ := h1 i
  obtain ⟨a3, ⟨Q3, q3⟩, b3, c3⟩ := h3 i
  rw [reverse_S, e1] at c3
  rw [reverse_arc, e1] at a3 q3
  have w0 : d.S.IsWalk (d.arc i).src (d.arc i).steps := d.isWalk i
  have w1 : d.S.IsWalk (d1.arc i).src (d1.arc i).steps := by
    have := d1.isWalk i
    rwa [e1] at this
  have w3 : d.S.IsWalk (d3.arc i).src (d3.arc i).steps := by
    have := d3.isWalk i
    rwa [e31] at this
  have E1 : d.S.Extends (d.arc i) (d1.arc i) := ⟨[], Q1, by simp [q1], by simp [a1]⟩
  have E3 : d.S.Extends ((d1.arc i).rev d.S) (d3.arc i) :=
    ⟨[], Q3, by simp [q3], by simp [a3]⟩
  have E := ((E1.rev w1).trans E3).rev w3
  rw [ChordSystem.rev_rev w0] at E
  have hrev : d3.reverse.arc i = (d3.arc i).rev d.S := by rw [reverse_arc, e31]
  rw [hrev]
  have hne : (d3.arc i).steps ≠ [] := b3
  refine ⟨E, ?_, c3, ?_, ?_⟩
  · simpa [Arc.rev, revSteps] using hne
  · rw [ChordSystem.endRegion_rev w3, a3]
    exact c1
  · have v := ChordSystem.arcValid_rev (S := d.S) (by rw [← e31]; exact d3.valid i)
    exact (ChordSystem.lastRegion_ne v.2.1 (fun s hs => v.2.2.2 s hs) v.2.2.1
      (by simpa [Arc.rev, revSteps] using hne)).symm

end Design

end BurnsideDehn.Designs
