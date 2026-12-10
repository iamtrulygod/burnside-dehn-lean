/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Designs.Extension

/-!
# Designs in a disk: passing to subarcs

In the proof of Theorem 8.2 of Ol'shanskii (arXiv:1710.00550) every arc `C` is replaced by a
subarc `D`, and only the chords crossed by the new arcs are kept. This file builds that design
(`Design.reduce`): the chord system is restricted to a set of chords (`ChordSystem.restrict`),
regions of the smaller system are traces of the old ones, and the subarcs inherit the properties
of a design. It also has the list lemmas used to choose the subarcs: the span between the first and
the last element with a property (`exists_span`), and an infix of a list without repetitions which
contains the head of the list is a prefix (`prefix_of_infix`).
-/

namespace BurnsideDehn.Designs

/-! ### Lists -/

lemma exists_front {α : Type*} (p : α → Prop) : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ A u Q, l = A ++ u :: Q ∧ (∀ a ∈ A, ¬ p a) ∧ p u
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, by simp, ha⟩
    · obtain ⟨b, hb, hpb⟩ := h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hpb ha
      obtain ⟨A, u, Q, h1, h2, h3⟩ := exists_front p l ⟨b, hb, hpb⟩
      refine ⟨a :: A, u, Q, by rw [h1]; rfl, ?_, h3⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact h2 x hx

lemma exists_back {α : Type*} (p : α → Prop) (l : List α) (h : ∃ a ∈ l, p a) :
    ∃ P u B, l = P ++ u :: B ∧ (∀ a ∈ B, ¬ p a) ∧ p u := by
  obtain ⟨A, u, Q, h1, h2, h3⟩ := exists_front p l.reverse (by simpa using h)
  refine ⟨Q.reverse, u, A.reverse, ?_, fun a ha => h2 a (List.mem_reverse.1 ha), h3⟩
  have := congrArg List.reverse h1
  simpa using this

/-- The span of a list between the first and the last element with a property. -/
lemma exists_span {α : Type*} (p : α → Prop) (l : List α) (h : ∃ a ∈ l, p a) :
    ∃ A D B, l = A ++ D ++ B ∧ D ≠ [] ∧ (∀ v R, D = v :: R → p v) ∧
      (∀ R v, D = R ++ [v] → p v) ∧ ∀ a ∈ l, p a → a ∈ D := by
  obtain ⟨A, u, Q, h1, h2, h3⟩ := exists_front p l h
  obtain ⟨P, w, B, h4, h5, h6⟩ := exists_back p (u :: Q) ⟨u, List.mem_cons_self, h3⟩
  refine ⟨A, P ++ [w], B, by rw [h1, h4]; simp, by simp, ?_, ?_, ?_⟩
  · intro v R hD
    have h7 : u :: Q = (P ++ [w]) ++ B := by rw [h4]; simp
    rw [hD] at h7
    simp only [List.cons_append, List.cons.injEq] at h7
    rw [← h7.1]
    exact h3
  · intro R v hD
    have := congrArg List.getLast? hD
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at this
    rwa [← this]
  · intro a ha hpa
    rw [h1, h4] at ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | ha | ha | ha
    · exact absurd hpa (h2 a ha)
    · simp [ha]
    · simp [ha]
    · exact absurd hpa (h5 a ha)

/-- An infix of a list without repetitions containing the head of the list is a prefix. -/
lemma prefix_of_infix {α : Type*} {X Y : List α} (hX : X.Nodup) (hY : Y <:+: X) {a : α}
    (ha : a ∈ Y) {X' : List α} (hXa : X = a :: X') : Y <+: X := by
  obtain ⟨P, Q, h⟩ := hY
  cases P with
  | nil => exact ⟨Q, by simpa using h⟩
  | cons b P =>
    rw [hXa] at h hX
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [← h] at hX
    exact absurd (by simp [ha]) (List.nodup_cons.1 hX).1

/-! ### Restricting a chord system -/

/-- The chord system formed by a subset of the chords. -/
def ChordSystem.restrict (S : ChordSystem) (T : Finset Chord) (hT : T ⊆ S.chords) :
    ChordSystem where
  chords := T
  lt V hV := S.lt V (hT hV)
  ne V hV V' hV' h := S.ne V (hT hV) V' (hT hV') h
  noncross V hV V' hV' := S.noncross V (hT hV) V' (hT hV')

namespace ChordSystem

variable {S : ChordSystem} {T : Finset Chord} {hT : T ⊆ S.chords}

@[simp] lemma restrict_chords : (S.restrict T hT).chords = T := rfl

lemma restrict_regionIn (V : Chord) : (S.restrict T hT).regionIn V = S.regionIn V ∩ T := by
  ext W
  simp only [regionIn, restrict_chords, Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h => ⟨⟨hT h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

lemma restrict_regionOut (V : Chord) : (S.restrict T hT).regionOut V = S.regionOut V ∩ T := by
  ext W
  simp only [regionOut, restrict_chords, Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h => ⟨⟨hT h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

lemma restrict_before (s : Step) : (S.restrict T hT).before s = S.before s ∩ T := by
  unfold before
  split_ifs
  · exact restrict_regionOut _
  · exact restrict_regionIn _

lemma restrict_after (s : Step) : (S.restrict T hT).after s = S.after s ∩ T := by
  unfold after
  split_ifs
  · exact restrict_regionIn _
  · exact restrict_regionOut _

lemma isWalk_restrict : ∀ {E : Finset Chord} {l : List Step}, S.IsWalk E l →
    (S.restrict T hT).IsWalk (E ∩ T) l
  | _, [], _ => trivial
  | _, s :: l, h => by
    refine ⟨by rw [restrict_before, h.1], ?_⟩
    rw [restrict_after]
    exact isWalk_restrict h.2

lemma isRegion_before {s : Step} (hs : s.chord ∈ S.chords) : S.IsRegion (S.before s) := by
  rw [← after_flip]
  exact isRegion_after hs

end ChordSystem

/-! ### Passing to subarcs -/

namespace Design

variable {ι : Type*} [Fintype ι]

/-- The chords crossed by the subarcs. -/
def subChords (D : ι → List Step) : Finset Chord :=
  Finset.univ.biUnion fun i => ((D i).map Step.chord).toFinset

lemma mem_subChords {D : ι → List Step} {i : ι} {s : Step} (hs : s ∈ D i) :
    s.chord ∈ subChords D := by
  unfold subChords
  rw [Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_map_of_mem hs)⟩

lemma exists_of_mem_subChords {D : ι → List Step} {V : Chord} (hV : V ∈ subChords D) :
    ∃ i, ∃ s ∈ D i, s.chord = V := by
  unfold subChords at hV
  rw [Finset.mem_biUnion] at hV
  obtain ⟨i, -, h⟩ := hV
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  exact ⟨i, s, hs, rfl⟩

/-- The design formed by subarcs `D i` of the arcs, with the chords they cross. -/
def reduce (d : Design ι) (A D B : ι → List Step)
    (h : ∀ i, (d.arc i).steps = A i ++ D i ++ B i) : Design ι where
  S := d.S.restrict (subChords D) (by
    intro V hV
    obtain ⟨i, s, hs, rfl⟩ := exists_of_mem_subChords hV
    exact (d.steps_valid i s (by rw [h i]; simp [hs])).1)
  arc i := ⟨if D i = [] then ∅ else d.S.lastRegion (d.arc i).src (A i) ∩ subChords D, D i⟩
  valid i := by
    have hw : d.S.IsWalk (d.S.lastRegion (d.arc i).src (A i)) (D i) := by
      have := d.isWalk i
      rw [h i] at this
      exact this.infix
    have hsub : List.Sublist (D i) (d.arc i).steps := by
      rw [h i]
      exact List.sublist_append_of_sublist_left (List.sublist_append_right _ _)
    refine ⟨?_, ?_, nodup_of_sublist (d.nodup i) hsub, fun s hs => ?_⟩
    · split_ifs with h0
      · exact Or.inl rfl
      · obtain ⟨u, Q, hQ⟩ := List.exists_cons_of_ne_nil h0
        have hb : d.S.before u = d.S.lastRegion (d.arc i).src (A i) := by
          rw [hQ] at hw
          exact hw.1
        rw [← hb, ← ChordSystem.restrict_before]
        exact ChordSystem.isRegion_before (mem_subChords (hQ ▸ List.mem_cons_self))
    · split_ifs with h0
      · simp only [h0]
        trivial
      · exact ChordSystem.isWalk_restrict hw
    · exact ⟨mem_subChords hs, (d.steps_valid i s (hsub.subset hs)).2⟩
  distinct i j hij s hs s' hs' := by
    have k1 : s ∈ (d.arc i).steps := by rw [h i]; simp [show s ∈ D i from hs]
    have k2 : s' ∈ (d.arc j).steps := by rw [h j]; simp [show s' ∈ D j from hs']
    exact d.distinct i j hij s k1 s' k2
  noncross i j hij e he e' he' _ := by
    have k1 : e ∈ segs (d.arc i).steps :=
      mem_segs_of_infix (by rw [h i]; exact ⟨A i, B i, rfl⟩) he
    have k2 : e' ∈ segs (d.arc j).steps :=
      mem_segs_of_infix (by rw [h j]; exact ⟨A j, B j, rfl⟩) he'
    exact d.noncross' hij k1 k2

end Design

end BurnsideDehn.Designs
