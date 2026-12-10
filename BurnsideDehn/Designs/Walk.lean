/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Designs.Basic

/-!
# Designs in a disk: arcs as walks in the tree of regions

Basic facts about arcs in the model of `BurnsideDehn.Designs.Basic`:

* crossing the chord `V` changes only whether `V` encloses the current region
  (`ChordSystem.mem_lastRegion_iff`), so an arc of positive length never returns to its first
  region (`ChordSystem.lastRegion_ne`) and visits every region at most once
  (`ChordSystem.after_injOn`, `ChordSystem.before_injOn`);
* two arcs with the same first and last regions cross the same chords in the same order
  (`ChordSystem.map_chord_eq_of_lastRegion_eq`: paths in a tree are unique);
* an arc can meet a peripheral half-disk only at its ends (`ChordSystem.eq_cons_of_isLeaf_before`,
  `ChordSystem.eq_concat_of_isLeaf_after`);
* pieces of arcs in different regions never interleave, so in a design no two pieces of different
  arcs interleave (`Design.noncross'`).
-/

namespace BurnsideDehn.Designs

/-! ### Pieces of a list of crossings -/

@[simp] lemma segs_nil : segs [] = [] := rfl

@[simp] lemma segs_singleton (a : Step) : segs [a] = [] := rfl

@[simp] lemma segs_cons_cons (a b : Step) (l : List Step) :
    segs (a :: b :: l) = (a, b) :: segs (b :: l) := rfl

lemma mem_segs_cons_of_mem {a : Step} {l : List Step} {e : Step × Step} (h : e ∈ segs l) :
    e ∈ segs (a :: l) := by
  cases l with
  | nil => simp at h
  | cons b l =>
    rw [segs_cons_cons]
    exact List.mem_cons_of_mem _ h

lemma mem_segs_iff {l : List Step} {e : Step × Step} :
    e ∈ segs l ↔ ∃ P Q, l = P ++ e.1 :: e.2 :: Q := by
  constructor
  · intro h
    induction l with
    | nil => simp at h
    | cons a l ih =>
      cases l with
      | nil => simp at h
      | cons b l =>
        rw [segs_cons_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨[], l, rfl⟩
        · obtain ⟨P, Q, hPQ⟩ := ih h
          exact ⟨a :: P, Q, by rw [hPQ]; rfl⟩
  · rintro ⟨P, Q, hl⟩
    subst hl
    induction P with
    | nil => simp
    | cons p P ih => exact mem_segs_cons_of_mem ih

lemma mem_segs_of_infix {l l' : List Step} (h : l <:+: l') {e : Step × Step}
    (he : e ∈ segs l) : e ∈ segs l' := by
  obtain ⟨P, Q, hl⟩ := mem_segs_iff.1 he
  obtain ⟨X, Y, rfl⟩ := h
  exact mem_segs_iff.2 ⟨X ++ P, Q ++ Y, by rw [hl]; simp⟩

lemma mem_of_mem_segs {l : List Step} {e : Step × Step} (he : e ∈ segs l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  obtain ⟨P, Q, rfl⟩ := mem_segs_iff.1 he
  simp

/-- The pieces of `l ++ [y]`: those of `l`, and the piece from the last crossing of `l` to `y`. -/
lemma mem_segs_concat {l : List Step} {y : Step} {e : Step × Step} :
    e ∈ segs (l ++ [y]) ↔ e ∈ segs l ∨ (e.2 = y ∧ ∃ P, l = P ++ [e.1]) := by
  constructor
  · intro he
    obtain ⟨P, Q, h⟩ := mem_segs_iff.1 he
    rcases List.eq_nil_or_concat Q with rfl | ⟨Q', q, rfl⟩
    · have h' : l ++ [y] = (P ++ [e.1]) ++ [e.2] := by rw [h]; simp
      rw [List.append_inj_left' h' rfl] at *
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      simp only [List.cons.injEq, and_true] at h2
      exact Or.inr ⟨h2.symm, P, h1⟩
    · rw [List.concat_eq_append] at h
      have h' : l ++ [y] = (P ++ e.1 :: e.2 :: Q') ++ [q] := by rw [h]; simp
      obtain ⟨h1, -⟩ := List.append_inj' h' rfl
      exact Or.inl (mem_segs_iff.2 ⟨P, Q', h1⟩)
  · rintro (he | ⟨h2, P, rfl⟩)
    · obtain ⟨P, Q, rfl⟩ := mem_segs_iff.1 he
      exact mem_segs_iff.2 ⟨P, Q ++ [y], by simp⟩
    · exact mem_segs_iff.2 ⟨P, [], by rw [← h2]; simp⟩

/-! ### Reversal -/

/-- The crossings of the reversed arc. -/
def revSteps (l : List Step) : List Step := (l.map Step.flip).reverse

@[simp] lemma revSteps_nil : revSteps [] = [] := rfl

lemma revSteps_cons (s : Step) (l : List Step) : revSteps (s :: l) = revSteps l ++ [s.flip] := by
  simp [revSteps]

lemma revSteps_append (l₁ l₂ : List Step) :
    revSteps (l₁ ++ l₂) = revSteps l₂ ++ revSteps l₁ := by
  simp [revSteps]

@[simp] lemma revSteps_revSteps (l : List Step) : revSteps (revSteps l) = l := by
  simp [revSteps, List.map_reverse, Function.comp_def]

@[simp] lemma length_revSteps (l : List Step) : (revSteps l).length = l.length := by
  simp [revSteps]

lemma map_chord_revSteps (l : List Step) :
    (revSteps l).map Step.chord = (l.map Step.chord).reverse := by
  simp [revSteps, Function.comp_def]

lemma mem_revSteps {s : Step} {l : List Step} : s ∈ revSteps l ↔ s.flip ∈ l := by
  simp only [revSteps, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨s.flip, h, by simp⟩

lemma mem_segs_revSteps {l : List Step} {e : Step × Step} :
    e ∈ segs (revSteps l) ↔ (e.2.flip, e.1.flip) ∈ segs l := by
  constructor
  · intro he
    obtain ⟨P, Q, h⟩ := mem_segs_iff.1 he
    refine mem_segs_iff.2 ⟨revSteps Q, revSteps P, ?_⟩
    rw [← revSteps_revSteps l, h]
    simp [revSteps_append, revSteps_cons]
  · intro he
    obtain ⟨P, Q, h⟩ := mem_segs_iff.1 he
    refine mem_segs_iff.2 ⟨revSteps Q, revSteps P, ?_⟩
    rw [h]
    simp [revSteps_append, revSteps_cons]

/-! ### Sublists of crossings -/

lemma chord_ne_of_sublist {l : List Step} (hn : (l.map Step.chord).Nodup) {a b : Step}
    (h : List.Sublist [a, b] l) : a.chord ≠ b.chord := by
  have := hn.sublist (h.map Step.chord)
  simpa using this

lemma nodup_of_sublist {l l' : List Step} (hn : (l.map Step.chord).Nodup) (h : List.Sublist l' l) :
    (l'.map Step.chord).Nodup :=
  hn.sublist (h.map Step.chord)

namespace ChordSystem

variable {S : ChordSystem}

/-! ### Walks -/

@[simp] lemma isWalk_nil (E : Finset Chord) : S.IsWalk E [] := trivial

lemma isWalk_cons {E : Finset Chord} {s : Step} {l : List Step} :
    S.IsWalk E (s :: l) ↔ S.before s = E ∧ S.IsWalk (S.after s) l := Iff.rfl

@[simp] lemma lastRegion_nil (E : Finset Chord) : S.lastRegion E [] = E := rfl

@[simp] lemma lastRegion_cons (E : Finset Chord) (s : Step) (l : List Step) :
    S.lastRegion E (s :: l) = S.lastRegion (S.after s) l := rfl

lemma isWalk_append {E : Finset Chord} {l₁ l₂ : List Step} :
    S.IsWalk E (l₁ ++ l₂) ↔ S.IsWalk E l₁ ∧ S.IsWalk (S.lastRegion E l₁) l₂ := by
  induction l₁ generalizing E with
  | nil => simp
  | cons s l ih => simp [isWalk_cons, ih, and_assoc]

lemma lastRegion_append (E : Finset Chord) (l₁ l₂ : List Step) :
    S.lastRegion E (l₁ ++ l₂) = S.lastRegion (S.lastRegion E l₁) l₂ := by
  induction l₁ generalizing E with
  | nil => rfl
  | cons s l ih => simp [ih]

@[simp] lemma lastRegion_concat (E : Finset Chord) (l : List Step) (s : Step) :
    S.lastRegion E (l ++ [s]) = S.after s := by
  simp [lastRegion_append]

lemma IsWalk.before_snd {E : Finset Chord} {l : List Step} (h : S.IsWalk E l)
    {e : Step × Step} (he : e ∈ segs l) : S.before e.2 = S.after e.1 := by
  obtain ⟨P, Q, rfl⟩ := mem_segs_iff.1 he
  have h2 := (isWalk_append.1 h).2
  exact (isWalk_cons.1 (isWalk_cons.1 h2).2).1

lemma IsWalk.infix {E : Finset Chord} {X l Y : List Step} (h : S.IsWalk E (X ++ l ++ Y)) :
    S.IsWalk (S.lastRegion E X) l := by
  rw [List.append_assoc, isWalk_append, isWalk_append] at h
  exact h.2.1

lemma isWalk_revSteps {E : Finset Chord} {l : List Step} (h : S.IsWalk E l) :
    S.IsWalk (S.lastRegion E l) (revSteps l) ∧ S.lastRegion (S.lastRegion E l) (revSteps l) = E := by
  induction l generalizing E with
  | nil => simp
  | cons s l ih =>
    rw [isWalk_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2
    rw [lastRegion_cons, revSteps_cons, isWalk_append, lastRegion_concat, after_flip, h2]
    exact ⟨⟨h1, isWalk_cons.2 ⟨before_flip s, trivial⟩⟩, h.1⟩

/-! ### Toggling -/

/-- Along a walk, the chord `W` encloses the last region iff it encloses the first one, unless the
walk crosses `W`. -/
lemma mem_lastRegion_iff {W : Chord} : ∀ {E : Finset Chord} {l : List Step}, S.IsWalk E l →
    (∀ s ∈ l, s.Valid S) → (l.map Step.chord).Nodup →
    (W ∈ S.lastRegion E l ↔ (W ∈ E ↔ W ∉ l.map Step.chord)) := by
  intro E l
  induction l generalizing E with
  | nil => intro _ _ _; simp
  | cons s l ih =>
    intro hw hv hn
    rw [isWalk_cons] at hw
    rw [List.map_cons, List.nodup_cons] at hn
    rw [lastRegion_cons, ih hw.2 (fun t ht => hv t (List.mem_cons_of_mem _ ht)) hn.2]
    have hs := (hv s List.mem_cons_self).1
    by_cases hW : W = s.chord
    · subst hW
      rw [chord_mem_after_iff hs, hw.1]
      simp [hn.1]
    · rw [mem_after_iff_of_ne hs hW, hw.1]
      simp [hW]

/-- A walk of positive length does not end in its first region. -/
lemma lastRegion_ne {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) (hl : l ≠ []) :
    S.lastRegion E l ≠ E := by
  obtain ⟨s, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  intro h
  have := mem_lastRegion_iff (W := s.chord) hw hv hn
  rw [h] at this
  simp at this

lemma two_cases {l : List Step} {a a' : Step} (ha : a ∈ l) (ha' : a' ∈ l) (h : a ≠ a') :
    (∃ P M Q, l = P ++ a :: (M ++ a' :: Q)) ∨ (∃ P M Q, l = P ++ a' :: (M ++ a :: Q)) := by
  obtain ⟨P, R, rfl⟩ := List.append_of_mem ha
  rw [List.mem_append, List.mem_cons] at ha'
  rcases ha' with ha' | ha' | ha'
  · obtain ⟨P₁, M, rfl⟩ := List.append_of_mem ha'
    exact Or.inr ⟨P₁, M, R, by simp⟩
  · exact absurd ha'.symm h
  · obtain ⟨M, Q, rfl⟩ := List.append_of_mem ha'
    exact Or.inl ⟨P, M, Q, rfl⟩

lemma after_ne_of_split {E : Finset Chord} {P M Q : List Step} {a a' : Step}
    (hw : S.IsWalk E (P ++ a :: (M ++ a' :: Q))) (hv : ∀ s ∈ P ++ a :: (M ++ a' :: Q), s.Valid S)
    (hn : ((P ++ a :: (M ++ a' :: Q)).map Step.chord).Nodup) :
    S.after a ≠ S.after a' ∧ S.before a ≠ S.before a' := by
  have hw' := (isWalk_append.1 hw).2
  rw [isWalk_cons] at hw'
  have hw'' := hw'.2
  have e1 : S.lastRegion (S.after a) (M ++ [a']) = S.after a' := by simp
  have e2 : S.lastRegion (S.before a) (a :: M) = S.before a' := by
    have := (isWalk_append.1 hw'').2
    rw [isWalk_cons] at this
    simp [this.1]
  have sub1 : List.Sublist (M ++ [a']) (P ++ a :: (M ++ a' :: Q)) := by
    apply List.sublist_append_of_sublist_right
    apply List.Sublist.cons
    exact List.Sublist.append (List.Sublist.refl M) (List.Sublist.cons_cons a' (List.nil_sublist Q))
  have sub2 : List.Sublist (a :: M) (P ++ a :: (M ++ a' :: Q)) := by
    apply List.sublist_append_of_sublist_right
    exact List.Sublist.cons_cons _ (List.sublist_append_left _ _)
  constructor
  · intro h
    have w1 : S.IsWalk (S.after a) (M ++ [a']) := by
      have := (isWalk_append.1 hw'').1
      refine isWalk_append.2 ⟨this, ?_⟩
      have h3 := (isWalk_append.1 hw'').2
      exact ⟨(isWalk_cons.1 h3).1, trivial⟩
    exact lastRegion_ne w1 (fun s hs => hv s (sub1.subset hs)) (nodup_of_sublist hn sub1)
      (by simp) (e1.trans h.symm)
  · intro h
    have w2 : S.IsWalk (S.before a) (a :: M) := ⟨rfl, (isWalk_append.1 hw'').1⟩
    exact lastRegion_ne w2 (fun s hs => hv s (sub2.subset hs)) (nodup_of_sublist hn sub2)
      (by simp) (e2.trans h.symm)

/-- A walk visits a region at most once: the region after a crossing determines the crossing. -/
lemma after_injOn {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {a a' : Step} (ha : a ∈ l)
    (ha' : a' ∈ l) (h : S.after a = S.after a') : a = a' := by
  by_contra hne
  rcases two_cases ha ha' hne with ⟨P, M, Q, rfl⟩ | ⟨P, M, Q, rfl⟩
  · exact (after_ne_of_split hw hv hn).1 h
  · exact (after_ne_of_split hw hv hn).1 h.symm

lemma before_injOn {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {a a' : Step} (ha : a ∈ l)
    (ha' : a' ∈ l) (h : S.before a = S.before a') : a = a' := by
  by_contra hne
  rcases two_cases ha ha' hne with ⟨P, M, Q, rfl⟩ | ⟨P, M, Q, rfl⟩
  · exact (after_ne_of_split hw hv hn).2 h
  · exact (after_ne_of_split hw hv hn).2 h.symm

/-- An arc has at most one piece in each region. -/
lemma seg_unique {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {e e' : Step × Step}
    (he : e ∈ segs l) (he' : e' ∈ segs l) (h : S.after e.1 = S.after e'.1) : e = e' := by
  have h1 := after_injOn hw hv hn (mem_of_mem_segs he).1 (mem_of_mem_segs he').1 h
  have h2 : S.before e.2 = S.before e'.2 := by
    rw [hw.before_snd he, hw.before_snd he', h]
  have h3 := before_injOn hw hv hn (mem_of_mem_segs he).2 (mem_of_mem_segs he').2 h2
  exact Prod.ext h1 h3

/-! ### Uniqueness of paths -/

lemma before_eq_or_after_eq {s u : Step} (h : s.chord = u.chord) :
    S.before s = S.before u ∨ S.before s = S.after u := by
  rcases before_after_cases (S := S) s with ⟨hs, -⟩ | ⟨hs, -⟩ <;>
    rcases before_after_cases (S := S) u with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ <;>
    simp_all

/-- Two walks with the same first and last regions cross the same chords in the same order. -/
theorem map_chord_eq_of_lastRegion_eq : ∀ {E : Finset Chord} {l₁ l₂ : List Step},
    S.IsWalk E l₁ → S.IsWalk E l₂ → (∀ s ∈ l₁, s.Valid S) → (∀ s ∈ l₂, s.Valid S) →
    (l₁.map Step.chord).Nodup → (l₂.map Step.chord).Nodup →
    S.lastRegion E l₁ = S.lastRegion E l₂ → l₁.map Step.chord = l₂.map Step.chord := by
  intro E l₁
  induction l₁ generalizing E with
  | nil =>
    intro l₂ _ h₂ _ v₂ _ n₂ he
    cases l₂ with
    | nil => rfl
    | cons t l₂ => exact absurd he.symm (lastRegion_ne h₂ v₂ n₂ (List.cons_ne_nil _ _))
  | cons s l₁ ih =>
    intro l₂ h₁ h₂ v₁ v₂ n₁ n₂ he
    cases l₂ with
    | nil => exact absurd he (lastRegion_ne h₁ v₁ n₁ (List.cons_ne_nil _ _))
    | cons t l₂ =>
      have hs := (v₁ s List.mem_cons_self).1
      by_cases hst : s.chord = t.chord
      · have hb : S.before s = S.before t := by
          rw [(isWalk_cons.1 h₁).1, (isWalk_cons.1 h₂).1]
        have ha := after_eq_of_before_eq hs hst hb
        simp only [List.map_cons, hst, List.cons.injEq, true_and]
        apply ih (E := S.after s) (isWalk_cons.1 h₁).2
        · rw [ha]
          exact (isWalk_cons.1 h₂).2
        · exact fun u hu => v₁ u (List.mem_cons_of_mem _ hu)
        · exact fun u hu => v₂ u (List.mem_cons_of_mem _ hu)
        · exact (List.nodup_cons.1 n₁).2
        · exact (List.nodup_cons.1 n₂).2
        · rw [lastRegion_cons, lastRegion_cons, ha] at he
          rw [ha]
          exact he
      · exfalso
        have key₁ := mem_lastRegion_iff (W := t.chord) h₁ v₁ n₁
        have key₂ := mem_lastRegion_iff (W := t.chord) h₂ v₂ n₂
        rw [he, key₂] at key₁
        have hmem : t.chord ∈ (s :: l₁).map Step.chord := by
          by_contra hM
          have ht : t.chord ∈ (t :: l₂).map Step.chord := by simp
          tauto
        rw [List.map_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · exact hst h.symm
        obtain ⟨u, hu, hut⟩ := List.mem_map.1 h
        obtain ⟨P, Q, rfl⟩ := List.append_of_mem hu
        have hE : E = S.before t := (isWalk_cons.1 h₂).1.symm
        have hv' : ∀ x ∈ [] ++ s :: (P ++ u :: Q), x.Valid S := by simpa using v₁
        have hn' : (([] ++ s :: (P ++ u :: Q)).map Step.chord).Nodup := by simpa using n₁
        have hw' : S.IsWalk (S.lastRegion E []) ([] ++ s :: (P ++ u :: Q)) := by simpa using h₁
        rcases before_eq_or_after_eq (S := S) hut.symm with h' | h'
        · -- the walk returns to `E` just before crossing `u`
          have := (after_ne_of_split (E := S.lastRegion E []) (P := []) hw' hv' hn').2
          rw [(isWalk_cons.1 h₁).1, hE, h'] at this
          exact this rfl
        · have hlast : S.lastRegion E (s :: (P ++ [u])) = E := by
            rw [← List.cons_append, lastRegion_concat, hE, h']
          have w : S.IsWalk E (s :: (P ++ [u])) := by
            have := (isWalk_append (l₁ := s :: (P ++ [u])) (l₂ := Q)).1 (by simpa using h₁)
            exact this.1
          have sub : List.Sublist (s :: (P ++ [u])) (s :: (P ++ u :: Q)) := by
            apply List.Sublist.cons_cons
            exact List.Sublist.append (List.Sublist.refl P) (List.Sublist.cons_cons u (List.nil_sublist Q))
          exact lastRegion_ne w (fun x hx => v₁ x (sub.subset hx)) (nodup_of_sublist n₁ sub)
            (List.cons_ne_nil _ _) hlast

/-! ### Peripheral half-disks -/

/-- A walk can enter a peripheral half-disk only at its first crossing. -/
lemma eq_cons_of_isLeaf_before {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {u : Step} (hu : u ∈ l)
    (hleaf : S.IsLeaf (S.before u)) : ∃ Q, l = u :: Q := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hu
  rcases List.eq_nil_or_concat P with rfl | ⟨P', p, rfl⟩
  · exact ⟨Q, rfl⟩
  · exfalso
    rw [List.concat_eq_append] at hw hv hn
    have h1 : S.before u = S.after p := by
      have := (isWalk_append.1 hw).2
      rw [isWalk_cons] at this
      rw [this.1, lastRegion_concat]
    have hp := chord_mem_boundary_after (hv p (by simp)).1
    have hu' := chord_mem_boundary_before (hv u (by simp)).1
    rw [← h1] at hp
    have sub : List.Sublist [p, u] (P' ++ [p] ++ u :: Q) :=
      List.Sublist.append (List.sublist_append_right P' [p]) (List.Sublist.cons_cons u (List.nil_sublist Q))
    exact chord_ne_of_sublist hn sub (hleaf.eq hp hu')

/-- A walk can leave a peripheral half-disk only at its last crossing. -/
lemma eq_concat_of_isLeaf_after {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {u : Step} (hu : u ∈ l)
    (hleaf : S.IsLeaf (S.after u)) : ∃ P, l = P ++ [u] := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hu
  cases Q with
  | nil => exact ⟨P, rfl⟩
  | cons q Q =>
    exfalso
    have h1 : S.before q = S.after u := by
      have := (isWalk_append.1 hw).2
      exact (isWalk_cons.1 (isWalk_cons.1 this).2).1
    have hq := chord_mem_boundary_before (hv q (by simp)).1
    have hu' := chord_mem_boundary_after (hv u (by simp)).1
    rw [h1] at hq
    have sub : List.Sublist [u, q] (P ++ u :: q :: Q) :=
      List.sublist_append_of_sublist_right
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist Q)))
    exact chord_ne_of_sublist hn sub (hleaf.eq hu' hq)

/-- A peripheral half-disk contains no piece of an arc. -/
lemma not_isLeaf_of_mem_segs {E : Finset Chord} {l : List Step} (hw : S.IsWalk E l)
    (hv : ∀ s ∈ l, s.Valid S) (hn : (l.map Step.chord).Nodup) {e : Step × Step}
    (he : e ∈ segs l) : ¬ S.IsLeaf (S.after e.1) := by
  intro hleaf
  obtain ⟨P, Q, h⟩ := mem_segs_iff.1 he
  have hb := hw.before_snd he
  have h1 := chord_mem_boundary_after (hv _ (mem_of_mem_segs he).1).1
  have h2 := chord_mem_boundary_before (hv _ (mem_of_mem_segs he).2).1
  rw [hb] at h2
  have sub : List.Sublist [e.1, e.2] l := by
    rw [h]
    exact List.sublist_append_of_sublist_right
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
  exact chord_ne_of_sublist hn sub (hleaf.eq h1 h2)

lemma before_subset (s : Step) : S.before s ⊆ S.chords := by
  unfold before regionIn regionOut
  split_ifs <;> exact Finset.filter_subset _ _

lemma after_subset (s : Step) : S.after s ⊆ S.chords := by
  unfold after regionIn regionOut
  split_ifs <;> exact Finset.filter_subset _ _

end ChordSystem

/-! ### Designs -/

namespace Design

variable {ι : Type*} (d : Design ι)

lemma steps_valid (i : ι) : ∀ s ∈ (d.arc i).steps, s.Valid d.S :=
  fun s hs => (d.valid i).2.2.2 s hs

lemma isWalk (i : ι) : d.S.IsWalk (d.arc i).src (d.arc i).steps := (d.valid i).2.1

lemma nodup (i : ι) : ((d.arc i).steps.map Step.chord).Nodup := (d.valid i).2.2.1

/-- Different arcs have different keys. -/
lemma key_ne {i j : ι} (hij : i ≠ j) {s s' : Step} (hs : s ∈ (d.arc i).steps)
    (hs' : s' ∈ (d.arc j).steps) {k : ℚ} (hk : s.IsKey k) (hk' : s'.IsKey k) : False := by
  obtain ⟨h1, h2⟩ := Step.IsKey.unique (d.steps_valid i s hs) (d.steps_valid j s' hs') hk hk'
  exact d.distinct i j hij s hs s' hs' h1 h2

/-- Pieces of different arcs never interleave, whether or not they lie in a common region. -/
theorem noncross' {i j : ι} (hij : i ≠ j) {e e' : Step × Step} (he : e ∈ segs (d.arc i).steps)
    (he' : e' ∈ segs (d.arc j).steps) : ¬ Crosses (segKey e) (segKey e') := by
  by_cases hr : d.S.after e.1 = d.S.after e'.1
  · exact d.noncross i j hij e he e' he' hr
  obtain ⟨P, hP⟩ : ∃ P, ¬ (P ∈ d.S.after e.1 ↔ P ∈ d.S.after e'.1) := by
    by_contra h
    push Not at h
    exact hr (Finset.ext h)
  have hb := (d.isWalk i).before_snd he
  have hb' := (d.isWalk j).before_snd he'
  have v1 := d.steps_valid i _ (mem_of_mem_segs he).1
  have v2 := d.steps_valid i _ (mem_of_mem_segs he).2
  have v1' := d.steps_valid j _ (mem_of_mem_segs he').1
  have v2' := d.steps_valid j _ (mem_of_mem_segs he').2
  have hPc : P ∈ d.S.chords := by
    by_cases h : P ∈ d.S.after e.1
    · exact d.S.after_subset _ h
    · exact d.S.after_subset e'.1 (by tauto)
  have k1 := ChordSystem.inJ_keyAfter v1 hPc
  have k2 := ChordSystem.inJ_keyBefore v2 hPc
  have k1' := ChordSystem.inJ_keyAfter v1' hPc
  have k2' := ChordSystem.inJ_keyBefore v2' hPc
  rw [hb] at k2
  rw [hb'] at k2'
  unfold segKey
  by_cases h : P ∈ d.S.after e.1
  · have h' : P ∉ d.S.after e'.1 := by tauto
    exact (not_crosses_of_inJ (k1.2 h) (k2.2 h) (fun x => h' (k1'.1 x))
      (fun x => h' (k2'.1 x))).1
  · have h' : P ∈ d.S.after e'.1 := by tauto
    exact (not_crosses_of_inJ (k1'.2 h') (k2'.2 h') (fun x => h (k1.1 x))
      (fun x => h (k2.1 x))).2

end Design

end BurnsideDehn.Designs
