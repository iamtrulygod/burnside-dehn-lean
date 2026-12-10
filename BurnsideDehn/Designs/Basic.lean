/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib

/-!
# Designs in a disk: a combinatorial model

Ol'shanskii (*Polynomially-bounded Dehn functions of groups*, J. Comb. Algebra 2 (2018),
arXiv:1710.00550, §8) considers a *design* `(T, Q)` in the closed unit disk `D`: `T` is a finite set
of disjoint chords and `Q` a finite set of disjoint simple curves (*arcs*) in the open disk, where
an arc crosses a chord transversally at most once and the ends of an arc lie on no chord. The
length `|C|` of an arc is the number of chords crossing it. This file sets up a combinatorial model
of designs which records exactly what the paper uses, including the planarity of the arcs.

## The model

*Chords.* Cut the boundary circle at a point which is not an endpoint of a chord and label the
endpoints of the chords by integers, increasing counterclockwise. A chord is a pair `(a, b)` of
integers with `a < b`. Disjointness of the chords says that different chords have no common
endpoint and do not cross, i.e. there is no `a < c < b < d` with chords `(a, b)`, `(c, d)`
(`ChordSystem`).

*Regions.* The chords cut the disk into `#T + 1` regions. A region is determined by the set of
chords *enclosing* it, i.e. having the region on the side of the circle interval `(a, b)`. So we
record a region by this set: `regionIn V` is the region just inside the chord `V` and `regionOut V`
the region just outside `V`; the region outside all chords is `∅` (`IsRegion`). The chords on the
boundary of a region `E` are `boundary E`; a region with exactly one chord `T` on its boundary is
the peripheral half-disk `O_T` of the paper (`IsLeaf`).

*Arcs.* An arc which crosses the chords `T₁, …, Tₖ` in this order is recorded by its first region
`src` and the list of its crossings (`Step`): the chord, the position of the crossing point on the
chord (a rational number in `(0, 1)`, measured from the endpoint `a` to the endpoint `b`; only the
order of these numbers matters), and the direction (`inward`: from `regionOut` to `regionIn`).
Consecutive crossings must share a region (`IsWalk`) and the chords `Tᵢ` are distinct, since an arc
crosses a chord at most once. The length of the arc is `k`.

*Planarity.* Disjointness of the arcs means: two arcs never use the same crossing point
(`Design.distinct`), and inside each region the pieces of the arcs do not cross. A piece of an arc
inside a region `E` between two consecutive crossings is a curve joining two points of the
boundary of `E`, and `E` is a topological disk, so two such pieces of different arcs can be drawn
disjointly if and only if their endpoints do not interleave on the boundary circle of `E` (the end
pieces of an arc, containing its ends, join a boundary point to an interior point and can be
shrunk, so they impose nothing). We describe the cyclic order on the boundary of every region at
once by a *key* in `ℚ`: a crossing point at position `t` of the chord `V = (a, b)` gets the key
`a + t / 2` as seen from the outside of `V` and `a + 1 - t / 2` as seen from the inside
(`outKey`, `inKey`). Walking counterclockwise around the region just inside `P`, one meets the
chords `V` just inside `P` in increasing order of `a_V`, each traversed from `a_V` to `b_V`, and
then `P` itself from `b_P` back to `a_P`; the keys list these points in the same cyclic order. So the
pieces of two arcs inside a common region cross if and only if their key pairs interleave
(`Crosses`), and `Design.noncross` is exactly the disjointness of the arcs. Lemma
`Design.noncross'` shows that pieces in *different* regions never interleave, so the condition can
be used for all pairs of pieces.

*What is kept.* Lengths, subarcs (a subarc has a contiguous part of the list of crossed chords, and
every contiguous part comes from a subarc), the parallel relation (inclusion of the sets of crossed
chords) and Property `P(λ, n)` depend only on the lists of crossed chords. Every design of the
paper gives a design of the model with the same arcs, lengths and chord lists, so the results
proved for the model imply those of the paper.

## Main definitions

* `ChordSystem`, `ChordSystem.regionIn`, `regionOut`, `boundary`, `IsLeaf`.
* `Step`, `outKey`, `inKey`, `Step.keyBefore`, `Step.keyAfter`.
* `ChordSystem.IsWalk`, `ChordSystem.lastRegion`, `Arc`, `ChordSystem.ArcValid`.
* `segs`, `segKey`, `Crosses`, `Design`.
* `Parallel`, `Design.PropertyP` (Definition 8.1), `Design.totalLength` (`ℓ(Q)`).
-/

namespace BurnsideDehn.Designs

/-- A chord of the disk, given by the labels of its endpoints. -/
abbrev Chord := ℤ × ℤ

/-- A finite set of pairwise disjoint chords: no common endpoints and no crossings. -/
structure ChordSystem where
  /-- The chords. -/
  chords : Finset Chord
  lt : ∀ T ∈ chords, T.1 < T.2
  ne : ∀ T ∈ chords, ∀ T' ∈ chords, T ≠ T' →
    T.1 ≠ T'.1 ∧ T.1 ≠ T'.2 ∧ T.2 ≠ T'.1 ∧ T.2 ≠ T'.2
  noncross : ∀ T ∈ chords, ∀ T' ∈ chords, ¬ (T.1 < T'.1 ∧ T'.1 < T.2 ∧ T.2 < T'.2)

/-- One crossing of an arc with a chord: the chord, the position of the crossing point on it, and
whether the arc passes from the outside of the chord to the inside. -/
structure Step where
  /-- The chord crossed. -/
  chord : Chord
  /-- The position of the crossing point on the chord, in `(0, 1)`. -/
  pos : ℚ
  /-- `true` if the arc enters the inside of the chord. -/
  inward : Bool
  deriving DecidableEq

/-- The key of the point at position `t` of the chord `V`, seen from the outside of `V`. -/
def outKey (V : Chord) (t : ℚ) : ℚ := V.1 + t / 2

/-- The key of the point at position `t` of the chord `V`, seen from the inside of `V`. -/
def inKey (V : Chord) (t : ℚ) : ℚ := V.1 + 1 - t / 2

namespace Step

/-- The same crossing, traversed in the opposite direction. -/
def flip (s : Step) : Step := ⟨s.chord, s.pos, !s.inward⟩

/-- The key of the crossing point, seen from the region before the crossing. -/
def keyBefore (s : Step) : ℚ := if s.inward then outKey s.chord s.pos else inKey s.chord s.pos

/-- The key of the crossing point, seen from the region after the crossing. -/
def keyAfter (s : Step) : ℚ := if s.inward then inKey s.chord s.pos else outKey s.chord s.pos

@[simp] lemma flip_chord (s : Step) : s.flip.chord = s.chord := rfl
@[simp] lemma flip_pos (s : Step) : s.flip.pos = s.pos := rfl
@[simp] lemma flip_flip (s : Step) : s.flip.flip = s := by
  cases s; simp [flip]

@[simp] lemma keyBefore_flip (s : Step) : s.flip.keyBefore = s.keyAfter := by
  cases s with | mk V t b => cases b <;> rfl

@[simp] lemma keyAfter_flip (s : Step) : s.flip.keyAfter = s.keyBefore := by
  cases s with | mk V t b => cases b <;> rfl

end Step

namespace ChordSystem

variable (S : ChordSystem)

/-- The region just inside the chord `V`, recorded by the set of chords enclosing it. -/
def regionIn (V : Chord) : Finset Chord := S.chords.filter fun W => W.1 ≤ V.1 ∧ V.2 ≤ W.2

/-- The region just outside the chord `V`, recorded by the set of chords enclosing it. -/
def regionOut (V : Chord) : Finset Chord := S.chords.filter fun W => W.1 < V.1 ∧ V.2 < W.2

/-- Regions: the region outside all chords (`∅`) and the regions next to a chord. -/
def IsRegion (E : Finset Chord) : Prop :=
  E = ∅ ∨ ∃ V ∈ S.chords, E = S.regionIn V ∨ E = S.regionOut V

/-- The chords on the boundary of the region `E`. -/
def boundary (E : Finset Chord) : Finset Chord :=
  S.chords.filter fun V => S.regionOut V = E ∨ S.regionIn V = E

/-- A peripheral half-disk: a region with exactly one chord on its boundary. -/
def IsLeaf (E : Finset Chord) : Prop := (S.boundary E).card = 1

/-- The region before a crossing. -/
def before (s : Step) : Finset Chord := if s.inward then S.regionOut s.chord else S.regionIn s.chord

/-- The region after a crossing. -/
def after (s : Step) : Finset Chord := if s.inward then S.regionIn s.chord else S.regionOut s.chord

/-- A list of crossings is a walk from the region `E` if consecutive crossings share a region. -/
def IsWalk : Finset Chord → List Step → Prop
  | _, [] => True
  | E, s :: l => S.before s = E ∧ IsWalk (S.after s) l

/-- The last region of a walk from `E`. -/
def lastRegion : Finset Chord → List Step → Finset Chord
  | E, [] => E
  | _, s :: l => lastRegion (S.after s) l

end ChordSystem

/-- An arc: its first region and the list of its crossings. -/
structure Arc where
  /-- The region containing the first end of the arc. -/
  src : Finset Chord
  /-- The crossings, in order. -/
  steps : List Step

namespace Arc

/-- The chords crossed by the arc, in order. -/
def chordList (C : Arc) : List Chord := C.steps.map Step.chord

/-- The length `|C|` of the arc: the number of chords crossing it. -/
def length (C : Arc) : ℕ := C.steps.length

end Arc

/-- The conditions on one arc: it starts in a region, consecutive crossings share a region, it
crosses chords of the system, each at most once, at positions in `(0, 1)`. -/
def ChordSystem.ArcValid (S : ChordSystem) (C : Arc) : Prop :=
  S.IsRegion C.src ∧ S.IsWalk C.src C.steps ∧ C.chordList.Nodup ∧
    ∀ s ∈ C.steps, s.chord ∈ S.chords ∧ 0 < s.pos ∧ s.pos < 1

/-- The region containing the second end of an arc. -/
def ChordSystem.endRegion (S : ChordSystem) (C : Arc) : Finset Chord := S.lastRegion C.src C.steps

/-- Pairs of consecutive crossings: the pieces of the arc between two crossings. -/
def segs (l : List Step) : List (Step × Step) := l.zip l.tail

/-- The keys of the two ends of a piece, seen from the region containing the piece. -/
def segKey (e : Step × Step) : ℚ × ℚ := (e.1.keyAfter, e.2.keyBefore)

/-- `z` lies strictly between `u` and `v`. -/
def Between (u v z : ℚ) : Prop := (u < z ∧ z < v) ∨ (v < z ∧ z < u)

/-- The pairs `p` and `q` interleave: exactly one point of `p` lies between the points of `q`. -/
def Crosses (p q : ℚ × ℚ) : Prop := Xor (Between q.1 q.2 p.1) (Between q.1 q.2 p.2)

/-- A design: a chord system and a finite family of disjoint arcs. -/
structure Design (ι : Type*) where
  /-- The chords. -/
  S : ChordSystem
  /-- The arcs. -/
  arc : ι → Arc
  valid : ∀ i, S.ArcValid (arc i)
  /-- Different arcs never use the same crossing point. -/
  distinct : ∀ i j, i ≠ j → ∀ s ∈ (arc i).steps, ∀ s' ∈ (arc j).steps,
    s.chord = s'.chord → s.pos ≠ s'.pos
  /-- Pieces of different arcs inside a common region do not cross. -/
  noncross : ∀ i j, i ≠ j → ∀ e ∈ segs (arc i).steps, ∀ e' ∈ segs (arc j).steps,
    S.after e.1 = S.after e'.1 → ¬ Crosses (segKey e) (segKey e')

/-- `D₁ ∥ D₂`: every chord crossing `D₁` crosses `D₂` (arcs given by their chord lists). -/
def Parallel (D₁ D₂ : List Chord) : Prop := ∀ T ∈ D₁, T ∈ D₂

namespace Design

variable {ι : Type*}

/-- Property `P(λ, n)` (Definition 8.1): for any `n` different arcs `C₁, …, Cₙ` there are no
subarcs `D₁, …, Dₙ` with `|Dᵢ| > (1 - λ)|Cᵢ|` for all `i` and `D₁ ∥ D₂ ∥ ⋯ ∥ Dₙ`. A subarc is
given by its chord list, a contiguous part of the chord list of the arc. -/
def PropertyP (d : Design ι) (lam : ℝ) (n : ℕ) : Prop :=
  ∀ C : Fin n → ι, Function.Injective C → ∀ D : Fin n → List Chord,
    (∀ k, D k <:+: (d.arc (C k)).chordList) →
    (∀ k, (1 - lam) * ((d.arc (C k)).length : ℝ) < (D k).length) →
    ¬ ∀ (k : ℕ) (h : k + 1 < n), Parallel (D ⟨k, by omega⟩) (D ⟨k + 1, h⟩)

/-- The length `ℓ(Q)` of the set of arcs: the sum of the lengths of the arcs. -/
def totalLength [Fintype ι] (d : Design ι) : ℕ := ∑ i, (d.arc i).length

end Design

/-! ### Regions -/

namespace ChordSystem

variable {S : ChordSystem}

@[simp] lemma mem_regionIn {V W : Chord} :
    W ∈ S.regionIn V ↔ W ∈ S.chords ∧ W.1 ≤ V.1 ∧ V.2 ≤ W.2 := by
  simp [regionIn]

@[simp] lemma mem_regionOut {V W : Chord} :
    W ∈ S.regionOut V ↔ W ∈ S.chords ∧ W.1 < V.1 ∧ V.2 < W.2 := by
  simp [regionOut]

lemma self_mem_regionIn {V : Chord} (hV : V ∈ S.chords) : V ∈ S.regionIn V := by
  simp [hV]

lemma self_not_mem_regionOut (V : Chord) : V ∉ S.regionOut V := by
  simp

lemma regionIn_ne_regionOut {V : Chord} (hV : V ∈ S.chords) : S.regionIn V ≠ S.regionOut V :=
  fun h => self_not_mem_regionOut V (h ▸ self_mem_regionIn hV)

lemma mem_regionIn_iff_of_ne {V W : Chord} (hV : V ∈ S.chords) (h : W ≠ V) :
    W ∈ S.regionIn V ↔ W ∈ S.regionOut V := by
  simp only [mem_regionIn, mem_regionOut]
  constructor
  · rintro ⟨hW, h1, h2⟩
    obtain ⟨n1, -, -, n4⟩ := S.ne W hW V hV h
    exact ⟨hW, lt_of_le_of_ne h1 n1, lt_of_le_of_ne h2 (Ne.symm n4)⟩
  · rintro ⟨hW, h1, h2⟩
    exact ⟨hW, h1.le, h2.le⟩

lemma mem_regionOut_iff' {V P : Chord} (hV : V ∈ S.chords) (hP : P ∈ S.chords) :
    P ∈ S.regionOut V ↔ P.1 < V.1 ∧ V.1 < P.2 := by
  rw [mem_regionOut]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, lt_trans (S.lt V hV) h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hP, h1, ?_⟩
    have hne : P ≠ V := by
      rintro rfl
      exact lt_irrefl _ h1
    obtain ⟨-, -, -, n4⟩ := S.ne P hP V hV hne
    rcases lt_or_gt_of_ne n4 with h | h
    · exact absurd ⟨h1, h2, h⟩ (S.noncross P hP V hV)
    · exact h

lemma mem_regionIn_iff' {V P : Chord} (hV : V ∈ S.chords) (hP : P ∈ S.chords) :
    P ∈ S.regionIn V ↔ P.1 ≤ V.1 ∧ V.1 < P.2 := by
  by_cases h : P = V
  · subst h
    simp [hP, S.lt P hP]
  · rw [mem_regionIn_iff_of_ne hV h, mem_regionOut_iff' hV hP]
    obtain ⟨n1, -, -, -⟩ := S.ne P hP V hV h
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.le, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_ne h1 n1, h2⟩

/-! ### Before and after a crossing -/

lemma before_flip (s : Step) : S.before s.flip = S.after s := by
  cases s with | mk V t b => cases b <;> rfl

lemma after_flip (s : Step) : S.after s.flip = S.before s := by
  cases s with | mk V t b => cases b <;> rfl

lemma mem_after_iff_of_ne {s : Step} (hs : s.chord ∈ S.chords) {W : Chord} (h : W ≠ s.chord) :
    W ∈ S.after s ↔ W ∈ S.before s := by
  cases hi : s.inward
  · simp only [after, before, hi, Bool.false_eq_true, ite_false]
    exact (mem_regionIn_iff_of_ne hs h).symm
  · simp only [after, before, hi, ite_true]
    exact mem_regionIn_iff_of_ne hs h

lemma chord_mem_after_iff {s : Step} (hs : s.chord ∈ S.chords) :
    s.chord ∈ S.after s ↔ s.chord ∉ S.before s := by
  cases hi : s.inward
  · simp only [after, before, hi, Bool.false_eq_true, ite_false]
    simp [self_mem_regionIn hs, self_not_mem_regionOut]
  · simp only [after, before, hi, ite_true]
    simp [self_mem_regionIn hs, self_not_mem_regionOut]

/-- The two regions next to the chord of a crossing. -/
lemma before_after_cases (s : Step) :
    (S.before s = S.regionOut s.chord ∧ S.after s = S.regionIn s.chord) ∨
      (S.before s = S.regionIn s.chord ∧ S.after s = S.regionOut s.chord) := by
  cases hi : s.inward <;> simp [before, after, hi]

lemma chord_mem_boundary_before {s : Step} (hs : s.chord ∈ S.chords) :
    s.chord ∈ S.boundary (S.before s) := by
  cases hi : s.inward <;> simp [boundary, before, hi, hs]

lemma chord_mem_boundary_after {s : Step} (hs : s.chord ∈ S.chords) :
    s.chord ∈ S.boundary (S.after s) := by
  cases hi : s.inward <;> simp [boundary, after, hi, hs]

lemma IsLeaf.eq {E : Finset Chord} (h : S.IsLeaf E) {a b : Chord} (ha : a ∈ S.boundary E)
    (hb : b ∈ S.boundary E) : a = b := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  rw [hc, Finset.mem_singleton] at ha hb
  rw [ha, hb]

/-- A crossing is determined by its chord and the region before it. -/
lemma inward_eq_of_before_eq {s t : Step} (hs : s.chord ∈ S.chords) (hc : s.chord = t.chord)
    (hb : S.before s = S.before t) : s.inward = t.inward := by
  have hs' : t.chord ∈ S.chords := hc ▸ hs
  cases hi : s.inward <;> cases hj : t.inward <;> simp only [before, hi, hj] at hb ⊢ <;>
    simp_all [regionIn_ne_regionOut, (regionIn_ne_regionOut hs').symm]

lemma after_eq_of_before_eq {s t : Step} (hs : s.chord ∈ S.chords) (hc : s.chord = t.chord)
    (hb : S.before s = S.before t) : S.after s = S.after t := by
  have := inward_eq_of_before_eq hs hc hb
  simp [after, this, hc]

end ChordSystem

/-! ### Keys -/

/-- `k` lies in the key interval of the inside of the chord `P`. -/
def InJ (P : Chord) (k : ℚ) : Prop := (P.1 : ℚ) + 1 / 2 < k ∧ k < P.2

/-- The half-cell of a key: `2 a` for keys `a + t / 2`, `2 a + 1` for keys `a + 1 - t / 2`. -/
def half (k : ℚ) : ℤ := ⌊2 * k⌋

lemma cast_add_one_le {a b : ℤ} (h : a < b) : (a : ℚ) + 1 ≤ b := by
  have : a + 1 ≤ b := Int.add_one_le_iff.mpr h
  exact_mod_cast this

lemma int_cast_le {a b : ℤ} (h : a ≤ b) : (a : ℚ) ≤ b := by exact_mod_cast h

section keys

variable {t : ℚ} (h0 : 0 < t) (h1 : t < 1)
include h0 h1

lemma inJ_outKey {P V : Chord} : InJ P (outKey V t) ↔ P.1 < V.1 ∧ V.1 < P.2 := by
  unfold InJ outKey
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra h
      have := int_cast_le (not_lt.1 h)
      linarith
    · by_contra h
      have := int_cast_le (not_lt.1 h)
      linarith
  · rintro ⟨ha, hb⟩
    have := cast_add_one_le ha
    have := cast_add_one_le hb
    constructor <;> linarith

lemma inJ_inKey {P V : Chord} : InJ P (inKey V t) ↔ P.1 ≤ V.1 ∧ V.1 < P.2 := by
  unfold InJ inKey
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra h
      have := cast_add_one_le (not_le.1 h)
      linarith
    · by_contra h
      have := int_cast_le (not_lt.1 h)
      linarith
  · rintro ⟨ha, hb⟩
    have := int_cast_le ha
    have := cast_add_one_le hb
    constructor <;> linarith

lemma half_outKey (V : Chord) : half (outKey V t) = 2 * V.1 := by
  unfold half outKey
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma half_inKey (V : Chord) : half (inKey V t) = 2 * V.1 + 1 := by
  unfold half inKey
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma outKey_mem (V : Chord) : (V.1 : ℚ) < outKey V t ∧ outKey V t < V.1 + 1 / 2 := by
  unfold outKey
  constructor <;> linarith

lemma inKey_mem (V : Chord) : (V.1 : ℚ) + 1 / 2 < inKey V t ∧ inKey V t < V.1 + 1 := by
  unfold inKey
  constructor <;> linarith

end keys

namespace Step

/-- The conditions on a crossing of an arc in a chord system. -/
def Valid (S : ChordSystem) (s : Step) : Prop := s.chord ∈ S.chords ∧ 0 < s.pos ∧ s.pos < 1

/-- `k` is one of the two keys of the crossing `s`. -/
def IsKey (s : Step) (k : ℚ) : Prop := k = s.keyBefore ∨ k = s.keyAfter

variable {S : ChordSystem}

lemma keyBefore_mem {s : Step} (hs : s.Valid S) :
    (s.chord.1 : ℚ) < s.keyBefore ∧ s.keyBefore < s.chord.1 + 1 := by
  obtain ⟨-, h0, h1⟩ := hs
  have a := outKey_mem h0 h1 s.chord
  have b := inKey_mem h0 h1 s.chord
  unfold keyBefore
  split_ifs <;> constructor <;> linarith

lemma keyAfter_mem {s : Step} (hs : s.Valid S) :
    (s.chord.1 : ℚ) < s.keyAfter ∧ s.keyAfter < s.chord.1 + 1 := by
  obtain ⟨-, h0, h1⟩ := hs
  have a := outKey_mem h0 h1 s.chord
  have b := inKey_mem h0 h1 s.chord
  unfold keyAfter
  split_ifs <;> constructor <;> linarith

lemma IsKey.mem {s : Step} (hs : s.Valid S) {k : ℚ} (hk : s.IsKey k) :
    (s.chord.1 : ℚ) < k ∧ k < s.chord.1 + 1 := by
  rcases hk with rfl | rfl
  · exact keyBefore_mem hs
  · exact keyAfter_mem hs

/-- The half-cell of the key of a crossing seen from a region `E` next to it: `2 a + 1` if `E` is
inside the chord `(a, b)`, `2 a` otherwise. -/
lemma half_keyBefore {s : Step} (hs : s.Valid S) :
    half s.keyBefore = if s.chord ∈ S.before s then 2 * s.chord.1 + 1 else 2 * s.chord.1 := by
  obtain ⟨hc, h0, h1⟩ := hs
  cases hi : s.inward
  · simp [keyBefore, ChordSystem.before, hi, ChordSystem.self_mem_regionIn hc,
      half_inKey h0 h1]
  · simp [keyBefore, ChordSystem.before, hi, ChordSystem.self_not_mem_regionOut,
      half_outKey h0 h1]

lemma half_keyAfter {s : Step} (hs : s.Valid S) :
    half s.keyAfter = if s.chord ∈ S.after s then 2 * s.chord.1 + 1 else 2 * s.chord.1 := by
  obtain ⟨hc, h0, h1⟩ := hs
  cases hi : s.inward
  · simp [keyAfter, ChordSystem.after, hi, ChordSystem.self_not_mem_regionOut,
      half_outKey h0 h1]
  · simp [keyAfter, ChordSystem.after, hi, ChordSystem.self_mem_regionIn hc,
      half_inKey h0 h1]

/-- A key determines the crossing point: its chord and its position. -/
lemma IsKey.unique {s s' : Step} (hs : s.Valid S) (hs' : s'.Valid S) {k : ℚ} (hk : s.IsKey k)
    (hk' : s'.IsKey k) : s.chord = s'.chord ∧ s.pos = s'.pos := by
  have m := hk.mem hs
  have m' := hk'.mem hs'
  have hc : s.chord = s'.chord := by
    by_contra hne
    obtain ⟨n1, -, -, -⟩ := S.ne _ hs.1 _ hs'.1 hne
    rcases lt_or_gt_of_ne n1 with h | h
    · have := cast_add_one_le h
      linarith
    · have := cast_add_one_le h
      linarith
  refine ⟨hc, ?_⟩
  obtain ⟨-, a0, a1⟩ := hs
  obtain ⟨-, b0, b1⟩ := hs'
  have ho := outKey_mem a0 a1 s.chord
  have hi := inKey_mem a0 a1 s.chord
  have ho' := outKey_mem b0 b1 s'.chord
  have hi' := inKey_mem b0 b1 s'.chord
  rw [← hc] at ho' hi'
  rcases hk with rfl | rfl <;> rcases hk' with h | h <;>
    simp only [keyBefore, keyAfter] at h ⊢ <;> split_ifs at h ⊢ <;>
    simp only [outKey, inKey, ← hc] at h ho hi ho' hi' ⊢ <;> linarith

end Step

namespace ChordSystem

variable {S : ChordSystem}

lemma inJ_keyBefore {s : Step} (hs : s.Valid S) {P : Chord} (hP : P ∈ S.chords) :
    InJ P s.keyBefore ↔ P ∈ S.before s := by
  obtain ⟨hc, h0, h1⟩ := hs
  cases hi : s.inward
  · simp only [Step.keyBefore, before, hi, Bool.false_eq_true, ite_false]
    rw [inJ_inKey h0 h1, mem_regionIn_iff' hc hP]
  · simp only [Step.keyBefore, before, hi, ite_true]
    rw [inJ_outKey h0 h1, mem_regionOut_iff' hc hP]

lemma inJ_keyAfter {s : Step} (hs : s.Valid S) {P : Chord} (hP : P ∈ S.chords) :
    InJ P s.keyAfter ↔ P ∈ S.after s := by
  rw [← before_flip, ← Step.keyBefore_flip]
  exact inJ_keyBefore (s := s.flip) hs hP

end ChordSystem

/-! ### Crossing of key pairs -/

lemma between_comm {u v z : ℚ} : Between u v z ↔ Between v u z := by
  unfold Between
  tauto

lemma crosses_swap_left {a b : ℚ} {q : ℚ × ℚ} : Crosses (b, a) q ↔ Crosses (a, b) q := by
  unfold Crosses
  rw [xor_comm]

lemma crosses_swap_right {p : ℚ × ℚ} {u v : ℚ} : Crosses p (v, u) ↔ Crosses p (u, v) := by
  unfold Crosses
  simp only [between_comm (u := v) (v := u)]

/-- Pairs inside an interval `J` of the line and pairs outside it do not interleave. -/
lemma not_crosses_of_inJ {P : Chord} {a b u v : ℚ} (ha : InJ P a) (hb : InJ P b)
    (hu : ¬ InJ P u) (hv : ¬ InJ P v) :
    ¬ Crosses (a, b) (u, v) ∧ ¬ Crosses (u, v) (a, b) := by
  unfold InJ at ha hb hu hv
  have hu' : u ≤ (P.1 : ℚ) + 1 / 2 ∨ (P.2 : ℚ) ≤ u := by
    by_contra h
    push Not at h
    exact hu ⟨h.1, h.2⟩
  have hv' : v ≤ (P.1 : ℚ) + 1 / 2 ∨ (P.2 : ℚ) ≤ v := by
    by_contra h
    push Not at h
    exact hv ⟨h.1, h.2⟩
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold Crosses Between
  simp only [xor_iff_not_iff, not_not]
  constructor
  · rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;>
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (exfalso; linarith)
  · constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exfalso <;>
      rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;> linarith

end BurnsideDehn.Designs
