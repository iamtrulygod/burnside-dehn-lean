/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Bands

/-!
# The modified length of words and paths

The length function of W25 §8.1 and W20 §7.1 (W25 is Wagner, arXiv:2509.17841, W20 is Wagner,
arXiv:2010.05381; the papers take it from Ol'shanskii and Sapir).

Fix a real parameter `δ`. A letter of the groups of an S-machine has length `1` if it is a
q-letter or a θ-letter and length `δ` if it is an a-letter (`letterLen`). A (θ, a)-syllable is a
word with no q-letters, one θ-letter and one a-letter (`IsSyllable`); its length is `1`. A
decomposition of a word `w` is a factorization of `w` into letters and (θ, a)-syllables
(`IsDecomp`, given by the list of factors); its length is the sum of the lengths of the factors
(`decompLen`). The length `|w|` of `w` is the least length of a decomposition (`mlen`); the
minimum is attained (`isLeast_mlen`). The length of a path in a diagram is the length of its label
(`pathLen`; a path is given by the list of its darts).

## The parameter δ

The papers take `δ` to be a very small positive number (W25 §4, W20 §3.3); its smallness is used
only in later estimates. The statements of this file need no smallness: Lemma 8.1 (a) and the
lower bound of (c) hold for every `δ ≥ 0`, and the upper bound of (c) for every `δ`.

## Main definitions

* `SDiagram.letterLen`, `SDiagram.IsSyllable`, `SDiagram.IsFactor`, `SDiagram.factorLen`.
* `SDiagram.IsDecomp`, `SDiagram.decompLen`: decompositions and their lengths.
* `SDiagram.mlen`: the length `|w|` of a word.
* `SDiagram.tCount`, `SDiagram.aCount`: the numbers of θ-letters and of a-letters of a word.
* `SDiagram.pathLen`: the length of a path in a diagram.

## Main results

W25 Lemma 8.1 = W20 Lemma 7.1 = Lemma 6.2 of Ol'shanskii–Sapir, *Conjugacy problem in groups with
quadratic Dehn function* (W25 ref. [21], W20 ref. [23]), parts (a) and (c); parts (b) and (d)
are in `BurnsideDehn.SDiagram.LengthBands`.

* `SDiagram.max_le_mlen` (a): a word with `c` θ-letters and `d` a-letters has
  `|w| ≥ max(c, c + (d - c)δ)`; `max_le_pathLen` for paths.
* `SDiagram.mlen_append_le`, `SDiagram.mlen_add_mlen_sub_le` (c):
  `|s₁| + |s₂| - δ ≤ |s₁ s₂| ≤ |s₁| + |s₂|`; `pathLen_append_le`, `pathLen_add_pathLen_sub_le`
  for paths.
* `SDiagram.mlen_invRev`: `|w⁻¹| = |w|`, so the length of a path does not depend on the
  direction in which it is read.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

variable {Q : Type u} {Y : Type v} {R : Type w} (S : SMachine Q Y R)

/-! ### Letters, syllables and decompositions -/

/-- Every generator is exactly one of a q-letter, a θ-letter and an a-letter. -/
lemma kind_cases (x : S.Gen) :
    (isQ S x = true ∧ isT S x = false ∧ isTape S x = false) ∨
      (isQ S x = false ∧ isT S x = true ∧ isTape S x = false) ∨
      (isQ S x = false ∧ isT S x = false ∧ isTape S x = true) := by
  rcases x with q | a | t <;> simp [isQ, isT, isTape]

/-- The length of a letter (W25 §8.1): `δ` for an a-letter, `1` for a q-letter or a θ-letter. -/
def letterLen (δ : ℝ) (p : S.Gen × Bool) : ℝ := if isTape S p.1 = true then δ else 1

/-- The two letters `p p'` form a (θ, a)-syllable: one is a θ-letter and the other an a-letter. -/
def syl (p p' : S.Gen × Bool) : Bool :=
  (isT S p.1 && isTape S p'.1) || (isTape S p.1 && isT S p'.1)

/-- A (θ, a)-syllable (W25 §8.1): a word with no q-letters, one θ-letter and one a-letter. -/
def IsSyllable (u : Word S.Gen) : Prop :=
  u.countP (fun p => isQ S p.1) = 0 ∧ u.countP (fun p => isT S p.1) = 1 ∧
    u.countP (fun p => isTape S p.1) = 1

/-- The (θ, a)-syllables are the two-letter words `θ^{±1} a^{±1}` and `a^{±1} θ^{±1}`. -/
theorem isSyllable_iff {u : Word S.Gen} :
    IsSyllable S u ↔ ∃ p p', u = [p, p'] ∧ syl S p p' = true := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    rcases u with _ | ⟨p, _ | ⟨p', _ | ⟨p'', rest⟩⟩⟩
    · simp at h2
    · rcases p with ⟨q | a | t, b⟩ <;> simp [isQ, isT, isTape] at h1 h2 h3
    · refine ⟨p, p', rfl, ?_⟩
      rcases p with ⟨q | a | t, b⟩ <;> rcases p' with ⟨q' | a' | t', b'⟩ <;>
        simp [isQ, isT, isTape, syl] at h1 h2 h3 ⊢
    · rcases p with ⟨q | a | t, b⟩ <;> rcases p' with ⟨q' | a' | t', b'⟩ <;>
        rcases p'' with ⟨q'' | a'' | t'', b''⟩ <;>
        simp [isQ, isT, isTape] at h1 h2 h3
  · rintro ⟨p, p', rfl, h⟩
    rcases p with ⟨q | a | t, b⟩ <;> rcases p' with ⟨q' | a' | t', b'⟩ <;>
      simp [isQ, isT, isTape, syl, IsSyllable] at h ⊢

/-- A factor of a decomposition: a letter or a (θ, a)-syllable. -/
def IsFactor (u : Word S.Gen) : Prop := u.length = 1 ∨ IsSyllable S u

/-- The length of a factor: the length of its letter if it is a letter, `1` if it is a
(θ, a)-syllable (W25 §8.1). -/
def factorLen (δ : ℝ) : Word S.Gen → ℝ
  | [p] => letterLen S δ p
  | _ => 1

/-- A decomposition of `w` (W25 §8.1): a factorization `w = u₁ ⋯ u_k` into letters and
(θ, a)-syllables, given by the list `[u₁, …, u_k]` of its factors. -/
def IsDecomp (w : Word S.Gen) (l : List (Word S.Gen)) : Prop :=
  l.flatten = w ∧ ∀ u ∈ l, IsFactor S u

/-- The length of a decomposition: the sum of the lengths of its factors (W25 §8.1). -/
def decompLen (δ : ℝ) (l : List (Word S.Gen)) : ℝ := (l.map (factorLen S δ)).sum

/-- The lengths of the decompositions of `w`. -/
def decompLens (δ : ℝ) (w : Word S.Gen) : Set ℝ := decompLen S δ '' {l | IsDecomp S w l}

/-- The (modified) length `|w|` of a word (W25 §8.1, W20 §7.1): the minimum of the lengths of its
decompositions. The minimum exists (`isLeast_mlen`). -/
def mlen (δ : ℝ) (w : Word S.Gen) : ℝ := sInf (decompLens S δ w)

/-- The number of θ-letters of a word. -/
def tCount (w : Word S.Gen) : ℕ := w.countP fun p => isT S p.1

/-- The number of a-letters of a word. -/
def aCount (w : Word S.Gen) : ℕ := w.countP fun p => isTape S p.1

variable {S}

lemma isFactor_singleton (p : S.Gen × Bool) : IsFactor S [p] := Or.inl rfl

lemma isFactor_pair {p p' : S.Gen × Bool} (h : syl S p p' = true) : IsFactor S [p, p'] :=
  Or.inr ((isSyllable_iff S).mpr ⟨p, p', rfl, h⟩)

lemma IsFactor.cases {u : Word S.Gen} (h : IsFactor S u) :
    (∃ p, u = [p]) ∨ ∃ p p', u = [p, p'] ∧ syl S p p' = true := by
  rcases h with h | h
  · exact Or.inl (List.length_eq_one_iff.mp h)
  · exact Or.inr ((isSyllable_iff S).mp h)

lemma letterLen_add_letterLen {δ : ℝ} {p p' : S.Gen × Bool} (h : syl S p p' = true) :
    letterLen S δ p + letterLen S δ p' = 1 + δ := by
  rcases p with ⟨q | a | t, b⟩ <;> rcases p' with ⟨q' | a' | t', b'⟩ <;>
    simp [syl, isT, isTape, letterLen] at h ⊢; ring

lemma decompLen_nil (δ : ℝ) : decompLen S δ [] = 0 := rfl

lemma decompLen_cons (δ : ℝ) (u : Word S.Gen) (l : List (Word S.Gen)) :
    decompLen S δ (u :: l) = factorLen S δ u + decompLen S δ l := by
  simp [decompLen]

lemma decompLen_append (δ : ℝ) (l l' : List (Word S.Gen)) :
    decompLen S δ (l ++ l') = decompLen S δ l + decompLen S δ l' := by
  simp [decompLen]

lemma IsDecomp.cons {w : Word S.Gen} {l : List (Word S.Gen)} (h : IsDecomp S w l)
    {u : Word S.Gen} (hu : IsFactor S u) : IsDecomp S (u ++ w) (u :: l) := by
  refine ⟨by rw [List.flatten_cons, h.1], ?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hu
  · exact h.2 v hv

lemma IsDecomp.append {w w' : Word S.Gen} {l l' : List (Word S.Gen)} (h : IsDecomp S w l)
    (h' : IsDecomp S w' l') : IsDecomp S (w ++ w') (l ++ l') := by
  refine ⟨by rw [List.flatten_append, h.1, h'.1], ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h.2 v hv
  · exact h'.2 v hv

lemma isDecomp_nil : IsDecomp S [] [] := ⟨rfl, by simp⟩

lemma IsDecomp.tail {w : Word S.Gen} {u : Word S.Gen} {l : List (Word S.Gen)}
    (h : IsDecomp S w (u :: l)) : IsDecomp S l.flatten l :=
  ⟨rfl, fun v hv => h.2 v (List.mem_cons_of_mem _ hv)⟩

/-! ### The length is a minimum -/

variable (S)

/-- The least length of a decomposition, computed letter by letter. -/
def mlenAux (δ : ℝ) : Word S.Gen → ℝ
  | [] => 0
  | [p] => letterLen S δ p
  | p :: p' :: w =>
    if syl S p p' = true then min (letterLen S δ p + mlenAux δ (p' :: w)) (1 + mlenAux δ w)
    else letterLen S δ p + mlenAux δ (p' :: w)

variable {S}

lemma mlenAux_cons_le (δ : ℝ) (p : S.Gen × Bool) (w : Word S.Gen) :
    mlenAux S δ (p :: w) ≤ letterLen S δ p + mlenAux S δ w := by
  cases w with
  | nil => simp [mlenAux]
  | cons p' w =>
    simp only [mlenAux]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

lemma mlenAux_syl_le (δ : ℝ) {p p' : S.Gen × Bool} (h : syl S p p' = true) (w : Word S.Gen) :
    mlenAux S δ (p :: p' :: w) ≤ 1 + mlenAux S δ w := by
  simp only [mlenAux, h, ite_true]
  exact min_le_right _ _

theorem mlenAux_le_decompLen (δ : ℝ) {w : Word S.Gen} {l : List (Word S.Gen)}
    (h : IsDecomp S w l) : mlenAux S δ w ≤ decompLen S δ l := by
  induction l generalizing w with
  | nil =>
    obtain ⟨rfl, -⟩ := h
    simp [mlenAux, decompLen]
  | cons u l ih =>
    have hl := ih h.tail
    obtain ⟨hw, hf⟩ := h
    rw [List.flatten_cons] at hw
    subst hw
    rw [decompLen_cons]
    rcases (hf u List.mem_cons_self).cases with ⟨p, rfl⟩ | ⟨p, p', rfl, hs⟩
    · have := mlenAux_cons_le δ p l.flatten
      simp only [List.singleton_append, factorLen] at this ⊢
      linarith
    · have := mlenAux_syl_le δ hs l.flatten
      simp only [List.cons_append, List.nil_append, factorLen] at this ⊢
      linarith

theorem exists_isDecomp_mlenAux (δ : ℝ) :
    ∀ w : Word S.Gen, ∃ l, IsDecomp S w l ∧ decompLen S δ l = mlenAux S δ w
  | [] => ⟨[], isDecomp_nil, rfl⟩
  | [p] => ⟨[[p]], isDecomp_nil.cons (isFactor_singleton p), by
      simp [decompLen, factorLen, mlenAux]⟩
  | p :: p' :: w => by
    obtain ⟨l₁, h₁, e₁⟩ := exists_isDecomp_mlenAux δ (p' :: w)
    obtain ⟨l₂, h₂, e₂⟩ := exists_isDecomp_mlenAux δ w
    have d₁ : IsDecomp S (p :: p' :: w) ([p] :: l₁) := h₁.cons (isFactor_singleton p)
    have L₁ : decompLen S δ ([p] :: l₁) = letterLen S δ p + mlenAux S δ (p' :: w) := by
      rw [decompLen_cons, e₁]
      rfl
    by_cases hs : syl S p p' = true
    · have d₂ : IsDecomp S (p :: p' :: w) ([p, p'] :: l₂) := h₂.cons (isFactor_pair hs)
      have L₂ : decompLen S δ ([p, p'] :: l₂) = 1 + mlenAux S δ w := by
        rw [decompLen_cons, e₂]
        rfl
      simp only [mlenAux, hs, ite_true]
      rcases min_cases (letterLen S δ p + mlenAux S δ (p' :: w)) (1 + mlenAux S δ w) with
        ⟨hm, -⟩ | ⟨hm, -⟩
      · exact ⟨_, d₁, by rw [hm, L₁]⟩
      · exact ⟨_, d₂, by rw [hm, L₂]⟩
    · simp only [mlenAux, hs]
      exact ⟨_, d₁, L₁⟩

variable (S)

theorem isLeast_mlenAux (δ : ℝ) (w : Word S.Gen) :
    IsLeast (decompLens S δ w) (mlenAux S δ w) := by
  obtain ⟨l, hl, he⟩ := exists_isDecomp_mlenAux δ w
  exact ⟨⟨l, hl, he⟩, by rintro _ ⟨l', hl', rfl⟩; exact mlenAux_le_decompLen δ hl'⟩

lemma mlen_eq_mlenAux (δ : ℝ) (w : Word S.Gen) : mlen S δ w = mlenAux S δ w :=
  (isLeast_mlenAux S δ w).csInf_eq

/-- The length of a word is the least length of a decomposition: the minimum exists. -/
theorem isLeast_mlen (δ : ℝ) (w : Word S.Gen) : IsLeast (decompLens S δ w) (mlen S δ w) := by
  rw [mlen_eq_mlenAux]
  exact isLeast_mlenAux S δ w

variable {S}

lemma mlen_le_decompLen (δ : ℝ) {w : Word S.Gen} {l : List (Word S.Gen)} (h : IsDecomp S w l) :
    mlen S δ w ≤ decompLen S δ l :=
  (isLeast_mlen S δ w).2 ⟨l, h, rfl⟩

lemma exists_isDecomp_mlen (δ : ℝ) (w : Word S.Gen) :
    ∃ l, IsDecomp S w l ∧ decompLen S δ l = mlen S δ w := (isLeast_mlen S δ w).1

@[simp] lemma mlen_nil (δ : ℝ) : mlen S δ [] = 0 := by
  rw [mlen_eq_mlenAux]
  rfl

@[simp] lemma mlen_singleton (δ : ℝ) (p : S.Gen × Bool) : mlen S δ [p] = letterLen S δ p := by
  rw [mlen_eq_mlenAux]
  rfl

/-! ### Lemma 8.1 (a) -/

lemma factor_bound {δ : ℝ} (hδ : 0 ≤ δ) {u : Word S.Gen} (hu : IsFactor S u) :
    (tCount S u : ℝ) ≤ factorLen S δ u ∧
      (tCount S u : ℝ) + ((aCount S u : ℝ) - tCount S u) * δ ≤ factorLen S δ u := by
  rcases hu.cases with ⟨p, rfl⟩ | ⟨p, p', rfl, hs⟩
  · rcases p with ⟨q | a | t, b⟩ <;>
      simp [tCount, aCount, factorLen, letterLen, isT, isTape, hδ]
  · rcases p with ⟨q | a | t, b⟩ <;> rcases p' with ⟨q' | a' | t', b'⟩ <;>
      simp [syl, isT, isTape] at hs <;> simp [tCount, aCount, factorLen, isT, isTape]

lemma tCount_append (u v : Word S.Gen) : tCount S (u ++ v) = tCount S u + tCount S v :=
  List.countP_append

lemma aCount_append (u v : Word S.Gen) : aCount S (u ++ v) = aCount S u + aCount S v :=
  List.countP_append

lemma decomp_bound {δ : ℝ} (hδ : 0 ≤ δ) {w : Word S.Gen} {l : List (Word S.Gen)}
    (h : IsDecomp S w l) :
    (tCount S w : ℝ) ≤ decompLen S δ l ∧
      (tCount S w : ℝ) + ((aCount S w : ℝ) - tCount S w) * δ ≤ decompLen S δ l := by
  induction l generalizing w with
  | nil =>
    obtain ⟨rfl, -⟩ := h
    simp [tCount, aCount, decompLen]
  | cons u l ih =>
    obtain ⟨i1, i2⟩ := ih h.tail
    obtain ⟨f1, f2⟩ := factor_bound hδ (h.2 u List.mem_cons_self)
    obtain ⟨hw, -⟩ := h
    rw [List.flatten_cons] at hw
    subst hw
    rw [decompLen_cons, tCount_append, aCount_append]
    push_cast
    constructor <;> nlinarith

/-- **W25 Lemma 8.1 (a)** (W20 Lemma 7.1 (a); Ol'shanskii–Sapir, *Conjugacy problem in groups with
quadratic Dehn function*, Lemma 6.2): a word with `c` θ-letters and `d` a-letters has length
`|w| ≥ max(c, c + (d - c)δ)`, for every `δ ≥ 0`. -/
theorem max_le_mlen {δ : ℝ} (hδ : 0 ≤ δ) (w : Word S.Gen) :
    max (tCount S w : ℝ) ((tCount S w : ℝ) + ((aCount S w : ℝ) - tCount S w) * δ) ≤
      mlen S δ w := by
  obtain ⟨l, hl, he⟩ := exists_isDecomp_mlen δ w
  rw [← he]
  exact max_le (decomp_bound hδ hl).1 (decomp_bound hδ hl).2

lemma tCount_le_mlen {δ : ℝ} (hδ : 0 ≤ δ) (w : Word S.Gen) : (tCount S w : ℝ) ≤ mlen S δ w :=
  (le_max_left _ _).trans (max_le_mlen hδ w)

lemma mlen_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (w : Word S.Gen) : 0 ≤ mlen S δ w :=
  (Nat.cast_nonneg _).trans (tCount_le_mlen hδ w)

/-! ### Lemma 8.1 (c) -/

/-- **W25 Lemma 8.1 (c)**, upper bound: `|s₁ s₂| ≤ |s₁| + |s₂|`. -/
theorem mlen_append_le (δ : ℝ) (s₁ s₂ : Word S.Gen) :
    mlen S δ (s₁ ++ s₂) ≤ mlen S δ s₁ + mlen S δ s₂ := by
  obtain ⟨l₁, h₁, e₁⟩ := exists_isDecomp_mlen δ s₁
  obtain ⟨l₂, h₂, e₂⟩ := exists_isDecomp_mlen δ s₂
  rw [← e₁, ← e₂, ← decompLen_append]
  exact mlen_le_decompLen δ (h₁.append h₂)

/-- A decomposition of `s₁ s₂` gives decompositions of `s₁` and of `s₂` whose lengths add up to at
most its length plus `δ` (the cost of cutting a syllable that straddles the two). -/
theorem exists_split_decomp {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (l : List (Word S.Gen)) (s₁ s₂ : Word S.Gen), IsDecomp S (s₁ ++ s₂) l →
      ∃ l₁ l₂, IsDecomp S s₁ l₁ ∧ IsDecomp S s₂ l₂ ∧
        decompLen S δ l₁ + decompLen S δ l₂ ≤ decompLen S δ l + δ
  | [], s₁, s₂, h => by
    obtain ⟨he, -⟩ := h
    have h' : s₁ ++ s₂ = [] := he.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h'
    exact ⟨[], [], isDecomp_nil, isDecomp_nil, by simp [decompLen, hδ]⟩
  | u :: l, [], s₂, h => ⟨[], u :: l, isDecomp_nil, by simpa using h, by
      simp [decompLen_nil]; linarith⟩
  | u :: l, p :: s₁, s₂, h => by
    have hl := h.tail
    obtain ⟨hw, hf⟩ := h
    rw [List.flatten_cons] at hw
    rcases (hf u List.mem_cons_self).cases with ⟨x, rfl⟩ | ⟨x, y, rfl, hs⟩
    · simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      obtain ⟨l₁, l₂, h₁, h₂, hle⟩ := exists_split_decomp hδ l s₁ s₂ (hw ▸ hl)
      refine ⟨[x] :: l₁, l₂, h₁.cons (isFactor_singleton x), h₂, ?_⟩
      rw [decompLen_cons, decompLen_cons]
      linarith
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      cases s₁ with
      | nil =>
        simp only [List.nil_append] at hw
        subst hw
        refine ⟨[[x]], [y] :: l, isDecomp_nil.cons (isFactor_singleton x),
          hl.cons (isFactor_singleton y), ?_⟩
        have := letterLen_add_letterLen (δ := δ) hs
        simp only [decompLen_cons, decompLen_nil, factorLen]
        linarith
      | cons z s₁ =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, hw⟩ := hw
        obtain ⟨l₁, l₂, h₁, h₂, hle⟩ := exists_split_decomp hδ l s₁ s₂ (hw ▸ hl)
        refine ⟨[x, y] :: l₁, l₂, h₁.cons (isFactor_pair hs), h₂, ?_⟩
        rw [decompLen_cons, decompLen_cons]
        linarith

/-- **W25 Lemma 8.1 (c)**, lower bound: `|s₁| + |s₂| - δ ≤ |s₁ s₂|`, for every `δ ≥ 0`. -/
theorem mlen_add_mlen_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (s₁ s₂ : Word S.Gen) :
    mlen S δ s₁ + mlen S δ s₂ - δ ≤ mlen S δ (s₁ ++ s₂) := by
  obtain ⟨l, hl, he⟩ := exists_isDecomp_mlen δ (s₁ ++ s₂)
  obtain ⟨l₁, l₂, h₁, h₂, hle⟩ := exists_split_decomp hδ l s₁ s₂ hl
  have e₁ := mlen_le_decompLen δ h₁
  have e₂ := mlen_le_decompLen δ h₂
  linarith

/-! ### Reading backwards -/

lemma factorLen_invRev (δ : ℝ) (u : Word S.Gen) : factorLen S δ (FreeGroup.invRev u) = factorLen S δ u := by
  rcases u with _ | ⟨p, _ | ⟨p', rest⟩⟩
  · rfl
  · simp [FreeGroup.invRev, factorLen, letterLen]
  · have hlen : 2 ≤ (FreeGroup.invRev (p :: p' :: rest)).length := by
      rw [FreeGroup.invRev_length]
      simp
    obtain ⟨a, b, l', e⟩ : ∃ a b l', FreeGroup.invRev (p :: p' :: rest) = a :: b :: l' := by
      rcases h : FreeGroup.invRev (p :: p' :: rest) with _ | ⟨a, _ | ⟨b, l'⟩⟩
      · rw [h] at hlen; simp at hlen
      · rw [h] at hlen; simp at hlen
      · exact ⟨a, b, l', rfl⟩
    rw [e]
    rfl

lemma isFactor_invRev {u : Word S.Gen} (h : IsFactor S u) : IsFactor S (FreeGroup.invRev u) := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl (by rw [FreeGroup.invRev_length, h])
  · exact Or.inr ⟨by rw [countP_invRev]; exact h1, by rw [countP_invRev]; exact h2,
      by rw [countP_invRev]; exact h3⟩

lemma flatten_reverse_map_invRev (l : List (Word S.Gen)) :
    (l.reverse.map FreeGroup.invRev).flatten = FreeGroup.invRev l.flatten := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.reverse_cons, List.map_append, List.flatten_append, ih, List.flatten_cons,
      FreeGroup.invRev_append]
    simp

lemma IsDecomp.invRev {w : Word S.Gen} {l : List (Word S.Gen)} (h : IsDecomp S w l) :
    IsDecomp S (FreeGroup.invRev w) (l.reverse.map FreeGroup.invRev) := by
  refine ⟨by rw [flatten_reverse_map_invRev, h.1], ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact isFactor_invRev (h.2 u (List.mem_reverse.mp hu))

lemma decompLen_reverse_map_invRev (δ : ℝ) (l : List (Word S.Gen)) :
    decompLen S δ (l.reverse.map FreeGroup.invRev) = decompLen S δ l := by
  simp only [decompLen, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  exact List.map_congr_left fun u _ => factorLen_invRev δ u

lemma mlen_invRev_le (δ : ℝ) (w : Word S.Gen) : mlen S δ (FreeGroup.invRev w) ≤ mlen S δ w := by
  obtain ⟨l, hl, he⟩ := exists_isDecomp_mlen δ w
  rw [← he, ← decompLen_reverse_map_invRev]
  exact mlen_le_decompLen δ hl.invRev

/-- The length of the inverse of a word is the length of the word. -/
@[simp] theorem mlen_invRev (δ : ℝ) (w : Word S.Gen) : mlen S δ (FreeGroup.invRev w) = mlen S δ w :=
  le_antisymm (mlen_invRev_le δ w) (by
    simpa [FreeGroup.invRev_invRev] using mlen_invRev_le δ (FreeGroup.invRev w))

/-! ### Paths in diagrams -/

section Paths

variable {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w)

/-- The length of a path in a diagram (W25 §8.1): the length of its label. The path is given by the
list of its darts. -/
def pathLen (δ : ℝ) (s : List D.Dart) : ℝ := mlen S δ (s.map D.label)

lemma tCount_map_label (s : List D.Dart) :
    tCount S (s.map D.label) = s.countP fun x => isT S (D.label x).1 := by
  rw [tCount, List.countP_map]
  rfl

lemma aCount_map_label (s : List D.Dart) :
    aCount S (s.map D.label) = s.countP fun x => isTape S (D.label x).1 := by
  rw [aCount, List.countP_map]
  rfl

/-- **W25 Lemma 8.1 (a)** for paths: a path with `c` θ-edges and `d` a-edges has length at least
`max(c, c + (d - c)δ)`, for every `δ ≥ 0`. -/
theorem max_le_pathLen {δ : ℝ} (hδ : 0 ≤ δ) (s : List D.Dart) :
    max ((s.countP fun x => isT S (D.label x).1 : ℕ) : ℝ)
        ((s.countP fun x => isT S (D.label x).1 : ℕ) +
          (((s.countP fun x => isTape S (D.label x).1 : ℕ) : ℝ) -
            (s.countP fun x => isT S (D.label x).1 : ℕ)) * δ) ≤
      pathLen D δ s := by
  rw [← tCount_map_label, ← aCount_map_label]
  exact max_le_mlen hδ _

/-- **W25 Lemma 8.1 (c)** for paths, upper bound: `|s₁ s₂| ≤ |s₁| + |s₂|`. -/
theorem pathLen_append_le (δ : ℝ) (s₁ s₂ : List D.Dart) :
    pathLen D δ (s₁ ++ s₂) ≤ pathLen D δ s₁ + pathLen D δ s₂ := by
  simp only [pathLen, List.map_append]
  exact mlen_append_le δ _ _

/-- **W25 Lemma 8.1 (c)** for paths, lower bound: `|s₁| + |s₂| - δ ≤ |s₁ s₂|`, for `δ ≥ 0`. -/
theorem pathLen_add_pathLen_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (s₁ s₂ : List D.Dart) :
    pathLen D δ s₁ + pathLen D δ s₂ - δ ≤ pathLen D δ (s₁ ++ s₂) := by
  simp only [pathLen, List.map_append]
  exact mlen_add_mlen_sub_le hδ _ _

end Paths

end SDiagram

end

end BurnsideDehn
