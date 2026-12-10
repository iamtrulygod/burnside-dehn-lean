/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import OAI.Geometry.HyperbolicGroups.WordDisk

/-!
# Group presentations and products of conjugates of relators

A presentation `⟨X | R⟩` whose relator set `R` is an arbitrary (possibly infinite) set of
cyclically reduced words, the group it presents, and the algebraic description of area from
Wagner, arXiv:2010.05381, §1: a word `W` with `W = 1` in `G` is equal in the free group `F(X)` to
a product `∏ᵢ fᵢ Rᵢ^{εᵢ} fᵢ⁻¹` of conjugates of relators and their inverses.

Words are lists of letters `(x, b) : X × Bool`, where `(x, true)` stands for `x` and `(x, false)`
for `x⁻¹`, as for Mathlib's `FreeGroup` and openai/math's `Word`.

## Main definitions

* `BurnsideDehn.Presentation`: a presentation `⟨X | R⟩` with cyclically reduced relators.
* `BurnsideDehn.Presentation.IsNull`: a word represents `1` in the presented group.
* `BurnsideDehn.Presentation.IsConjProduct`: an element of `F(X)` is a product of `k` conjugates
  of relators or their inverses.
* `BurnsideDehn.Presentation.algArea`: the least such `k` for a word (W20 §1, `Area_P(W)`).

## Main results

* `BurnsideDehn.Presentation.IsConjProduct.of_homotopy`: an area-counted word homotopy of
  openai/math (`WordDisk.Homotopy`) of cost `n` from `u` to `v` writes `u v⁻¹` as a product of
  exactly `n` conjugates.
* `BurnsideDehn.Presentation.isNull_iff_exists_isConjProduct`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures (Word Homotopy Move)

universe u
variable {X : Type u}

/-- The word `r^ε`: `r` itself if `inv = false`, its formal inverse `r⁻¹` if `inv = true`. -/
def signedWord (r : Word X) (inv : Bool) : Word X := if inv then FreeGroup.invRev r else r

@[simp] lemma signedWord_false (r : Word X) : signedWord r false = r := rfl

@[simp] lemma signedWord_true (r : Word X) : signedWord r true = FreeGroup.invRev r := rfl

lemma mk_signedWord_not (r : Word X) (b : Bool) :
    FreeGroup.mk (signedWord r (!b)) = (FreeGroup.mk (signedWord r b))⁻¹ := by
  cases b <;> simp [signedWord]

lemma invRev_signedWord (r : Word X) (b : Bool) :
    FreeGroup.invRev (signedWord r b) = signedWord r (!b) := by
  cases b <;> simp [signedWord]

/-- A group presentation `⟨X | R⟩` (W20 §1 and §2.1): an alphabet `X` and a set `R` of
cyclically reduced words over `X`, the relators. The set `R` may be infinite. -/
structure Presentation (X : Type u) where
  /-- The set `R` of defining relators. -/
  rels : Set (Word X)
  /-- Every relator is cyclically reduced. -/
  cyclicallyReduced : ∀ r ∈ rels, FreeGroup.IsCyclicallyReduced r

namespace Presentation
variable (P : Presentation X)

/-- The group `G = ⟨X | R⟩` given by the presentation (W20 §1). -/
abbrev Group : Type u := PresentedGroup (FreeGroup.mk '' P.rels)

/-- The word `w` represents the identity of the presented group: `w = 1` in `G` (W20 §1). -/
def IsNull (w : Word X) : Prop :=
  PresentedGroup.mk (FreeGroup.mk '' P.rels) (FreeGroup.mk w) = 1

/-- A finite presentation: both `X` and `R` are finite (W20 §1). -/
def IsFinite : Prop := Finite X ∧ P.rels.Finite

/-- The conjugate `f R^ε f⁻¹` described by a triple `(f, R, ε)` (a factor of the products in
W20 §1), with `ε = -1` encoded as `true`. -/
def conjFactor (t : FreeGroup X × Word X × Bool) : FreeGroup X :=
  t.1 * FreeGroup.mk (signedWord t.2.1 t.2.2) * t.1⁻¹

/-- The element `g ∈ F(X)` is a product of `k` conjugates of relators or their inverses:
`g = ∏_{i=1}^{k} fᵢ Rᵢ^{εᵢ} fᵢ⁻¹` in `F(X)` with `fᵢ ∈ F(X)`, `Rᵢ ∈ R` and `εᵢ = ±1` (W20 §1).
The list holds the triples `(fᵢ, Rᵢ, εᵢ)` in order. -/
def IsConjProduct (g : FreeGroup X) (k : ℕ) : Prop :=
  ∃ l : List (FreeGroup X × Word X × Bool), l.length = k ∧ (∀ t ∈ l, t.2.1 ∈ P.rels) ∧
    g = (l.map conjFactor).prod

/-- The area `Area_P(W)` of a word (W20 §1): the least `k` such that `W` is equal in `F(X)` to a
product of `k` conjugates of relators or their inverses. It is `0` by convention when `W` is not
equal to `1` in `G`; `Presentation.isNull_iff_exists_isConjProduct` characterises when the
minimum exists. -/
noncomputable def algArea (w : Word X) : ℕ := sInf {k | P.IsConjProduct (FreeGroup.mk w) k}

variable {P}

lemma isConjProduct_zero_iff {g : FreeGroup X} : P.IsConjProduct g 0 ↔ g = 1 := by
  constructor
  · rintro ⟨l, hl, -, rfl⟩
    rw [List.length_eq_zero_iff.mp hl]
    rfl
  · rintro rfl
    exact ⟨[], rfl, by simp, rfl⟩

lemma isConjProduct_one : P.IsConjProduct 1 0 := isConjProduct_zero_iff.mpr rfl

lemma isConjProduct_single {r : Word X} (hr : r ∈ P.rels) (f : FreeGroup X) (b : Bool) :
    P.IsConjProduct (f * FreeGroup.mk (signedWord r b) * f⁻¹) 1 :=
  ⟨[(f, r, b)], rfl, by simpa using hr, by simp [conjFactor]⟩

namespace IsConjProduct
variable {g h : FreeGroup X} {m n : ℕ}

lemma mul (hg : P.IsConjProduct g m) (hh : P.IsConjProduct h n) :
    P.IsConjProduct (g * h) (m + n) := by
  obtain ⟨l, hl, hm, rfl⟩ := hg
  obtain ⟨l', hl', hm', rfl⟩ := hh
  refine ⟨l ++ l', by simp [hl, hl'], ?_, by simp⟩
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hm t ht
  · exact hm' t ht

lemma conjFactor_inv (t : FreeGroup X × Word X × Bool) :
    (conjFactor t)⁻¹ = conjFactor (t.1, t.2.1, !t.2.2) := by
  simp only [conjFactor, mk_signedWord_not]
  group

lemma inv (hg : P.IsConjProduct g n) : P.IsConjProduct g⁻¹ n := by
  obtain ⟨l, hl, hm, rfl⟩ := hg
  refine ⟨(l.map fun t => (t.1, t.2.1, !t.2.2)).reverse, by simp [hl], ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact hm s hs
  · rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun t _ => conjFactor_inv t

lemma of_eq {g' : FreeGroup X} (hg : P.IsConjProduct g n) (he : g = g') :
    P.IsConjProduct g' n := he ▸ hg

/-- An area-counted word homotopy (openai/math's `WordDisk.Homotopy`, each relator move of cost
one) from `u` to `v` of cost `n` writes `u v⁻¹` as a product of exactly `n` conjugates of relators
or their inverses. -/
theorem of_homotopy {u v : Word X} (h : Homotopy P.rels u v n) :
    P.IsConjProduct (FreeGroup.mk u * (FreeGroup.mk v)⁻¹) n := by
  induction h with
  | refl w => exact isConjProduct_zero_iff.mpr (mul_inv_cancel _)
  | move h =>
    cases h with
    | free h =>
      refine isConjProduct_zero_iff.mpr ?_
      rw [show FreeGroup.mk _ = FreeGroup.mk _ from Quot.sound h, mul_inv_cancel]
    | face l r w hw =>
      refine (isConjProduct_single hw (FreeGroup.mk l) false).of_eq ?_
      simp only [signedWord_false, ← FreeGroup.mul_mk]
      group
    | reverseFace l r w hw =>
      refine (isConjProduct_single hw (FreeGroup.mk l) true).of_eq ?_
      simp only [signedWord_true, ← FreeGroup.mul_mk]
      group
  | symm _ ih =>
    refine ih.inv.of_eq ?_
    group
  | trans _ _ ih ih' =>
    refine (ih.mul ih').of_eq ?_
    group

end IsConjProduct

lemma conjFactor_mem_ker {t : FreeGroup X × Word X × Bool} (ht : t.2.1 ∈ P.rels) :
    PresentedGroup.mk (FreeGroup.mk '' P.rels) (conjFactor t) = 1 := by
  have hr : PresentedGroup.mk (FreeGroup.mk '' P.rels) (FreeGroup.mk t.2.1) = 1 :=
    PresentedGroup.one_of_mem ⟨t.2.1, ht, rfl⟩
  rcases t with ⟨f, r, b⟩
  cases b
  · simp [conjFactor, hr]
  · simp only [conjFactor, signedWord_true, ← FreeGroup.inv_mk, map_mul, map_inv, hr, inv_one,
      mul_one, mul_inv_cancel]

/-- Van Kampen's lemma, algebraic half (W20 §1): `w = 1` in `G` if and only if `w` is equal in
`F(X)` to a finite product of conjugates of relators or their inverses. -/
theorem isNull_iff_exists_isConjProduct {w : Word X} :
    P.IsNull w ↔ ∃ k, P.IsConjProduct (FreeGroup.mk w) k := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := OAI.HyperbolicObstruction.WordPictures.existence w h
    exact ⟨n, (IsConjProduct.of_homotopy hn).of_eq (by simp [← FreeGroup.one_eq_mk])⟩
  · rintro ⟨k, l, -, hm, he⟩
    unfold IsNull
    rw [he, map_list_prod, List.map_map]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact conjFactor_mem_ker (hm t ht)

end Presentation

end BurnsideDehn
