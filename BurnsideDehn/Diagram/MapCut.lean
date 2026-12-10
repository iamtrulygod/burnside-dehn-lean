/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import OAI.Geometry.HyperbolicGroups.PictureSum
import OAI.Geometry.HyperbolicGroups.PolygonSphereFurther
import OAI.Geometry.HyperbolicGroups.FaceSplit
import OAI.Geometry.HyperbolicGroups.PictureMirror
import OAI.Geometry.HyperbolicGroups.PictureMapFurther
import BurnsideDehn.Diagram.Dipole

/-!
# Cutting a combinatorial map along a simple closed path

A combinatorial Jordan curve theorem for openai/math's oriented side-pairings (`PictureMap`),
derived from the Euler bound `PictureMap.euler_le`.

Darts of a `PictureMap` are oriented sides; a dart `x` starts at the vertex (cycle of
`vertex = face * edge`) containing `x` and ends at the vertex containing `edge x`. A closed path is
a cyclic sequence of darts `g 0, …, g (k-1)` with `edge (g i)` and `g (i+1)` at the same vertex; it
is simple if its `k` start vertices are distinct and it does not run back along an edge it has
just used.

Cutting along such a path doubles its edges and its vertices and adds two new `k`-gonal faces,
one on each side. We realise the cut by adjoining a sphere made of two `k`-gons
(`PolygonSphere.pairing`) and re-pairing the sides of the path with the sides of the sphere. The
vertex permutation of the result is computed exactly (each vertex of the path splits into two,
each vertex of the sphere is absorbed), so the Euler characteristic goes up by `2`. Since Euler's
bound `χ ≤ 2·#components` holds for every finite side-pairing, the cut has at least one more
component; a direct argument shows it has at most one more. Hence the cut is again of genus zero
and the two new faces lie in different components: the path separates.

## Main definitions

* `BurnsideDehn.MapCut.SimpleClosedPath`: a simple closed path in a `PictureMap`.
* `BurnsideDehn.MapCut.cut`: the map cut open along a simple closed path. The new face
  `(true, ·)` lies on the side of the darts `edge (g i)`, the new face `(false, ·)` on the side of
  the darts `g i`.

## Main results

* `BurnsideDehn.MapCut.cut_euler`: cutting raises the Euler characteristic by `2`.
* `BurnsideDehn.MapCut.cut_genusZero`: the cut of a genus-zero map has genus zero.
* `BurnsideDehn.MapCut.cut_not_components`: the two new faces lie in different components
  (Jordan curve theorem).
* `BurnsideDehn.MapCut.cut_components_card`: exactly one component is added.
* `BurnsideDehn.MapCut.cut_components_of_components`: every dart of the component of the path
  lies on one of the two sides.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

noncomputable section

section PermLemmas
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- After joining the cycles of `a` and `b` by `p * swap a b`, every point of the old cycle of `a`
still reaches `a`. -/
lemma sameCycle_mul_swap_of_reach {p : Perm α} {a b u : α} (hab : ¬ p.SameCycle a b)
    (hu : p.SameCycle u a) : (p * swap a b).SameCycle u a := by
  classical
  have hex : ∃ n : ℕ, (p ^ n) u = a := hu.exists_nat_pow_eq
  have hmin : ∀ m < Nat.find hex, (p ^ m) u ≠ a := fun m hm => Nat.find_min hex hm
  have key : ∀ m ≤ Nat.find hex, ((p * swap a b) ^ m) u = (p ^ m) u := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h1 : (p ^ m) u ≠ a := hmin m (by omega)
      have h2 : (p ^ m) u ≠ b := by
        intro h
        apply hab
        have hb : p.SameCycle u b := ⟨m, by rw [zpow_natCast, h]⟩
        exact hu.symm.trans hb
      rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2,
        pow_succ', Perm.mul_apply]
  exact ⟨Nat.find hex, by rw [zpow_natCast, key _ le_rfl, Nat.find_spec hex]⟩

/-- Joining two cycles by a transposition: any point of the first and any point of the second
lie in one cycle afterwards. -/
lemma sameCycle_mul_swap_of_not {p : Perm α} {a b u v : α} (hab : ¬ p.SameCycle a b)
    (hu : p.SameCycle u a) (hv : p.SameCycle v b) : (p * swap a b).SameCycle u v := by
  have h1 := sameCycle_mul_swap_of_reach hab hu
  have h2 : (p * swap a b).SameCycle v b := by
    rw [swap_comm]
    exact sameCycle_mul_swap_of_reach (fun h => hab h.symm) hv
  have h3 : (p * swap a b).SameCycle a b := sameCycle_after_swap_right p hab
  exact h1.trans (h3.trans h2.symm)

/-- The entries of a list of pairs. -/
def pairEntries (l : List (α × α)) : List α := l.flatMap fun p => [p.1, p.2]

lemma mem_pairEntries {l : List (α × α)} {x : α} :
    x ∈ pairEntries l ↔ ∃ p ∈ l, x = p.1 ∨ x = p.2 := by
  simp only [pairEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

lemma pairEntries_cons (p : α × α) (l : List (α × α)) :
    pairEntries (p :: l) = p.1 :: p.2 :: pairEntries l := rfl

lemma swaps_cons (p : α × α) (l : List (α × α)) : swaps (p :: l) = swap p.1 p.2 * swaps l := by
  simp [swaps]

lemma swaps_append (l l' : List (α × α)) : swaps (l ++ l') = swaps l * swaps l' := by
  simp [swaps, List.prod_append]

/-- A product of transpositions fixes every point that none of them moves. -/
lemma swaps_apply_of_not_mem {l : List (α × α)} {x : α} (hx : x ∉ pairEntries l) :
    swaps l x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [pairEntries_cons] at hx
    simp only [List.mem_cons, not_or] at hx
    rw [swaps_cons, Perm.mul_apply, ih hx.2.2, swap_apply_of_ne_of_ne hx.1 hx.2.1]

/-- A product of disjoint transpositions exchanges the two points of each pair. -/
lemma swaps_apply_pair {l : List (α × α)} (hl : (pairEntries l).Nodup) {p : α × α} (hp : p ∈ l) :
    swaps l p.1 = p.2 ∧ swaps l p.2 = p.1 := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons r l ih =>
    rw [pairEntries_cons] at hl
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    obtain ⟨⟨hr12, hr1⟩, hr2, hl⟩ := hl
    rw [swaps_cons, Perm.mul_apply, Perm.mul_apply]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [swaps_apply_of_not_mem hr1, swaps_apply_of_not_mem hr2, swap_apply_left,
        swap_apply_right]
      exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih hl hp
      have hm1 : p.1 ∈ pairEntries l := mem_pairEntries.mpr ⟨p, hp, Or.inl rfl⟩
      have hm2 : p.2 ∈ pairEntries l := mem_pairEntries.mpr ⟨p, hp, Or.inr rfl⟩
      rw [h1, h2]
      exact ⟨swap_apply_of_ne_of_ne (fun h => hr1 (h ▸ hm2)) (fun h => hr2 (h ▸ hm2)),
        swap_apply_of_ne_of_ne (fun h => hr1 (h ▸ hm1)) (fun h => hr2 (h ▸ hm1))⟩

end PermLemmas

section QuotientLemmas
variable {α β : Type*}

/-- A coarser equivalence relation has at most as many classes. -/
lemma card_quotient_le_of_le [Finite α] {r r' : Setoid α} (h : r ≤ r') :
    Nat.card (Quotient r') ≤ Nat.card (Quotient r) :=
  Nat.card_le_card_of_surjective (Quotient.map id fun _ _ hxy => h hxy)
    (fun q => Quotient.inductionOn q fun x => ⟨Quotient.mk r x, rfl⟩)

/-- Pulling an equivalence relation back along a map meeting every class does not change the
number of classes. -/
lemma card_quotient_comap_of_forall {f : α → β} {s : Setoid β} (hf : ∀ y, ∃ x, s (f x) y) :
    Nat.card (Quotient (s.comap f)) = Nat.card (Quotient s) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.map f fun _ _ h => h) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        intro h
        have h' : Quotient.mk s (f a) = Quotient.mk s (f b) := h
        have h'' : s (f a) (f b) := Quotient.exact h'
        exact Quotient.sound (show (s.comap f) a b from h'')
  · intro q
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨x, hx⟩ := hf y
      exact ⟨Quotient.mk _ x, Quotient.sound hx⟩

end QuotientLemmas

section SumLemmas
variable {α β : Type*}

lemma sumCongr_zpow_inl (f : Perm α) (h : Perm β) (n : ℤ) (x : α) :
    ((Equiv.sumCongr f h) ^ n) (Sum.inl x) = Sum.inl ((f ^ n) x) :=
  (semiconj_perm_zpow (j := Sum.inl) (t := Equiv.sumCongr f h) (fun _ => rfl) n x).symm

lemma sumCongr_zpow_inr (f : Perm α) (h : Perm β) (n : ℤ) (x : β) :
    ((Equiv.sumCongr f h) ^ n) (Sum.inr x) = Sum.inr ((h ^ n) x) :=
  (semiconj_perm_zpow (j := Sum.inr) (t := Equiv.sumCongr f h) (fun _ => rfl) n x).symm

lemma sameCycle_sumCongr_inl {f : Perm α} {h : Perm β} {x : α} {z : α ⊕ β} :
    Perm.SameCycle (Equiv.sumCongr f h) (Sum.inl x) z ↔ ∃ y, z = Sum.inl y ∧ f.SameCycle x y := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(f ^ n) x, sumCongr_zpow_inl f h n x, ⟨n, rfl⟩⟩
  · rintro ⟨y, rfl, n, rfl⟩
    exact ⟨n, sumCongr_zpow_inl f h n x⟩

lemma sameCycle_sumCongr_inr {f : Perm α} {h : Perm β} {x : β} {z : α ⊕ β} :
    Perm.SameCycle (Equiv.sumCongr f h) (Sum.inr x) z ↔ ∃ y, z = Sum.inr y ∧ h.SameCycle x y := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(h ^ n) x, sumCongr_zpow_inr f h n x, ⟨n, rfl⟩⟩
  · rintro ⟨y, rfl, n, rfl⟩
    exact ⟨n, sumCongr_zpow_inr f h n x⟩

end SumLemmas

namespace MapCut

section Path
variable {D : Type*} [DecidableEq D] [Fintype D] (M : PictureMap D)

/-- A simple closed path `g 0, g 1, …, g (k-1)` of darts in a combinatorial map: `k ≥ 1`; the end
of `g i` (the vertex of `edge (g i)`) is the start of `g (i+1)` (indices mod `k`); the start
vertices are pairwise distinct; and no dart of the path is the reverse of a dart of the path. -/
structure SimpleClosedPath (k : ℕ) (g : Fin k → D) : Prop where
  pos : 0 < k
  step : ∀ i, M.vertex.SameCycle (M.edge (g i)) (g (finRotate k i))
  simple : ∀ i j, M.vertex.SameCycle (g i) (g j) → i = j
  edge_ne : ∀ i j, M.edge (g i) ≠ g j

variable {M} {k : ℕ} {g : Fin k → D} (hγ : SimpleClosedPath M k g)
include hγ

lemma SimpleClosedPath.injective : Function.Injective g :=
  fun i j h => hγ.simple i j (h ▸ SameCycle.refl _ _)

lemma SimpleClosedPath.edge_sameCycle_iff (i j : Fin k) :
    M.vertex.SameCycle (M.edge (g i)) (g j) ↔ j = finRotate k i := by
  constructor
  · intro h
    exact hγ.simple _ _ (h.symm.trans (hγ.step i))
  · rintro rfl
    exact hγ.step i

lemma SimpleClosedPath.edge_edge_sameCycle_iff (i j : Fin k) :
    M.vertex.SameCycle (M.edge (g i)) (M.edge (g j)) ↔ i = j := by
  constructor
  · intro h
    have h1 := hγ.simple _ _ (((hγ.step i).symm.trans h).trans (hγ.step j))
    exact (finRotate k).injective h1
  · rintro rfl
    exact SameCycle.refl _ _

end Path

section Cut
variable {D : Type*} [DecidableEq D] [Fintype D] (M : PictureMap D) {k : ℕ} (g : Fin k → D)

/-- The two pairs of transpositions at the `i`-th vertex of the path: the outgoing dart `g i` is
exchanged with the dart `(true, i)` of the sphere, the incoming dart `edge (g (i-1))` with the dart
`(false, i-1)`. -/
def pairsAt (i : Fin k) : List ((D ⊕ Bool × Fin k) × (D ⊕ Bool × Fin k)) :=
  [(Sum.inl (g i), Sum.inr (true, i)),
    (Sum.inl (M.edge (g ((finRotate k).symm i))), Sum.inr (false, (finRotate k).symm i))]

/-- The transpositions at the vertices listed in `L`. -/
def pairs (L : List (Fin k)) : List ((D ⊕ Bool × Fin k) × (D ⊕ Bool × Fin k)) :=
  L.flatMap (pairsAt M g)

lemma pairs_append (L L' : List (Fin k)) : pairs M g (L ++ L') = pairs M g L ++ pairs M g L' := by
  simp [pairs, List.flatMap_append]

lemma mem_pairEntries_pairs {L : List (Fin k)} {x : D ⊕ Bool × Fin k} :
    x ∈ pairEntries (pairs M g L) ↔ ∃ i ∈ L, x = Sum.inl (g i) ∨ x = Sum.inr (true, i) ∨
      x = Sum.inl (M.edge (g ((finRotate k).symm i))) ∨
      x = Sum.inr (false, (finRotate k).symm i) := by
  simp only [mem_pairEntries, pairs, List.mem_flatMap, pairsAt, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl | rfl⟩, h⟩
    · exact ⟨i, hi, by tauto⟩
    · exact ⟨i, hi, by tauto⟩
  · rintro ⟨i, hi, h | h | h | h⟩
    · exact ⟨_, ⟨i, hi, Or.inl rfl⟩, Or.inl h⟩
    · exact ⟨_, ⟨i, hi, Or.inl rfl⟩, Or.inr h⟩
    · exact ⟨_, ⟨i, hi, Or.inr rfl⟩, Or.inl h⟩
    · exact ⟨_, ⟨i, hi, Or.inr rfl⟩, Or.inr h⟩

variable {M g}

lemma nodup_pairEntries_pairs (hγ : SimpleClosedPath M k g) :
    ∀ L : List (Fin k), L.Nodup → (pairEntries (pairs M g L)).Nodup
  | [] => fun _ => List.nodup_nil
  | i :: L => by
    intro hL
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    have ih := nodup_pairEntries_pairs hγ L hL
    have he : pairEntries (pairs M g (i :: L)) = Sum.inl (g i) :: Sum.inr (true, i) ::
        Sum.inl (M.edge (g ((finRotate k).symm i))) :: Sum.inr (false, (finRotate k).symm i) ::
          pairEntries (pairs M g L) := rfl
    rw [he]
    have hne : ∀ j ∈ L, j ≠ i := fun j hj h => hi (h ▸ hj)
    have hbool : ∀ (x y : Fin k), (Sum.inr (true, x) : D ⊕ Bool × Fin k) ≠ Sum.inr (false, y) :=
      fun x y h => Bool.noConfusion (congrArg Prod.fst (Sum.inr.inj h))
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, ih⟩⟩⟩⟩
    · intro h
      simp only [List.mem_cons, mem_pairEntries_pairs] at h
      rcases h with h | h | h | ⟨j, hj, h | h | h | h⟩
      · exact Sum.inl_ne_inr h
      · exact hγ.edge_ne _ _ (Sum.inl.inj h).symm
      · exact Sum.inl_ne_inr h
      · exact hne j hj (hγ.injective (Sum.inl.inj h)).symm
      · exact Sum.inl_ne_inr h
      · exact hγ.edge_ne _ _ (Sum.inl.inj h).symm
      · exact Sum.inl_ne_inr h
    · intro h
      simp only [List.mem_cons, mem_pairEntries_pairs] at h
      rcases h with h | h | ⟨j, hj, h | h | h | h⟩
      · exact Sum.inr_ne_inl h
      · exact hbool _ _ h
      · exact Sum.inr_ne_inl h
      · exact hne j hj (congrArg Prod.snd (Sum.inr.inj h)).symm
      · exact Sum.inr_ne_inl h
      · exact hbool _ _ h
    · intro h
      simp only [List.mem_cons, mem_pairEntries_pairs] at h
      rcases h with h | ⟨j, hj, h | h | h | h⟩
      · exact Sum.inl_ne_inr h
      · exact hγ.edge_ne _ _ (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
      · exact hne j hj ((finRotate k).symm.injective
          (hγ.injective (M.edge.injective (Sum.inl.inj h)))).symm
      · exact Sum.inl_ne_inr h
    · intro h
      simp only [mem_pairEntries_pairs] at h
      rcases h with ⟨j, hj, h | h | h | h⟩
      · exact Sum.inr_ne_inl h
      · exact hbool _ _ h.symm
      · exact Sum.inr_ne_inl h
      · exact hne j hj ((finRotate k).symm.injective (congrArg Prod.snd (Sum.inr.inj h))).symm

variable (M g)

/-- The product of all the transpositions of the cut. -/
def perm : Perm (D ⊕ Bool × Fin k) := swaps (pairs M g (List.finRange k))

variable {M g}

lemma perm_inl_g (hγ : SimpleClosedPath M k g) (i : Fin k) :
    perm M g (Sum.inl (g i)) = Sum.inr (true, i) :=
  (swaps_apply_pair (nodup_pairEntries_pairs hγ _ (List.nodup_finRange k))
    (p := (Sum.inl (g i), Sum.inr (true, i)))
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [pairsAt]⟩)).1

lemma perm_inr_true (hγ : SimpleClosedPath M k g) (i : Fin k) :
    perm M g (Sum.inr (true, i)) = Sum.inl (g i) :=
  (swaps_apply_pair (nodup_pairEntries_pairs hγ _ (List.nodup_finRange k))
    (p := (Sum.inl (g i), Sum.inr (true, i)))
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [pairsAt]⟩)).2

lemma mem_pairs_edge (j : Fin k) :
    (Sum.inl (M.edge (g j)), Sum.inr (false, j)) ∈ pairs M g (List.finRange k) := by
  refine List.mem_flatMap.mpr ⟨finRotate k j, List.mem_finRange _, ?_⟩
  have h : (finRotate k).symm (finRotate k j) = j := Equiv.symm_apply_apply _ _
  unfold pairsAt
  rw [h]
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

lemma perm_inl_edge (hγ : SimpleClosedPath M k g) (j : Fin k) :
    perm M g (Sum.inl (M.edge (g j))) = Sum.inr (false, j) :=
  (swaps_apply_pair (nodup_pairEntries_pairs hγ _ (List.nodup_finRange k)) (mem_pairs_edge j)).1

lemma perm_inr_false (hγ : SimpleClosedPath M k g) (j : Fin k) :
    perm M g (Sum.inr (false, j)) = Sum.inl (M.edge (g j)) :=
  (swaps_apply_pair (nodup_pairEntries_pairs hγ _ (List.nodup_finRange k)) (mem_pairs_edge j)).2

lemma perm_inl_other {y : D} (hg : ∀ i, g i ≠ y) (he : ∀ i, M.edge (g i) ≠ y) :
    perm M g (Sum.inl y) = Sum.inl y := by
  apply swaps_apply_of_not_mem
  rw [mem_pairEntries_pairs]
  rintro ⟨i, -, h | h | h | h⟩
  · exact hg i (Sum.inl.inj h).symm
  · exact Sum.inl_ne_inr h
  · exact he _ (Sum.inl.inj h).symm
  · exact Sum.inl_ne_inr h

variable (M g)

/-- The side-pairing of the cut: the old pairing on `D`, the sphere's pairing on `Bool × Fin k`,
followed by the transpositions of the cut. -/
def cutEdge : Perm (D ⊕ Bool × Fin k) :=
  Equiv.sumCongr M.edge PolygonSphere.flip * perm M g

variable {M g}

lemma cutEdge_inl_g (hγ : SimpleClosedPath M k g) (i : Fin k) :
    cutEdge M g (Sum.inl (g i)) = Sum.inr (false, i) := by
  simp only [cutEdge, Perm.mul_apply, perm_inl_g hγ]
  rfl

lemma cutEdge_inr_false (hγ : SimpleClosedPath M k g) (i : Fin k) :
    cutEdge M g (Sum.inr (false, i)) = Sum.inl (g i) := by
  simp only [cutEdge, Perm.mul_apply, perm_inr_false hγ, Equiv.sumCongr_apply, Sum.map_inl,
    M.edge_edge]

lemma cutEdge_inl_edge (hγ : SimpleClosedPath M k g) (i : Fin k) :
    cutEdge M g (Sum.inl (M.edge (g i))) = Sum.inr (true, i) := by
  simp only [cutEdge, Perm.mul_apply, perm_inl_edge hγ]
  rfl

lemma cutEdge_inr_true (hγ : SimpleClosedPath M k g) (i : Fin k) :
    cutEdge M g (Sum.inr (true, i)) = Sum.inl (M.edge (g i)) := by
  simp only [cutEdge, Perm.mul_apply, perm_inr_true hγ, Equiv.sumCongr_apply, Sum.map_inl]

lemma cutEdge_inl_other {y : D} (hg : ∀ i, g i ≠ y) (he : ∀ i, M.edge (g i) ≠ y) :
    cutEdge M g (Sum.inl y) = Sum.inl (M.edge y) := by
  simp only [cutEdge, Perm.mul_apply, perm_inl_other hg he, Equiv.sumCongr_apply, Sum.map_inl]

/-- Case analysis on a dart of `D` relative to the path. -/
lemma dart_cases (y : D) :
    (∃ i, g i = y) ∨ (∃ i, M.edge (g i) = y) ∨ ((∀ i, g i ≠ y) ∧ ∀ i, M.edge (g i) ≠ y) := by
  by_cases h1 : ∃ i, g i = y
  · exact Or.inl h1
  · by_cases h2 : ∃ i, M.edge (g i) = y
    · exact Or.inr (Or.inl h2)
    · push Not at h1 h2
      exact Or.inr (Or.inr ⟨h1, h2⟩)

lemma cutEdge_cutEdge (hγ : SimpleClosedPath M k g) (x : D ⊕ Bool × Fin k) :
    cutEdge M g (cutEdge M g x) = x := by
  rcases x with y | ⟨b, i⟩
  · rcases dart_cases (M := M) (g := g) y with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hg, he⟩
    · rw [cutEdge_inl_g hγ, cutEdge_inr_false hγ]
    · rw [cutEdge_inl_edge hγ, cutEdge_inr_true hγ]
    · rw [cutEdge_inl_other hg he, cutEdge_inl_other, M.edge_edge]
      · intro i h
        exact he i (by rw [h, M.edge_edge])
      · intro i h
        exact hg i (M.edge.injective h)
  · cases b
    · rw [cutEdge_inr_false hγ, cutEdge_inl_g hγ]
    · rw [cutEdge_inr_true hγ, cutEdge_inl_edge hγ]

lemma cutEdge_ne (hγ : SimpleClosedPath M k g) (x : D ⊕ Bool × Fin k) : cutEdge M g x ≠ x := by
  rcases x with y | ⟨b, i⟩
  · rcases dart_cases (M := M) (g := g) y with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hg, he⟩
    · rw [cutEdge_inl_g hγ]; exact Sum.inr_ne_inl
    · rw [cutEdge_inl_edge hγ]; exact Sum.inr_ne_inl
    · rw [cutEdge_inl_other hg he]
      exact fun h => M.edge_ne y (Sum.inl.inj h)
  · cases b
    · rw [cutEdge_inr_false hγ]; exact Sum.inl_ne_inr
    · rw [cutEdge_inr_true hγ]; exact Sum.inl_ne_inr

/-- The vertex of the sphere at the corner `(true, i)` consists of `(true, i)` and
`(false, i-1)`. -/
lemma sphere_vertex_sameCycle_iff (i : Fin k) (z : Bool × Fin k) :
    (PolygonSphere.pairing (finRotate k)).vertex.SameCycle (true, i) z ↔
      z = (true, i) ∨ z = (false, (finRotate k).symm i) := by
  rw [PolygonSphere.vertex_classes]
  rcases z with ⟨b, j⟩
  cases b
  · simp only [PolygonSphere.vertexIndex, ite_true, Bool.false_eq_true, ite_false,
      Prod.mk.injEq, true_and, false_and, false_or]
    constructor
    · rintro rfl
      exact (Equiv.symm_apply_apply _ _).symm
    · rintro rfl
      exact (Equiv.apply_symm_apply _ _).symm
  · simp only [PolygonSphere.vertexIndex, ite_true, Prod.mk.injEq, true_and, reduceCtorEq,
      false_and, or_false]
    exact eq_comm

/-- The map cut open along the simple closed path `g`: darts `D ⊕ Bool × Fin k`, the faces of the
old map together with two new `k`-gons `(true, ·)` (traversed forwards) and `(false, ·)`
(traversed backwards). The new pairing joins `g i` with `(false, i)` and `edge (g i)` with
`(true, i)`. -/
def cut (hγ : SimpleClosedPath M k g) : PictureMap (D ⊕ Bool × Fin k) where
  face := Equiv.sumCongr M.face (PolygonSphere.turn (finRotate k))
  edge := cutEdge M g
  edge_sq := Equiv.ext (cutEdge_cutEdge hγ)
  edge_ne := cutEdge_ne hγ

variable (hγ : SimpleClosedPath M k g)
include hγ

@[simp] lemma cut_face : (cut hγ).face = Equiv.sumCongr M.face (PolygonSphere.turn (finRotate k)) :=
  rfl

@[simp] lemma cut_edge : (cut hγ).edge = cutEdge M g := rfl

lemma cut_vertex : (cut hγ).vertex =
    Equiv.sumCongr M.vertex (PolygonSphere.pairing (finRotate k)).vertex * perm M g := by
  have h : Equiv.sumCongr M.face (PolygonSphere.turn (finRotate k)) *
      Equiv.sumCongr M.edge PolygonSphere.flip =
      Equiv.sumCongr M.vertex (PolygonSphere.pairing (finRotate k)).vertex := by
    ext x
    cases x <;> rfl
  change Equiv.sumCongr M.face (PolygonSphere.turn (finRotate k)) *
    (Equiv.sumCongr M.edge PolygonSphere.flip * perm M g) = _
  rw [← mul_assoc, h]

/-- The heart of the Euler computation: the transpositions at the vertices of `L` do not change
the number of vertex cycles. At each vertex `i` of the path, the first transposition joins the
old vertex with the sphere's vertex `i`, the second one splits the result again. -/
lemma cycles_mul_swaps_pairs :
    ∀ L : List (Fin k), L.Nodup →
      cycles (Equiv.sumCongr M.vertex (PolygonSphere.pairing (finRotate k)).vertex *
        swaps (pairs M g L)) =
      cycles (Equiv.sumCongr M.vertex (PolygonSphere.pairing (finRotate k)).vertex) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _; simp [pairs, swaps]
  | append_singleton L m ih =>
    intro hL
    have hL' : L.Nodup := (List.nodup_append.mp hL).1
    have hm : m ∉ L := fun h => (List.nodup_append.mp hL).2.2 m h m (List.mem_singleton_self m) rfl
    set σ₀ : Perm (D ⊕ Bool × Fin k) :=
      Equiv.sumCongr M.vertex (PolygonSphere.pairing (finRotate k)).vertex with hσ₀
    set p := σ₀ * swaps (pairs M g L) with hp
    set prev := (finRotate k).symm m with hprev
    -- the transpositions at earlier vertices fix the two cycles met at vertex `m`
    have hfix : ∀ y, (σ₀.SameCycle (Sum.inl (g m)) y ∨ σ₀.SameCycle (Sum.inr (true, m)) y) →
        p y = σ₀ y := by
      intro y hy
      change σ₀ (swaps (pairs M g L) y) = σ₀ y
      congr 1
      apply swaps_apply_of_not_mem
      rw [mem_pairEntries_pairs]
      rintro ⟨i, hi, hyi⟩
      have him : i ≠ m := fun h => hm (h ▸ hi)
      rcases hy with hy | hy
      · obtain ⟨y', rfl, hy'⟩ := sameCycle_sumCongr_inl.mp hy
        rcases hyi with h | h | h | h
        · exact him (hγ.simple _ _ (Sum.inl.inj h ▸ hy')).symm
        · exact Sum.inl_ne_inr h
        · rw [Sum.inl.inj h] at hy'
          have h2 := (hγ.edge_sameCycle_iff _ _).mp hy'.symm
          rw [Equiv.apply_symm_apply] at h2
          exact him h2.symm
        · exact Sum.inl_ne_inr h
      · obtain ⟨z, rfl, hz⟩ := sameCycle_sumCongr_inr.mp hy
        rw [sphere_vertex_sameCycle_iff] at hz
        rcases hyi with h | h | h | h
        · exact Sum.inr_ne_inl h
        · rcases hz with hz | hz
          · rw [hz] at h
            exact him (Prod.mk.inj (Sum.inr.inj h)).2.symm
          · rw [hz] at h
            exact Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).1
        · exact Sum.inr_ne_inl h
        · rcases hz with hz | hz
          · rw [hz] at h
            exact Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).1.symm
          · rw [hz] at h
            exact him ((finRotate k).symm.injective (Prod.mk.inj (Sum.inr.inj h)).2).symm
    have hagree1 : ∀ y, p.SameCycle (Sum.inl (g m)) y ↔ σ₀.SameCycle (Sum.inl (g m)) y :=
      sameCycle_agree σ₀ p _ (fun y hy => hfix y (Or.inl hy))
    have hagree2 : ∀ y, p.SameCycle (Sum.inr (true, m)) y ↔ σ₀.SameCycle (Sum.inr (true, m)) y :=
      sameCycle_agree σ₀ p _ (fun y hy => hfix y (Or.inr hy))
    have hn : ¬ p.SameCycle (Sum.inl (g m)) (Sum.inr (true, m)) := by
      rw [hagree1, sameCycle_sumCongr_inl]
      rintro ⟨y, h, -⟩
      exact Sum.inr_ne_inl h
    have hu : p.SameCycle (Sum.inl (M.edge (g prev))) (Sum.inl (g m)) := by
      refine ((hagree1 _).mpr ?_).symm
      rw [sameCycle_sumCongr_inl]
      refine ⟨_, rfl, ?_⟩
      have h := hγ.step prev
      rw [hprev, Equiv.apply_symm_apply] at h
      exact h.symm
    have hv : p.SameCycle (Sum.inr (false, prev)) (Sum.inr (true, m)) := by
      refine ((hagree2 _).mpr ?_).symm
      rw [sameCycle_sumCongr_inr]
      exact ⟨_, rfl, (sphere_vertex_sameCycle_iff m _).mpr (Or.inr rfl)⟩
    have h1 := cycles_merge_right p hn
    have hsame := sameCycle_mul_swap_of_not hn hu hv
    have h2 := cycles_split_right (p * swap (Sum.inl (g m)) (Sum.inr (true, m)))
      (Sum.inl_ne_inr (a := M.edge (g prev)) (b := (false, prev))) hsame
    have he : σ₀ * swaps (pairs M g (L ++ [m])) =
        p * swap (Sum.inl (g m)) (Sum.inr (true, m)) *
          swap (Sum.inl (M.edge (g prev))) (Sum.inr (false, prev)) := by
      rw [pairs_append, swaps_append, hp]
      simp [pairs, pairsAt, swaps, mul_assoc, hprev]
    rw [he, h2, ← ih hL']
    omega

lemma cycles_cut_vertex :
    cycles (cut hγ).vertex = cycles M.vertex + k := by
  rw [cut_vertex, perm, cycles_mul_swaps_pairs hγ _ (List.nodup_finRange k), cycles_sum]
  congr 1
  have h := cycles_of_classifier _ (PolygonSphere.vertexIndex (finRotate k))
    (PolygonSphere.vertex_classes (finRotate k)) (fun i => ⟨(true, i), rfl⟩)
  rw [h, Fintype.card_fin]

lemma cycles_turn : cycles (PolygonSphere.turn (finRotate k)) = 2 := by
  have hq : ∀ i j : Fin k, (finRotate k).SameCycle i j := finRotate_sameCycle
  have h := cycles_of_classifier (PolygonSphere.turn (finRotate k)) Prod.fst
    (PolygonSphere.face_classes (finRotate k) hq) (fun b => ⟨(b, ⟨0, hγ.pos⟩), rfl⟩)
  simpa using h

/-- Cutting along a simple closed path raises the Euler characteristic by `2`. -/
theorem cut_euler : (cut hγ).euler = M.euler + 2 := by
  have hv := cycles_cut_vertex hγ
  have hf : cycles (cut hγ).face = cycles M.face + 2 := by
    rw [cut_face, cycles_sum, cycles_turn hγ]
  simp only [PictureMap.euler]
  rw [hv, hf, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  have h : ((Fintype.card D : ℤ) + 2 * k) / 2 = (Fintype.card D : ℤ) / 2 + k := by
    rw [show (Fintype.card D : ℤ) + 2 * k = Fintype.card D + k * 2 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  rw [h]
  ring

/-- The two new faces are cycles of the face permutation of the cut. -/
lemma cut_face_sameCycle (b : Bool) (i j : Fin k) :
    (cut hγ).face.SameCycle (Sum.inr (b, i)) (Sum.inr (b, j)) := by
  rw [cut_face, sameCycle_sumCongr_inr]
  exact ⟨_, rfl, (PolygonSphere.face_classes (finRotate k) finRotate_sameCycle _ _).mpr rfl⟩

lemma cut_components_inr (b : Bool) (i j : Fin k) :
    (cut hγ).components (Sum.inr (b, i)) (Sum.inr (b, j)) :=
  (cut hγ).face_le_components (cut_face_sameCycle hγ b i j)

lemma cut_components_g (i : Fin k) :
    (cut hγ).components (Sum.inl (g i)) (Sum.inr (false, i)) := by
  have h := (cut hγ).edge_le_components (SameCycle.rfl (x := Sum.inl (g i))).apply_right
  rwa [cut_edge, cutEdge_inl_g hγ] at h

lemma cut_components_edge (i : Fin k) :
    (cut hγ).components (Sum.inl (M.edge (g i))) (Sum.inr (true, i)) := by
  have h := (cut hγ).edge_le_components
    (SameCycle.rfl (x := Sum.inl (M.edge (g i)))).apply_right
  rwa [cut_edge, cutEdge_inl_edge hγ] at h

lemma cut_components_face (y : D) :
    (cut hγ).components (Sum.inl y) (Sum.inl (M.face y)) :=
  (cut hγ).face_le_components (SameCycle.rfl (x := Sum.inl y)).apply_right

/-- The components of the old map, after gluing the two sides of the path back together. -/
lemma components_le_glue :
    M.components ≤ glue ((cut hγ).components.comap Sum.inl) (g ⟨0, hγ.pos⟩)
      (M.edge (g ⟨0, hγ.pos⟩)) := by
  set t := (cut hγ).components.comap Sum.inl with ht
  set i₀ : Fin k := ⟨0, hγ.pos⟩
  set t' := glue t (g i₀) (M.edge (g i₀))
  have hle : t ≤ t' := le_glue _ _ _
  have hgg : ∀ i, t (g i) (g i₀) := fun i =>
    (cut hγ).components.trans' (cut_components_g hγ i)
      ((cut hγ).components.trans' (cut_components_inr hγ false i i₀)
        ((cut hγ).components.symm' (cut_components_g hγ i₀)))
  have hee : ∀ i, t (M.edge (g i)) (M.edge (g i₀)) := fun i =>
    (cut hγ).components.trans' (cut_components_edge hγ i)
      ((cut hγ).components.trans' (cut_components_inr hγ true i i₀)
        ((cut hγ).components.symm' (cut_components_edge hγ i₀)))
  have hpair : ∀ i, t' (g i) (M.edge (g i)) := fun i =>
    t'.trans' (hle (hgg i)) (t'.trans' (glue_pair t _ _) (hle (t.symm' (hee i))))
  apply M.components_le
  · intro y
    exact hle (cut_components_face hγ y)
  · intro y
    rcases dart_cases (M := M) (g := g) y with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hg, he⟩
    · exact hpair i
    · rw [M.edge_edge]
      exact t'.symm' (hpair i)
    · apply hle
      have h := (cut hγ).edge_le_components (SameCycle.rfl (x := Sum.inl y)).apply_right
      rwa [cut_edge, cutEdge_inl_other hg he] at h

/-- Every component of the cut contains a dart of the old map. -/
lemma card_components_cut_eq :
    Nat.card (Quotient ((cut hγ).components.comap Sum.inl)) =
      Nat.card (Quotient (cut hγ).components) := by
  apply card_quotient_comap_of_forall
  rintro (y | ⟨b, i⟩)
  · exact ⟨y, (cut hγ).components.refl' _⟩
  · cases b
    · exact ⟨g i, cut_components_g hγ i⟩
    · exact ⟨M.edge (g i), cut_components_edge hγ i⟩

lemma comap_components_iff (i : Fin k) :
    ((cut hγ).components.comap Sum.inl) (g i) (M.edge (g i)) ↔
      (cut hγ).components (Sum.inr (true, i)) (Sum.inr (false, i)) := by
  set s := (cut hγ).components
  constructor
  · intro h
    exact s.trans' (s.symm' (cut_components_edge hγ i))
      (s.trans' (s.symm' h) (cut_components_g hγ i))
  · intro h
    exact s.trans' (cut_components_g hγ i)
      (s.trans' (s.symm' h) (s.symm' (cut_components_edge hγ i)))

/-- Cutting adds at most one component. -/
lemma cut_components_card_le :
    Nat.card (Quotient (cut hγ).components) ≤ Nat.card (Quotient M.components) + 1 := by
  have h1 := card_quotient_le_of_le (components_le_glue hγ)
  have h2 := card_glue ((cut hγ).components.comap Sum.inl) (g ⟨0, hγ.pos⟩)
    (M.edge (g ⟨0, hγ.pos⟩))
  rw [card_components_cut_eq hγ] at h2
  split_ifs at h2 <;> omega

/-- Cutting adds no component if the two new faces stay connected. -/
lemma cut_components_card_le_of_components
    (h : (cut hγ).components (Sum.inr (true, ⟨0, hγ.pos⟩)) (Sum.inr (false, ⟨0, hγ.pos⟩))) :
    Nat.card (Quotient (cut hγ).components) ≤ Nat.card (Quotient M.components) := by
  have h1 := card_quotient_le_of_le (components_le_glue hγ)
  have h2 := card_glue ((cut hγ).components.comap Sum.inl) (g ⟨0, hγ.pos⟩)
    (M.edge (g ⟨0, hγ.pos⟩))
  rw [card_components_cut_eq hγ, ite_eq_left ((comap_components_iff hγ _).mpr h)] at h2
  omega

/-- Every dart in the component of the path lies on one of the two sides of the cut. -/
theorem cut_components_of_components {y : D} {i : Fin k} (hy : M.components y (g i)) (j : Fin k) :
    (cut hγ).components (Sum.inl y) (Sum.inr (true, j)) ∨
      (cut hγ).components (Sum.inl y) (Sum.inr (false, j)) := by
  set i₀ : Fin k := ⟨0, hγ.pos⟩
  set s := (cut hγ).components
  set t := s.comap Sum.inl
  have hgg : t (g i) (g i₀) := s.trans' (cut_components_g hγ i)
    (s.trans' (cut_components_inr hγ false i i₀) (s.symm' (cut_components_g hγ i₀)))
  have h1 : glue t (g i₀) (M.edge (g i₀)) y (g i₀) :=
    (glue t _ _).trans' (components_le_glue hγ hy) (le_glue t _ _ hgg)
  rw [glue_iff] at h1
  by_cases hb : t y (M.edge (g i₀))
  · left
    exact s.trans' hb (s.trans' (cut_components_edge hγ i₀) (cut_components_inr hγ true i₀ j))
  · right
    rw [ite_eq_right hb] at h1
    have h2 : t y (g i₀) := by
      by_cases ha : t (g i₀) (M.edge (g i₀))
      · rw [ite_eq_left ha] at h1
        exact Quotient.exact h1
      · rw [ite_eq_right ha] at h1
        exact Quotient.exact h1
    exact s.trans' h2 (s.trans' (cut_components_g hγ i₀) (cut_components_inr hγ false i₀ j))

variable (hM : M.GenusZero)
include hM

/-- The cut of a genus-zero map has exactly one more component. -/
theorem cut_components_card :
    Nat.card (Quotient (cut hγ).components) = Nat.card (Quotient M.components) + 1 := by
  have h1 := (cut hγ).euler_le
  have h2 := cut_euler hγ
  have h3 := cut_components_card_le hγ
  change M.euler = _ at hM
  omega

/-- The cut of a genus-zero map along a simple closed path has genus zero. -/
theorem cut_genusZero : (cut hγ).GenusZero := by
  change (cut hγ).euler = _
  rw [cut_euler hγ, cut_components_card hγ hM]
  change M.euler = _ at hM
  rw [hM]
  push_cast
  ring

/-- **Jordan curve theorem.** In a genus-zero map, the two sides of a simple closed path lie in
different components of the cut. -/
theorem cut_not_components (i j : Fin k) :
    ¬ (cut hγ).components (Sum.inr (true, i)) (Sum.inr (false, j)) := by
  intro h
  have h' : (cut hγ).components (Sum.inr (true, ⟨0, hγ.pos⟩)) (Sum.inr (false, ⟨0, hγ.pos⟩)) :=
    (cut hγ).components.trans' (cut_components_inr hγ true _ _)
      ((cut hγ).components.trans' h (cut_components_inr hγ false _ _))
  have h1 := cut_components_card_le_of_components hγ h'
  have h2 := cut_components_card hγ hM
  omega

end Cut

end MapCut

end

end BurnsideDehn
