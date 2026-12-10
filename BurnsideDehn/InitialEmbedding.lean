/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib

/-!
# The initial embedding `x ↦ x_{x,0} x_{x,1} ⋯ x_{x,M-1}`

W25 (Wagner, arXiv:2509.17841) §13 embeds a group `G = ⟨X | R⟩` into the group
`G̃ = ⟨X̃ | R̃⟩`, where `X̃ = X × {0, …, M-1}`, `x̃ = x_{x,0} ⋯ x_{x,M-1}`, `w̃` is obtained from a word
`w` by replacing every letter `x^{±1}` by `x̃^{±1}`, and `R̃ = {r̃ | r ∈ R}`. W25 states:

* Lemma 13.1: `w ↦ w̃` induces an embedding `φ : G → G̃`;
* Lemma 13.3: `|φ(g)|_{X̃} = M |g|_X` for all `g`, so `φ` is bi-Lipschitz;
* Lemma 13.5: if `⟨X | R₁⟩` and `⟨X | R₂⟩` with `R₂ ⊆ R₁` present the same group, then the identity
  on `X̃` induces an isomorphism `G̃₁ ≅ G̃₂`.

W25 cites Lemmas 13.1 and 13.3 as Lemmas 3.2 and 3.4 of its reference [29] (= W20), but the text
attributes the construction to Section 3 of its reference [28] (Wagner, *Malnormal subgroups of
finitely presented groups*, 2024), adapted from Ol'shanskii's *The SQ-universality of hyperbolic
groups* (1995); W20 has no such lemmas. The sources argue with diagrams (via Lemma 13.2). Here the
proofs are elementary: for every `j`, the retraction `ψ_j : x_{x,j'} ↦ x` if `j' = j`, `↦ 1`
otherwise, satisfies `ψ_j(w̃) = w`, so it maps `R̃` onto `R` and induces a left inverse of `φ`
(Lemma 13.1); and a word `W` over `X̃` with value `φ(g)` has, for each `j`, at least `|g|_X`
letters `x_{·,j}^{±1}` (apply `ψ_j`), so `|W| ≥ M |g|_X` (Lemma 13.3). Lemma 13.5 holds because
`w ↦ w̃` is a homomorphism of free groups, so it maps the normal closure of `R₂` into the normal
closure of `R̃₂`; Lemma 13.2 is not needed for it.

Relator sets are subsets of the free group `F(X)` (Mathlib's `PresentedGroup`); `X` and `R` may be
infinite. A presentation `P` of this library presents `PresentedGroup (FreeGroup.mk '' P.rels)`.

## Main definitions

* `BurnsideDehn.InitialEmbedding.tilde M : FreeGroup X →* FreeGroup (X × Fin M)`: `w ↦ w̃`.
* `BurnsideDehn.InitialEmbedding.embed`: the homomorphism `φ : ⟨X | R⟩ → ⟨X̃ | R̃⟩`.
* `BurnsideDehn.InitialEmbedding.gens`: the generating family `X` of `⟨X | R⟩`.

## Main results

* `BurnsideDehn.InitialEmbedding.embed_injective` (W25 Lemma 13.1).
* `BurnsideDehn.InitialEmbedding.wordLength_embed` (W25 Lemma 13.3).
* `BurnsideDehn.InitialEmbedding.tildeEquiv` (W25 Lemma 13.5).
-/

namespace BurnsideDehn

namespace InitialEmbedding

universe u

variable {X : Type u} (M : ℕ)

/-- The element `x̃ = x_{x,0} x_{x,1} ⋯ x_{x,M-1}` of `F(X × Fin M)` (W25 §13). -/
def tildeOf (x : X) : FreeGroup (X × Fin M) :=
  (List.ofFn fun j : Fin M => FreeGroup.of (x, j)).prod

/-- The homomorphism `w ↦ w̃ = w(x̃₁, …, x̃ₖ)` of free groups (W25 §13). -/
def tilde : FreeGroup X →* FreeGroup (X × Fin M) := FreeGroup.lift (tildeOf M)

@[simp] lemma tilde_of (x : X) : tilde M (FreeGroup.of x) = tildeOf M x :=
  FreeGroup.lift_apply_of

/-- The retraction `ψ_j : F(X × Fin M) → F(X)`, `x_{x,j'} ↦ x` if `j' = j` and `↦ 1` otherwise. -/
def proj (j : Fin M) : FreeGroup (X × Fin M) →* FreeGroup X :=
  FreeGroup.lift fun p => if p.2 = j then FreeGroup.of p.1 else 1

@[simp] lemma proj_of (j : Fin M) (p : X × Fin M) :
    proj M j (FreeGroup.of p) = if p.2 = j then FreeGroup.of p.1 else 1 :=
  FreeGroup.lift_apply_of

lemma prod_ofFn_ite {G : Type*} [Monoid G] : ∀ {n : ℕ} (j : Fin n) (a : G),
    (List.ofFn fun i : Fin n => if i = j then a else 1).prod = a
  | 0, j, _ => j.elim0
  | n + 1, j, a => by
    rw [List.ofFn_succ, List.prod_cons]
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j =>
      have h : ∀ i : Fin n, (Fin.succ i = Fin.succ j) = (i = j) := fun i => propext Fin.succ_inj
      simp only [h, prod_ofFn_ite j a, (Fin.succ_ne_zero j).symm, ite_false, one_mul]

lemma proj_tildeOf (j : Fin M) (x : X) : proj M j (tildeOf M x) = FreeGroup.of x := by
  rw [tildeOf, map_list_prod, List.map_ofFn]
  have h : (⇑(proj M j) ∘ fun i : Fin M => FreeGroup.of (x, i)) =
      fun i => if i = j then FreeGroup.of x else 1 := by
    funext i
    simp
  rw [h, prod_ofFn_ite]

/-- `ψ_j(w̃) = w`. -/
@[simp] lemma proj_tilde (j : Fin M) (g : FreeGroup X) : proj M j (tilde M g) = g := by
  have h : (proj M j).comp (tilde M) = MonoidHom.id (FreeGroup X) :=
    FreeGroup.ext_hom _ _ fun x => by simp [proj_tildeOf]
  exact DFunLike.congr_fun h g

lemma mk_map_true (L : List (X × Fin M)) :
    FreeGroup.mk (L.map fun a => (a, true)) = (L.map FreeGroup.of).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, FreeGroup.of, FreeGroup.mul_mk]
    rfl

/-- `x̃` is the value of the word `x_{x,0} ⋯ x_{x,M-1}` of length `M`. -/
lemma mk_ofFn (x : X) : FreeGroup.mk (List.ofFn fun j : Fin M => ((x, j), true)) = tildeOf M x := by
  have h : (List.ofFn fun j : Fin M => ((x, j), true)) =
      (List.ofFn fun j : Fin M => (x, j)).map fun a => (a, true) := by
    rw [List.map_ofFn]
    rfl
  rw [h, mk_map_true, List.map_ofFn]
  rfl

section Presented

variable {M} (rels : Set (FreeGroup X))

/-- The homomorphism `φ : G = ⟨X | R⟩ → G̃ = ⟨X̃ | R̃⟩` induced by `w ↦ w̃` (W25 Lemma 13.1). -/
def embed : PresentedGroup rels →* PresentedGroup (tilde M '' rels) :=
  PresentedGroup.map (tilde M) (Set.mapsTo_image _ _)

@[simp] lemma embed_mk (g : FreeGroup X) :
    embed rels (PresentedGroup.mk rels g) = PresentedGroup.mk (tilde M '' rels) (tilde M g) := rfl

/-- The homomorphism `G̃ → G` induced by the retraction `ψ_j`. -/
def retract (j : Fin M) : PresentedGroup (tilde M '' rels) →* PresentedGroup rels :=
  PresentedGroup.map (proj M j) (by
    rintro _ ⟨r, hr, rfl⟩
    rwa [proj_tilde])

@[simp] lemma retract_mk (j : Fin M) (g : FreeGroup (X × Fin M)) :
    retract rels j (PresentedGroup.mk _ g) = PresentedGroup.mk rels (proj M j g) := rfl

lemma retract_embed (j : Fin M) (g : PresentedGroup rels) : retract rels j (embed rels g) = g := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective rels g
  rw [embed_mk, retract_mk, proj_tilde]

/-- **W25 Lemma 13.1**: for `M ≥ 1`, the map `w ↦ w̃` induces an embedding of `G = ⟨X | R⟩` into
`G̃ = ⟨X̃ | R̃⟩`. -/
theorem embed_injective (hM : 0 < M) : Function.Injective (embed (M := M) rels) :=
  Function.LeftInverse.injective (retract_embed rels ⟨0, hM⟩)

/-- The generating family `X` of `⟨X | R⟩`. -/
def gens : Group.Generators (PresentedGroup rels) X :=
  Group.Generators.ofFreeGroupHom (PresentedGroup.mk rels) (PresentedGroup.mk_surjective rels)

lemma gens_val (x : X) : (gens rels).val x = PresentedGroup.mk rels (FreeGroup.of x) := rfl

lemma gens_wordProd (l : List (X × Bool)) :
    (gens rels).wordProd l = PresentedGroup.mk rels (FreeGroup.mk l) := by
  simp [Group.Generators.wordProd, gens, Group.Generators.ofFreeGroupHom_lift]

lemma wordLength_embed_wordProd_le (l : List (X × Bool)) :
    (gens (tilde M '' rels)).wordLength (embed rels ((gens rels).wordProd l)) ≤ M * l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨x, b⟩ := p
    rw [Group.Generators.wordProd_cons, map_mul, List.length_cons, Nat.mul_succ, add_comm]
    refine ((gens _).wordLength_mul_le _ _).trans (Nat.add_le_add ?_ ih)
    have h0 : (gens (tilde M '' rels)).wordLength (embed rels ((gens rels).val x)) ≤ M := by
      have h1 : embed rels ((gens rels).val x) =
          (gens (tilde M '' rels)).wordProd (List.ofFn fun j : Fin M => ((x, j), true)) := by
        rw [gens_wordProd, mk_ofFn, gens_val, embed_mk, tilde_of]
      rw [h1]
      exact ((gens _).wordLength_wordProd_le _).trans (by simp)
    cases b
    · simpa only [Bool.cond_false, map_inv, Group.Generators.wordLength_inv] using h0
    · simpa only [Bool.cond_true] using h0

lemma retract_wordProd (j : Fin M) (L : List ((X × Fin M) × Bool)) :
    retract rels j ((gens (tilde M '' rels)).wordProd L) =
      (gens rels).wordProd ((L.filter fun p => p.1.2 = j).map fun p => (p.1.1, p.2)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨⟨x, i⟩, b⟩ := p
    rw [Group.Generators.wordProd_cons, map_mul, ih]
    by_cases hi : i = j
    · subst hi
      rw [List.filter_cons_of_pos (by simp), List.map_cons, Group.Generators.wordProd_cons]
      have h : retract rels i ((gens (tilde M '' rels)).val (x, i)) = (gens rels).val x := by
        rw [gens_val, gens_val, retract_mk, proj_of]
        simp
      cases b <;> simp only [Bool.cond_false, Bool.cond_true, map_inv, h]
    · rw [List.filter_cons_of_neg (by simpa using hi)]
      have h : retract rels j ((gens (tilde M '' rels)).val (x, i)) = 1 := by
        rw [gens_val, retract_mk, proj_of]
        simp [hi]
      cases b <;> simp only [Bool.cond_false, Bool.cond_true, map_inv, h, inv_one, one_mul]

lemma sum_length_filter (L : List ((X × Fin M) × Bool)) :
    ∑ j : Fin M, ((L.filter fun p => p.1.2 = j).map fun p => (p.1.1, p.2)).length = L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.length_map, ← List.countP_eq_length_filter] at ih ⊢
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

/-- **W25 Lemma 13.3**: `|φ(g)|_{X̃} = M |g|_X` for every `g ∈ G`, the word lengths being taken
with respect to the generators `X̃` of `G̃` and `X` of `G`. -/
theorem wordLength_embed (g : PresentedGroup rels) :
    (gens (tilde M '' rels)).wordLength (embed rels g) = M * (gens rels).wordLength g := by
  apply le_antisymm
  · obtain ⟨l, hl, rfl⟩ := (gens rels).exists_isGeodesic g
    rw [hl.eq]
    exact wordLength_embed_wordProd_le rels l
  · obtain ⟨L, hL, hLg⟩ := (gens (tilde M '' rels)).exists_isGeodesic (embed rels g)
    rw [← hLg, hL.eq, ← sum_length_filter L]
    have h : ∀ j : Fin M, (gens rels).wordLength g ≤
        ((L.filter fun p => p.1.2 = j).map fun p => (p.1.1, p.2)).length := by
      intro j
      have h1 := (gens rels).wordLength_wordProd_le
        ((L.filter fun p => p.1.2 = j).map fun p => (p.1.1, p.2))
      rwa [← retract_wordProd, hLg, retract_embed] at h1
    calc M * (gens rels).wordLength g = ∑ _j : Fin M, (gens rels).wordLength g := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => h j

/-- W25 Lemma 13.3 for distances: `|φ(g)⁻¹ φ(g')|_{X̃} = M |g⁻¹ g'|_X`, so for `M ≥ 1` the
embedding `φ` is bi-Lipschitz for the word metrics. -/
theorem wordLength_embed_inv_mul (g g' : PresentedGroup rels) :
    (gens (tilde M '' rels)).wordLength ((embed rels g)⁻¹ * embed rels g') =
      M * (gens rels).wordLength (g⁻¹ * g') := by
  rw [← map_inv, ← map_mul, wordLength_embed]

end Presented

/-- **W25 Lemma 13.5**: let `⟨X | R₁⟩` and `⟨X | R₂⟩` present the same group, with `R₂ ⊆ R₁`
(the identity on `X` induces an isomorphism, i.e. every relator of `R₁` is a consequence of `R₂`).
Then `R̃₁` and `R̃₂` have the same normal closure in `F(X̃)`. -/
theorem normalClosure_tilde_eq {rels₁ rels₂ : Set (FreeGroup X)} (h₂₁ : rels₂ ⊆ rels₁)
    (h₁₂ : rels₁ ⊆ Subgroup.normalClosure rels₂) :
    Subgroup.normalClosure (tilde M '' rels₁) = Subgroup.normalClosure (tilde M '' rels₂) := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨r, hr, rfl⟩
    exact Subgroup.comap_normalClosure_image_ge rels₂ (tilde M) (h₁₂ hr)
  · exact Subgroup.normalClosure_mono (Set.image_mono h₂₁)

/-- **W25 Lemma 13.5**: under the hypotheses of `normalClosure_tilde_eq`, the identity on `X̃`
induces an isomorphism `G̃₁ ≅ G̃₂`. -/
def tildeEquiv {rels₁ rels₂ : Set (FreeGroup X)} (h₂₁ : rels₂ ⊆ rels₁)
    (h₁₂ : rels₁ ⊆ Subgroup.normalClosure rels₂) :
    PresentedGroup (tilde M '' rels₁) ≃* PresentedGroup (tilde M '' rels₂) :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_tilde_eq M h₂₁ h₁₂)

@[simp] lemma tildeEquiv_mk {rels₁ rels₂ : Set (FreeGroup X)} (h₂₁ : rels₂ ⊆ rels₁)
    (h₁₂ : rels₁ ⊆ Subgroup.normalClosure rels₂) (g : FreeGroup (X × Fin M)) :
    tildeEquiv M h₂₁ h₁₂ (PresentedGroup.mk _ g) = PresentedGroup.mk _ g := rfl

end InitialEmbedding

end BurnsideDehn
