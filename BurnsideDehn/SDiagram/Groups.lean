/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Presentation
import SMachineEmulation.SMachine.Group

/-!
# The canonical presentations of `M(S)`, `M_Ω(S)`, `G(S)` and `G_Ω(S)`

The groups of an S-machine `S` (W25 §7.1, W20 §6.1, where W25 is Wagner, arXiv:2509.17841, and
W20 is Wagner, arXiv:2010.05381) as presentations in the sense of
`BurnsideDehn.Presentation`, i.e. with relators that are cyclically reduced words, so that van
Kampen diagrams over them can be formed.

The generators are those of `SMachineEmulation.SMachine.Gen`: state letters `Q`, tape letters `Y`,
and letters `θ_i` for every positive rule `θ` and every `i ∈ {0, …, N}`. The relators, written as
words, are

* the `(θ, q)`-relators `q_i θ_{i+1} α_{i+1,θ}⁻¹ q_i'⁻¹ ω_{i,θ}⁻¹ θ_i⁻¹` (the relation
  `q_i θ_{i+1} = θ_i ω_{i,θ} q_i' α_{i+1,θ}`, with the tape words written in reduced form);
* the `(θ, a)`-relators `θ_i a θ_i⁻¹ a⁻¹` for `a ∈ Y_i(θ)`;
* for `M_Ω(S)`, `G_Ω(S)`: the cyclic reduction of the reduced form of each `ω ∈ Ω ⊆ F(Y)`
  (the `a`-relators);
* for `G(S)`, `G_Ω(S)`: the hub `W_ac = q_0 q_1 ⋯ q_N` (the accept configuration, all of whose
  tape words are empty).

## Main definitions

* `BurnsideDehn.SDiagram.thetaQWord`, `thetaAWord`, `omegaWord`, `hubWord`: the relators.
* `BurnsideDehn.SDiagram.mPres`, `mΩPres`, `gPres`, `gΩPres`: the presentations.

## Main results

* `BurnsideDehn.SDiagram.mk_image_mRels`: the relators of `mPres S` are, as elements of the free
  group, exactly the relators `SMachineEmulation.SMachine.rels` of `M(S)`.
* `BurnsideDehn.SDiagram.mEquiv`, `mΩEquiv`, `gEquiv`, `gΩEquiv`: the groups presented are the
  groups `MGroup`, `MGroupΩ`, `GGroup`, `GGroupΩ` of `SMachineEmulation`, by isomorphisms that are
  the identity on the free group. For `M(S)` and `G(S)` the relator sets agree in the free group;
  for the `a`-relators each relator is conjugate to the original one.
-/

namespace BurnsideDehn

open SMachineEmulation
open OAI.HyperbolicObstruction.WordPictures (Word)

universe u v w

/-- Two sets of relators with the same normal closure present the same group, by the identity on
the free group. -/
def presentedGroupEquivOfEq {α : Type*} {s t : Set (FreeGroup α)}
    (h : Subgroup.normalClosure s = Subgroup.normalClosure t) :
    PresentedGroup s ≃* PresentedGroup t :=
  QuotientGroup.quotientMulEquivOfEq h

@[simp] lemma presentedGroupEquivOfEq_mk {α : Type*} {s t : Set (FreeGroup α)}
    (h : Subgroup.normalClosure s = Subgroup.normalClosure t) (x : FreeGroup α) :
    presentedGroupEquivOfEq h (PresentedGroup.mk s x) = PresentedGroup.mk t x :=
  rfl

/-- If every element of `s` is conjugate to an element of `t` and conversely, `s` and `t` have the
same normal closure. -/
lemma normalClosure_eq_of_conj {G : Type*} [Group G] {s t : Set G}
    (hst : ∀ x ∈ s, ∃ y ∈ t, ∃ c : G, x = c * y * c⁻¹)
    (hts : ∀ y ∈ t, ∃ x ∈ s, ∃ c : G, y = c * x * c⁻¹) :
    Subgroup.normalClosure s = Subgroup.normalClosure t := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨y, hy, c, rfl⟩ := hst x hx
    exact (Subgroup.normalClosure_normal).conj_mem _ (Subgroup.subset_normalClosure hy) c
  · apply Subgroup.normalClosure_le_normal
    intro y hy
    obtain ⟨x, hx, c, rfl⟩ := hts y hy
    exact (Subgroup.normalClosure_normal).conj_mem _ (Subgroup.subset_normalClosure hx) c

namespace FreeGroupWords

variable {α : Type*}

lemma isReduced_append' {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁)
    (h₂ : FreeGroup.IsReduced L₂)
    (h : ∀ x ∈ L₁.getLast?, ∀ y ∈ L₂.head?, x.1 = y.1 → x.2 = y.2) :
    FreeGroup.IsReduced (L₁ ++ L₂) :=
  List.IsChain.append h₁ h₂ h

lemma isReduced_append {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁)
    (h₂ : FreeGroup.IsReduced L₂) (h : ∀ x ∈ L₁.getLast?, ∀ y ∈ L₂.head?, x.1 ≠ y.1) :
    FreeGroup.IsReduced (L₁ ++ L₂) :=
  List.IsChain.append h₁ h₂ fun x hx y hy hxy => absurd hxy (h x hx y hy)

/-- A word all of whose letters are positive is reduced. -/
lemma isReduced_of_forall_snd {L : List (α × Bool)} (h : ∀ x ∈ L, x.2 = true) :
    FreeGroup.IsReduced L := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a L ih =>
    refine isReduced_append' (L₁ := [a]) FreeGroup.IsReduced.singleton
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) ?_
    intro x hx y hy _
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    rw [← hx, h a List.mem_cons_self, h y (List.mem_cons_of_mem _ (List.mem_of_mem_head? hy))]

lemma isReduced_cons {a : α × Bool} {L : List (α × Bool)} (h : FreeGroup.IsReduced L)
    (ha : ∀ y ∈ L.head?, a.1 ≠ y.1) : FreeGroup.IsReduced (a :: L) :=
  isReduced_append (L₁ := [a]) FreeGroup.IsReduced.singleton h (by simpa using ha)

/-- Renaming the generators injectively keeps a word reduced. -/
lemma isReduced_map {β : Type*} {f : α → β} (hf : Function.Injective f) {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.map fun p => (f p.1, p.2)) := by
  unfold FreeGroup.IsReduced at h ⊢
  rw [List.isChain_map]
  exact h.imp fun a b hab he => hab (hf he)

/-- Renaming the generators injectively keeps a word cyclically reduced. -/
lemma isCyclicallyReduced_map {β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List (α × Bool)} (h : FreeGroup.IsCyclicallyReduced L) :
    FreeGroup.IsCyclicallyReduced (L.map fun p => (f p.1, p.2)) := by
  refine ⟨isReduced_map hf h.1, ?_⟩
  intro a ha b hb hab
  rw [List.getLast?_map] at ha
  rw [List.head?_map] at hb
  obtain ⟨a', ha', rfl⟩ := Option.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Option.mem_map.mp hb
  exact h.2 a' ha' b' hb' (hf hab)

lemma mem_head?_append {L₁ L₂ : List α} {y : α} (h : y ∈ (L₁ ++ L₂).head?) :
    y ∈ L₁ ∨ y ∈ L₂.head? := by
  cases L₁ with
  | nil => exact Or.inr (by simpa using h)
  | cons a L =>
    left
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at h
    exact h ▸ List.mem_cons_self

lemma mem_getLast?_mem {L : List α} {x : α} (h : x ∈ L.getLast?) : x ∈ L :=
  List.mem_of_getLast? h

lemma mem_head?_mem {L : List α} {x : α} (h : x ∈ L.head?) : x ∈ L :=
  List.mem_of_mem_head? h

end FreeGroupWords

namespace SDiagram

open FreeGroupWords

variable {Q : Type u} {Y : Type v} {R : Type w}

section Letters

variable (S : SMachine Q Y R)

/-- The `q`-letter `q^{±1}` (`b = true` for `q`, `false` for `q⁻¹`). -/
def qLetter (q : Q) (b : Bool) : S.Gen × Bool := (Sum.inl q, b)

/-- The `a`-letter `a^{±1}`. -/
def aLetter (a : Y) (b : Bool) : S.Gen × Bool := (Sum.inr (Sum.inl a), b)

/-- The `θ`-letter `θ_i^{±1}`. -/
def tLetter (r : R) (i : Fin (S.N + 1)) (b : Bool) : S.Gen × Bool := (Sum.inr (Sum.inr (r, i)), b)

/-- A word over the tape alphabet `Y`, as a word over the generators of `M(S)`. -/
def aWordOf (L : List (Y × Bool)) : Word S.Gen := L.map fun p => (Sum.inr (Sum.inl p.1), p.2)

/-- The generator of a tape letter. -/
def aGen (a : Y) : S.Gen := Sum.inr (Sum.inl a)

lemma aGen_injective : Function.Injective (aGen S) := fun a b h => by
  simpa [aGen] using h

lemma aWordOf_eq (L : List (Y × Bool)) : aWordOf S L = L.map fun p => (aGen S p.1, p.2) := rfl

lemma mk_aWordOf (L : List (Y × Bool)) :
    FreeGroup.mk (aWordOf S L) = S.aHom (FreeGroup.mk L) := by
  rw [SMachine.aHom, FreeGroup.map.mk]
  rfl

lemma mem_aWordOf {L : List (Y × Bool)} {x : S.Gen × Bool} (hx : x ∈ aWordOf S L) :
    ∃ a, x.1 = Sum.inr (Sum.inl a) := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨p.1, rfl⟩

lemma aWordOf_append (L L' : List (Y × Bool)) :
    aWordOf S (L ++ L') = aWordOf S L ++ aWordOf S L' := List.map_append

lemma aWordOf_invRev (L : List (Y × Bool)) :
    aWordOf S (FreeGroup.invRev L) = FreeGroup.invRev (aWordOf S L) := by
  simp [aWordOf, FreeGroup.invRev, List.map_reverse]

variable [DecidableEq Y]

/-- The reduced form of a tape word, as a word over the generators of `M(S)`. -/
def aWord (x : FreeGroup Y) : Word S.Gen := aWordOf S x.toWord

lemma mk_aWord (x : FreeGroup Y) : FreeGroup.mk (aWord S x) = S.aHom x := by
  rw [aWord, mk_aWordOf, FreeGroup.mk_toWord]

lemma isReduced_aWord (x : FreeGroup Y) : FreeGroup.IsReduced (aWord S x) :=
  isReduced_map (aGen_injective S) FreeGroup.isReduced_toWord

lemma aWord_inv (x : FreeGroup Y) : aWord S x⁻¹ = FreeGroup.invRev (aWord S x) := by
  rw [aWord, aWord, FreeGroup.toWord_inv, aWordOf_invRev]

end Letters

/-! ### The relators -/

section Relators

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- The `(θ, q)`-relator of the positive rule `r` and the part `i` (W25 §7.1, W20 §6.1):
`q_i θ_{i+1} α_{i+1,θ}⁻¹ q_i'⁻¹ ω_{i,θ}⁻¹ θ_i⁻¹`, where `θ` reads `q_i` and writes `q_i'` in
part `i`. -/
def thetaQWord (r : R) (i : Fin (S.N + 1)) : Word S.Gen :=
  qLetter S ((S.rule r).src i) true :: tLetter S r (i + 1) true ::
    (aWord S ((S.rule r).α (i + 1))⁻¹ ++ qLetter S ((S.rule r).tgt i) false ::
      (aWord S ((S.rule r).ω i)⁻¹ ++ [tLetter S r i false]))

/-- The `(θ, a)`-relator `θ_i a θ_i⁻¹ a⁻¹` (W25 §7.1, W20 §6.1). -/
def thetaAWord (r : R) (i : Fin (S.N + 1)) (a : Y) : Word S.Gen :=
  [tLetter S r i true, aLetter S a true, tLetter S r i false, aLetter S a false]

/-- The `a`-relator of `ω ∈ F(Y)`: the cyclic reduction of the reduced word of `ω`. -/
def omegaWord (x : FreeGroup Y) : Word S.Gen :=
  aWordOf S (FreeGroup.reduceCyclically x.toWord)

/-- The relators of `M(S)`: the `(θ, q)`-relators for all `θ ∈ Θ⁺` and `0 ≤ i ≤ N`, and the
`(θ, a)`-relators for `a ∈ Y_i(θ)` (W25 §7.1). -/
def mRels : Set (Word S.Gen) :=
  Set.range (fun p : R × Fin (S.N + 1) => thetaQWord S p.1 p.2) ∪
    {x | ∃ r i a, a ∈ (S.rule r).dom ∩ S.Ys i ∧ x = thetaAWord S r i a}

lemma thetaQWord_mem_mRels (r : R) (i : Fin (S.N + 1)) : thetaQWord S r i ∈ mRels S :=
  Or.inl ⟨(r, i), rfl⟩

lemma thetaAWord_mem_mRels {r : R} {i : Fin (S.N + 1)} {a : Y}
    (ha : a ∈ (S.rule r).dom ∩ S.Ys i) : thetaAWord S r i a ∈ mRels S :=
  Or.inr ⟨r, i, a, ha, rfl⟩

/-! #### The relators are cyclically reduced -/

omit [DecidableEq Y] in
lemma isCyclicallyReduced_thetaAWord (r : R) (i : Fin (S.N + 1)) (a : Y) :
    FreeGroup.IsCyclicallyReduced (thetaAWord S r i a) := by
  refine ⟨?_, ?_⟩
  · simp [thetaAWord, FreeGroup.IsReduced, tLetter, aLetter]
  · simp [thetaAWord, tLetter, aLetter]

lemma isCyclicallyReduced_thetaQWord (r : R) (i : Fin (S.N + 1)) :
    FreeGroup.IsCyclicallyReduced (thetaQWord S r i) := by
  have hA : ∀ (x : FreeGroup Y), ∀ y ∈ aWord S x, ∃ a, y.1 = Sum.inr (Sum.inl a) :=
    fun x y hy => mem_aWordOf S hy
  -- the tail `ω⁻¹ θ_i⁻¹`
  have h1 : FreeGroup.IsReduced (aWord S ((S.rule r).ω i)⁻¹ ++ [tLetter S r i false]) := by
    refine isReduced_append (isReduced_aWord S _) FreeGroup.IsReduced.singleton ?_
    intro x hx y hy
    obtain ⟨a, ha⟩ := hA _ x (mem_getLast?_mem hx)
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    simp [ha, tLetter]
  have h2 : FreeGroup.IsReduced (qLetter S ((S.rule r).tgt i) false ::
      (aWord S ((S.rule r).ω i)⁻¹ ++ [tLetter S r i false])) := by
    refine isReduced_cons h1 ?_
    intro y hy
    rcases mem_head?_append hy with hy | hy
    · obtain ⟨a, ha⟩ := hA _ y hy
      simp [ha, qLetter]
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      simp [qLetter, tLetter]
  have h3 : FreeGroup.IsReduced (aWord S ((S.rule r).α (i + 1))⁻¹ ++
      qLetter S ((S.rule r).tgt i) false ::
        (aWord S ((S.rule r).ω i)⁻¹ ++ [tLetter S r i false])) := by
    refine isReduced_append (isReduced_aWord S _) h2 ?_
    intro x hx y hy
    obtain ⟨a, ha⟩ := hA _ x (mem_getLast?_mem hx)
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    simp [ha, qLetter]
  have h4 : FreeGroup.IsReduced (tLetter S r (i + 1) true ::
      (aWord S ((S.rule r).α (i + 1))⁻¹ ++ qLetter S ((S.rule r).tgt i) false ::
        (aWord S ((S.rule r).ω i)⁻¹ ++ [tLetter S r i false]))) := by
    refine isReduced_cons h3 ?_
    intro y hy
    rcases mem_head?_append hy with hy | hy
    · obtain ⟨a, ha⟩ := hA _ y hy
      simp [ha, tLetter]
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      simp [qLetter, tLetter]
  have h5 : FreeGroup.IsReduced (thetaQWord S r i) := by
    refine isReduced_cons h4 ?_
    intro y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    simp [qLetter, tLetter]
  refine ⟨h5, ?_⟩
  intro a ha b hb hab
  simp only [thetaQWord, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  have e : thetaQWord S r i = (qLetter S ((S.rule r).src i) true :: tLetter S r (i + 1) true ::
      (aWord S ((S.rule r).α (i + 1))⁻¹ ++ qLetter S ((S.rule r).tgt i) false ::
        aWord S ((S.rule r).ω i)⁻¹)) ++ [tLetter S r i false] := by
    simp [thetaQWord]
  rw [e, List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
  subst ha
  simp [qLetter, tLetter] at hab

lemma isCyclicallyReduced_omegaWord (x : FreeGroup Y) :
    FreeGroup.IsCyclicallyReduced (omegaWord S x) :=
  isCyclicallyReduced_map (aGen_injective S)
    (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord)

lemma isCyclicallyReduced_of_mem_mRels {x : Word S.Gen} (hx : x ∈ mRels S) :
    FreeGroup.IsCyclicallyReduced x := by
  rcases hx with ⟨⟨r, i⟩, rfl⟩ | ⟨r, i, a, -, rfl⟩
  · exact isCyclicallyReduced_thetaQWord S r i
  · exact isCyclicallyReduced_thetaAWord S r i a

/-! #### The relators in the free group -/

lemma mk_thetaQWord (r : R) (i : Fin (S.N + 1)) :
    FreeGroup.mk (thetaQWord S r i) = S.thetaQRel r i := by
  have e : thetaQWord S r i = [qLetter S ((S.rule r).src i) true] ++
      [tLetter S r (i + 1) true] ++ aWord S ((S.rule r).α (i + 1))⁻¹ ++
      [qLetter S ((S.rule r).tgt i) false] ++ aWord S ((S.rule r).ω i)⁻¹ ++
      [tLetter S r i false] := by
    simp [thetaQWord]
  rw [e]
  simp only [← FreeGroup.mul_mk, mk_aWord, SMachine.thetaQRel, map_inv]
  have hq : ∀ q : Q, FreeGroup.mk [qLetter S q true] = S.qGen q := fun _ => rfl
  have hq' : ∀ q : Q, FreeGroup.mk [qLetter S q false] = (S.qGen q)⁻¹ := fun _ => rfl
  have ht : ∀ j, FreeGroup.mk [tLetter S r j true] = S.tGen r j := fun _ => rfl
  have ht' : ∀ j, FreeGroup.mk [tLetter S r j false] = (S.tGen r j)⁻¹ := fun _ => rfl
  rw [hq, hq', ht, ht']
  group

omit [DecidableEq Y] in
lemma mk_thetaAWord (r : R) (i : Fin (S.N + 1)) (a : Y) :
    FreeGroup.mk (thetaAWord S r i a) = S.thetaARel r i a := by
  have e : thetaAWord S r i a = [tLetter S r i true] ++ [aLetter S a true] ++
      [tLetter S r i false] ++ [aLetter S a false] := rfl
  rw [e]
  simp only [← FreeGroup.mul_mk, SMachine.thetaARel]
  have h1 : FreeGroup.mk [tLetter S r i true] = S.tGen r i := rfl
  have h2 : FreeGroup.mk [tLetter S r i false] = (S.tGen r i)⁻¹ := rfl
  have h3 : FreeGroup.mk [aLetter S a true] = S.aHom (FreeGroup.of a) := rfl
  have h4 : FreeGroup.mk [aLetter S a false] = (S.aHom (FreeGroup.of a))⁻¹ := rfl
  rw [h1, h2, h3, h4]
  group

/-- The relators of `mPres S` are, in the free group, exactly the relators of `M(S)` in
`SMachineEmulation`. -/
theorem mk_image_mRels : FreeGroup.mk '' mRels S = S.rels := by
  ext x
  simp only [mRels, SMachine.rels, Set.image_union, Set.mem_union, Set.mem_image, Set.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨y, ⟨p, rfl⟩, rfl⟩ | ⟨y, ⟨r, i, a, ha, rfl⟩, rfl⟩)
    · exact Or.inl ⟨p, (mk_thetaQWord S p.1 p.2).symm⟩
    · exact Or.inr ⟨r, i, a, ha, (mk_thetaAWord S r i a).symm⟩
  · rintro (⟨p, rfl⟩ | ⟨r, i, a, ha, rfl⟩)
    · exact Or.inl ⟨_, ⟨p, rfl⟩, mk_thetaQWord S p.1 p.2⟩
    · exact Or.inr ⟨_, ⟨r, i, a, ha, rfl⟩, mk_thetaAWord S r i a⟩

/-- An `a`-relator is conjugate in the free group to the image of `ω`. -/
lemma aHom_eq_conj_omegaWord (x : FreeGroup Y) :
    ∃ c : FreeGroup S.Gen, S.aHom x = c * FreeGroup.mk (omegaWord S x) * c⁻¹ := by
  refine ⟨FreeGroup.mk (aWordOf S (FreeGroup.reduceCyclically.conjugator x.toWord)), ?_⟩
  have h := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), ← h]
  rw [omegaWord, ← mk_aWordOf, aWordOf_append, aWordOf_append, ← FreeGroup.mul_mk,
    ← FreeGroup.mul_mk, aWordOf_invRev, ← FreeGroup.inv_mk]

end Relators

/-! ### The presentations and the groups -/

section Presentations

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- The canonical presentation of `M(S)` (W25 §7.1, W20 §6.1). -/
def mPres : Presentation S.Gen where
  rels := mRels S
  cyclicallyReduced := fun _ hx => isCyclicallyReduced_of_mem_mRels S hx

/-- The relators of `M_Ω(S)`: those of `M(S)` and the `a`-relators of `Ω ⊆ F(Y)`. -/
def mΩRels (Ω : Set (FreeGroup Y)) : Set (Word S.Gen) := mRels S ∪ omegaWord S '' Ω

lemma isCyclicallyReduced_of_mem_mΩRels {Ω : Set (FreeGroup Y)} {x : Word S.Gen}
    (hx : x ∈ mΩRels S Ω) : FreeGroup.IsCyclicallyReduced x := by
  rcases hx with hx | ⟨y, -, rfl⟩
  · exact isCyclicallyReduced_of_mem_mRels S hx
  · exact isCyclicallyReduced_omegaWord S y

/-- The canonical presentation of `M_Ω(S) = M(S)/⟨⟨Ω⟩⟩` (W25 §7.1, W20 §6.1). -/
def mΩPres (Ω : Set (FreeGroup Y)) : Presentation S.Gen where
  rels := mΩRels S Ω
  cyclicallyReduced := fun _ hx => isCyclicallyReduced_of_mem_mΩRels S hx

/-- The group presented by `mPres S` is `M(S)` (`SMachineEmulation.SMachine.MGroup`). -/
def mEquiv : (mPres S).Group ≃* S.MGroup :=
  presentedGroupEquivOfEq (congrArg Subgroup.normalClosure (mk_image_mRels S))

@[simp] lemma mEquiv_mk (x : FreeGroup S.Gen) :
    mEquiv S (PresentedGroup.mk _ x) = PresentedGroup.mk S.rels x := rfl

theorem normalClosure_mΩRels (Ω : Set (FreeGroup Y)) :
    Subgroup.normalClosure (FreeGroup.mk '' mΩRels S Ω) =
      Subgroup.normalClosure (S.rels ∪ S.aHom '' Ω) := by
  apply normalClosure_eq_of_conj
  · rintro _ ⟨y, hy | ⟨x, hx, rfl⟩, rfl⟩
    · refine ⟨FreeGroup.mk y, Or.inl ?_, 1, by group⟩
      rw [← mk_image_mRels S]
      exact ⟨y, hy, rfl⟩
    · obtain ⟨c, hc⟩ := aHom_eq_conj_omegaWord S x
      refine ⟨S.aHom x, Or.inr ⟨x, hx, rfl⟩, c⁻¹, ?_⟩
      rw [hc]
      group
  · rintro y (hy | ⟨x, hx, rfl⟩)
    · rw [← mk_image_mRels S] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨FreeGroup.mk z, ⟨z, Or.inl hz, rfl⟩, 1, by group⟩
    · obtain ⟨c, hc⟩ := aHom_eq_conj_omegaWord S x
      exact ⟨_, ⟨omegaWord S x, Or.inr ⟨x, hx, rfl⟩, rfl⟩, c, hc⟩

/-- The group presented by `mΩPres S Ω` is `M_Ω(S)` (`SMachineEmulation.SMachine.MGroupΩ`). -/
def mΩEquiv (Ω : Set (FreeGroup Y)) : (mΩPres S Ω).Group ≃* S.MGroupΩ Ω :=
  presentedGroupEquivOfEq (normalClosure_mΩRels S Ω)

@[simp] lemma mΩEquiv_mk (Ω : Set (FreeGroup Y)) (x : FreeGroup S.Gen) :
    mΩEquiv S Ω (PresentedGroup.mk _ x) = PresentedGroup.mk (S.rels ∪ S.aHom '' Ω) x := rfl

end Presentations

section Hub

variable (S : RecSMachine Q Y R) [DecidableEq Y]

/-- The hub `W_ac = q_0 q_1 ⋯ q_N`, the accept configuration (whose tape words are empty), as a
word over the generators (W25 §7.1). -/
def hubWord : Word S.Gen := List.ofFn fun i => qLetter S.toSMachine (S.stop i) true

omit [DecidableEq Y] in
lemma isCyclicallyReduced_hubWord : FreeGroup.IsCyclicallyReduced (hubWord S) := by
  have hpos : ∀ x ∈ hubWord S, x.2 = true := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rfl
  refine ⟨isReduced_of_forall_snd hpos, ?_⟩
  intro a ha b hb _
  rw [hpos a (List.mem_of_getLast? ha), hpos b (List.mem_of_mem_head? hb)]

omit [DecidableEq Y] in
lemma mk_eq_prod (L : List (S.Gen × Bool)) :
    FreeGroup.mk L = (L.map fun p => FreeGroup.mk [p]).prod := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, ← ih, FreeGroup.mul_mk]
    rfl

omit [DecidableEq Y] in
lemma mk_hubWord : FreeGroup.mk (hubWord S) = S.hub := by
  have h1 : FreeGroup.mk (hubWord S) =
      (List.ofFn fun i => FreeGroup.mk [qLetter S.toSMachine (S.stop i) true]).prod := by
    rw [mk_eq_prod, hubWord, List.map_ofFn]
    rfl
  have h2 : S.hub =
      (List.ofFn fun i => FreeGroup.mk [qLetter S.toSMachine (S.stop i) true]).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    simp only [RecSMachine.hub, Word.toFreeGroup, RecSMachine.accConfig, Hardware.config,
      map_mul, map_list_prod, List.map_ofFn, map_one, one_mul]
    congr 1
  rw [h1, h2]

/-- The relators of `G(S)`: those of `M(S)` and the hub. -/
def gRels : Set (Word S.Gen) := mRels S.toSMachine ∪ {hubWord S}

/-- The canonical presentation of `G(S) = M(S)/⟨⟨W_ac⟩⟩` (W25 §7.1, W20 §6.1). -/
def gPres : Presentation S.Gen where
  rels := gRels S
  cyclicallyReduced := by
    rintro x (hx | rfl)
    · exact isCyclicallyReduced_of_mem_mRels _ hx
    · exact isCyclicallyReduced_hubWord S

theorem mk_image_gRels : FreeGroup.mk '' gRels S = S.rels ∪ {S.hub} := by
  rw [gRels, Set.image_union, mk_image_mRels, Set.image_singleton, mk_hubWord]

/-- The group presented by `gPres S` is `G(S)` (`SMachineEmulation.RecSMachine.GGroup`). -/
def gEquiv : (gPres S).Group ≃* S.GGroup :=
  presentedGroupEquivOfEq (congrArg Subgroup.normalClosure (mk_image_gRels S))

@[simp] lemma gEquiv_mk (x : FreeGroup S.Gen) :
    gEquiv S (PresentedGroup.mk _ x) = PresentedGroup.mk (S.rels ∪ {S.hub}) x := rfl

/-- The relators of `G_Ω(S)`: those of `M_Ω(S)` and the hub. -/
def gΩRels (Ω : Set (FreeGroup Y)) : Set (Word S.Gen) := mΩRels S.toSMachine Ω ∪ {hubWord S}

/-- The canonical presentation of `G_Ω(S) = G(S)/⟨⟨Ω⟩⟩` (W25 §7.1, W20 §6.1). -/
def gΩPres (Ω : Set (FreeGroup Y)) : Presentation S.Gen where
  rels := gΩRels S Ω
  cyclicallyReduced := by
    rintro x (hx | rfl)
    · exact isCyclicallyReduced_of_mem_mΩRels _ hx
    · exact isCyclicallyReduced_hubWord S

theorem normalClosure_gΩRels (Ω : Set (FreeGroup Y)) :
    Subgroup.normalClosure (FreeGroup.mk '' gΩRels S Ω) =
      Subgroup.normalClosure (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) := by
  rw [gΩRels, Set.image_union, Set.image_singleton, mk_hubWord, Subgroup.normalClosure_union,
    Subgroup.normalClosure_union (S.rels ∪ S.aHom '' Ω), normalClosure_mΩRels]

/-- The group presented by `gΩPres S Ω` is `G_Ω(S)` (`SMachineEmulation.RecSMachine.GGroupΩ`). -/
def gΩEquiv (Ω : Set (FreeGroup Y)) : (gΩPres S Ω).Group ≃* S.GGroupΩ Ω :=
  presentedGroupEquivOfEq (normalClosure_gΩRels S Ω)

@[simp] lemma gΩEquiv_mk (Ω : Set (FreeGroup Y)) (x : FreeGroup S.Gen) :
    gΩEquiv S Ω (PresentedGroup.mk _ x) =
      PresentedGroup.mk (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) x := rfl

end Hub

end SDiagram

end BurnsideDehn
