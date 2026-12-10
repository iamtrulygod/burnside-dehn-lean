/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Bands
import BurnsideDehn.Diagram.Dipole
import SMachineEmulation.SMachine.Spell

/-!
# A θ-band simulates one step of the S-machine

This file proves the band lemma behind Lemma 7.2 of W25 (F. Wagner, arXiv 2509.17841, §7.3), which
is Lemma 6.2 of W20 (F. Wagner, arXiv 2010.05381, §6.3): if `T` is a θ-band of a dipole-free diagram
over `M(S)` whose first and last cells are `(θ, q)`-cells, then the trimmed bottom label of `T` is a
`θ`-admissible word `W` and the trimmed top label of `T` is `W · θ`.

## Words of the S-machine as words over the generators of `M(S)`

An S-machine word `W = q₀^{ε₀} w₁ q₁^{ε₁} ⋯ w_s q_s^{ε_s}` is stored by its pieces
(`SMachineEmulation.Word`). `Spells S L W` says that the word `L` over the generators of `M(S)`
writes `W`: its state letters are `q₀^{ε₀}, …, q_s^{ε_s}` in this order and the `a`-letters between
two consecutive state letters are a (not necessarily reduced) word equal to `w_j` in `F(Y)`. This is
the sense of `Lab(tbot(T)) ≡ W` that the band lemma needs: the top of a θ-band of a reduced diagram
can carry a cancelling pair `a a⁻¹` (an `a`-letter of a `(θ, a)`-cell next to a letter of
`α_{i,θ}` or `ω_{i,θ}`), while the tape words of `W · θ` are elements of `F(Y)`. A written-out
admissible word spells itself (`spells_gSpell`), and a word spells at most one S-machine word
(`Spells.unique`).

## Main results

* `SDiagram.band_spells`: the band lemma for words. A word `L` in state letters and `a`-letters that
  is read along a band of the positive rule `ρ` (`BandChain`), is freely reduced and starts and
  ends with a state letter spells a `ρ`-admissible word `V`, and the word obtained by replacing each
  state letter as `ρ` does (`decoLetter`) spells `V · ρ` once its outer `a`-letters are trimmed.
* `Diagram.isDipole_of_mirror`: two distinct cells with the same relator and opposite orientations
  that share an edge, whose letter occurs once in the relator, form a dipole.
* `SDiagram.bandStep_t_cases`: the two sides of a cell of a θ-band.
* `SDiagram.IsTBand.exists_admits`: the band lemma (W20 Lemma 6.2) for a θ-band of a dipole-free
  diagram over a presentation with the relators of `M_Ω(S)`, for a cyclic S-machine.

## Conventions

`IsBand.botLabel` (the side through the darts of the cells, read from `e₀` to `e_m`) is the top of
the band in the sense of the papers, and `IsBand.topLabel` is its bottom: with the contour of a
diagram read along `Diagram.outside`, the bottom `q₁` of the standard factorization `e₀⁻¹ q₁ e_m q₂⁻¹`
of a band runs along the other side. Accordingly, the trimmed bottom and top of a θ-band are
`trimQ S hB.topLabel` and `trimQ S hB.botLabel`, and the rule of the band in the sense of the papers
is `θ^{-s}` when its `θ`-edges `y i` carry the letters `θ_i^s`: it is the letter of the dart
`edge (y i)`, read on the contour at the ends of a maximal band.

The S-machine has to be cyclic (`S.cyclic = true`, the setting of W25 §5.9 and §7): for a
non-cyclic machine the bottom of a θ-band can contain the subword `q_N q₀`, which is not admissible.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

/-! ### Lists -/

section Lists

variable {α : Type*}

/-- The part of a list from its first to its last element satisfying `p` (empty if there is
none). -/
def trimBy (p : α → Bool) (l : List α) : List α :=
  ((l.dropWhile fun a => !p a).reverse.dropWhile fun a => !p a).reverse

lemma map_trimBy {β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (trimBy (p ∘ f) l).map f = trimBy p (l.map f) := by
  have h1 : ∀ l : List α, (l.dropWhile fun a => !(p ∘ f) a).map f =
      (l.map f).dropWhile fun b => !p b := by
    intro l
    rw [List.dropWhile_map]
    rfl
  rw [trimBy, trimBy, List.map_reverse, h1, List.map_reverse, h1]

lemma dropWhile_eq_self_of_head? (p : α → Bool) {l : List α} (h : ∀ a ∈ l.head?, p a = false) :
    l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons a l => exact List.dropWhile_cons_of_neg (by simpa using h a rfl)

/-- Trimming `A ++ M ++ B` with no `p`-letters in `A` and `B` and with `M` starting and ending with
a `p`-letter gives `M`. -/
lemma trimBy_append {p : α → Bool} {A M B : List α} (hA : ∀ a ∈ A, p a = false)
    (hB : ∀ a ∈ B, p a = false) (hh : ∀ a ∈ M.head?, p a = true)
    (hl : ∀ a ∈ M.getLast?, p a = true) : trimBy p (A ++ M ++ B) = M := by
  have hA' : ∀ a ∈ A, (fun a => !p a) a = true := fun a ha => by simp [hA a ha]
  have hB' : ∀ a ∈ B.reverse, (fun a => !p a) a = true := fun a ha => by
    simp [hB a (List.mem_reverse.mp ha)]
  cases M with
  | nil =>
    simp only [trimBy, List.append_nil, List.dropWhile_append_of_pos hA']
    have : B.dropWhile (fun a => !p a) = [] := by
      rw [List.dropWhile_eq_nil_iff]
      intro a ha
      simp [hB a ha]
    rw [this]
    rfl
  | cons m M =>
    have h1 : (A ++ m :: M ++ B).dropWhile (fun a => !p a) = m :: M ++ B := by
      rw [List.append_assoc, List.dropWhile_append_of_pos hA']
      apply dropWhile_eq_self_of_head?
      intro a ha
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      subst ha
      simp [hh m rfl]
    have h2 : ((m :: M).reverse).dropWhile (fun a => !p a) = (m :: M).reverse := by
      apply dropWhile_eq_self_of_head?
      intro a ha
      rw [List.head?_reverse] at ha
      simp [hl a ha]
    simp only [trimBy, h1, List.reverse_append, List.dropWhile_append_of_pos hB', h2,
      List.reverse_reverse]

lemma trimBy_self {p : α → Bool} {M : List α} (hh : ∀ a ∈ M.head?, p a = true)
    (hl : ∀ a ∈ M.getLast?, p a = true) : trimBy p M = M := by
  simpa using trimBy_append (A := []) (B := []) (by simp) (by simp) hh hl

/-- Two rotations of a list that start with the same element `x`, which occurs at most once, are
equal. -/
lemma rotate_eq_of_head?_eq_of_not_duplicate {l : List α} {k k' : ℕ} {x : α}
    (hc : ¬ l.Duplicate x) (hk : (l.rotate k).head? = some x) (hk' : (l.rotate k').head? = some x) :
    l.rotate k = l.rotate k' := by
  have hl : 0 < l.length := by
    rcases l with _ | ⟨b, l⟩
    · simp at hk
    · simp
  rw [← List.rotate_mod] at hk hk'
  rw [← List.rotate_mod l k, ← List.rotate_mod l k']
  rw [List.head?_rotate (Nat.mod_lt _ hl)] at hk
  rw [List.head?_rotate (Nat.mod_lt _ hl)] at hk'
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hl)] at hk hk'
  have e1 := Option.some.inj hk
  have e2 := Option.some.inj hk'
  by_contra hne
  have hne' : k % l.length ≠ k' % l.length := fun h => hne (by rw [h])
  apply hc
  rw [List.duplicate_iff_exists_distinct_get]
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact ⟨⟨_, Nat.mod_lt _ hl⟩, ⟨_, Nat.mod_lt _ hl⟩, h, e1.symm, e2.symm⟩
  · exact ⟨⟨_, Nat.mod_lt _ hl⟩, ⟨_, Nat.mod_lt _ hl⟩, h, e2.symm, e1.symm⟩

end Lists

open OAI.HyperbolicObstruction.PictureSwitch in
/-- A face boundary read backwards is a boundary of the inverse permutation. -/
lemma isBoundary_reverse {D : Type*} [DecidableEq D] {f : Equiv.Perm D} {xs : List D}
    (h : IsBoundary f xs) : IsBoundary f⁻¹ xs.reverse := by
  refine ⟨List.nodup_reverse.mpr h.nodup, fun x hx => ?_⟩
  have hx' : x ∈ xs := List.mem_reverse.mp hx
  rw [List.formPerm_reverse]
  have hy : xs.formPerm⁻¹ x ∈ xs := by
    apply List.mem_of_formPerm_apply_mem
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hx'
  have he := h.turn _ hy
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at he
  rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_apply_eq, he]

/-! ### Dipoles from mirror cells -/

namespace Diagram

open OAI.HyperbolicObstruction.PictureSwitch

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-- Two distinct cells with the same relator and opposite orientations that share the edge of the
dart `d` form a dipole along `d`, provided the letter of `d` occurs at most once on the boundary
of its cell. -/
theorem isDipole_of_mirror {c₁ c₂ : D.Cell} {d : D.Dart} (hne : c₁ ≠ c₂)
    (hd : d ∈ D.cellDarts c₁) (hd' : D.pairing.edge d ∈ D.cellDarts c₂)
    (hrel : D.relator c₂ = D.relator c₁) (hinv : D.inverted c₂ = !D.inverted c₁)
    (hc : ¬ ((D.cellDarts c₁).map D.label).Duplicate (D.label d)) : D.IsDipole c₁ c₂ d := by
  classical
  set A := D.cellDarts c₁ with hA
  set B := D.cellDarts c₂ with hB
  have hLB : B.map D.label = FreeGroup.invRev (A.map D.label) := by
    rw [hA, hB, D.cellDarts_label c₂, D.cellDarts_label c₁, invRev_signedWord, hrel, hinv]
  have hlen : A.length = B.length := by
    have := congrArg List.length hLB
    simp only [List.length_map, FreeGroup.invRev_length] at this
    exact this.symm
  -- the face of `c₁` read from `d`
  obtain ⟨T, hT⟩ : ∃ T, A.rotate (A.idxOf d) = d :: T := by
    have hh : (A.rotate (A.idxOf d)).head? = some d := by
      rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hd), List.getElem?_idxOf hd]
    cases hr : A.rotate (A.idxOf d) with
    | nil => rw [hr] at hh; simp at hh
    | cons a T =>
      rw [hr] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨T, by rw [hh]⟩
  -- the face of `c₂` read backwards from `edge d`
  obtain ⟨U, hU⟩ : ∃ U, B.reverse.rotate (B.reverse.idxOf (D.pairing.edge d)) =
      D.pairing.edge d :: U := by
    have hd'' : D.pairing.edge d ∈ B.reverse := List.mem_reverse.mpr hd'
    have hh : (B.reverse.rotate (B.reverse.idxOf (D.pairing.edge d))).head? =
        some (D.pairing.edge d) := by
      rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hd''), List.getElem?_idxOf hd'']
    cases hr : B.reverse.rotate (B.reverse.idxOf (D.pairing.edge d)) with
    | nil => rw [hr] at hh; simp at hh
    | cons a U =>
      rw [hr] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨U, by rw [hh]⟩
  have hbA : IsBoundary D.pairing.face (d :: T) := by
    rw [← hT]; exact (D.cellDarts_isBoundary c₁).rotate _
  have hbB : IsBoundary D.pairing.face⁻¹ (D.pairing.edge d :: U) := by
    rw [← hU]; exact (isBoundary_reverse (D.cellDarts_isBoundary c₂)).rotate _
  have hTU : T.length = U.length := by
    have h1 := congrArg List.length hT
    have h2 := congrArg List.length hU
    simp only [List.length_rotate, List.length_reverse, List.length_cons] at h1 h2
    omega
  -- the labels: both rotations of the inverted letters of `A` start with `(label d)⁻¹`
  have hmir : (D.pairing.edge d :: U).map D.label =
      ((d :: T).map D.label).map invLetter := by
    have e1 : (D.pairing.edge d :: U).map D.label =
        ((A.map D.label).map invLetter).rotate (B.reverse.idxOf (D.pairing.edge d)) := by
      rw [← hU, List.map_rotate, List.map_reverse, hLB]
      simp only [FreeGroup.invRev, List.reverse_reverse]
      rfl
    have e2 : ((d :: T).map D.label).map invLetter =
        ((A.map D.label).map invLetter).rotate (A.idxOf d) := by
      rw [← hT, List.map_rotate, List.map_rotate]
    rw [e1, e2]
    apply rotate_eq_of_head?_eq_of_not_duplicate (x := invLetter (D.label d))
    · rw [List.duplicate_iff_two_le_count, List.count_map_of_injective _ invLetter
        (fun a b h => by simpa using congrArg invLetter h)]
      rwa [List.duplicate_iff_two_le_count] at hc
    · rw [← e1]; simp [D.paired]
    · rw [← e2]; simp
  refine ⟨hne, hd, hd', hlen, fun i => ?_⟩
  have h1 := isBoundary_pow_apply_getElem hbA 0 (by simp) i
  have h2 := isBoundary_pow_apply_getElem hbB 0 (by simp) i
  simp only [List.getElem_cons_zero, Nat.zero_add, List.length_cons] at h1 h2
  rw [h1, h2]
  have hi : i % (T.length + 1) < T.length + 1 := Nat.mod_lt _ (by omega)
  have hi' : i % (U.length + 1) < U.length + 1 := Nat.mod_lt _ (by omega)
  have := List.getElem_of_eq hmir (i := i % (U.length + 1)) (by simpa using hi')
  simp only [List.getElem_map] at this
  rw [this]
  congr 2
  simp [hTU]

end Diagram

/-! ### S-machine words written over the generators of `M(S)` -/

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Spelling

variable (S : SMachine Q Y R)

/-- A signed state letter `q^ε` as a letter of the generators of `M(S)`. -/
def stLetter (l : Q × Bool) : S.Gen × Bool := qLetter S l.1 l.2

lemma stLetter_injective : Function.Injective (stLetter S) := by
  intro l l' h
  simp only [stLetter, qLetter, Prod.mk.injEq, Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

lemma isQ_aWordOf {L : List (Y × Bool)} {p : S.Gen × Bool} (hp : p ∈ aWordOf S L) :
    isQ S p.1 = false := noneOf_aWordOf_q S L p hp

/-- The S-machine word `q^ε` with one state letter. -/
def singleWord (l : Q × Bool) : SMachineEmulation.Word Q Y := ⟨0, fun _ => l, Fin.elim0⟩

/-- The S-machine word `q^ε x W`. -/
def consWord (l : Q × Bool) (x : FreeGroup Y) (W : SMachineEmulation.Word Q Y) :
    SMachineEmulation.Word Q Y :=
  ⟨W.s + 1, Fin.cons l W.l, Fin.cons x W.w⟩

variable {S}

@[simp] lemma consWord_l_zero (l : Q × Bool) (x : FreeGroup Y) (W : SMachineEmulation.Word Q Y) :
    (consWord l x W).l 0 = l := rfl

lemma consWord_l_last (l : Q × Bool) (x : FreeGroup Y) (W : SMachineEmulation.Word Q Y) :
    (consWord l x W).l (Fin.last (consWord l x W).s) = W.l (Fin.last W.s) := by
  show (Fin.cons l W.l : Fin (W.s + 2) → Q × Bool) (Fin.last (W.s + 1)) = _
  rw [← Fin.succ_last, Fin.cons_succ]

variable (S)

/-- `Spells S L W`: the word `L` over the generators of `M(S)` writes the S-machine word `W`: the
state letters of `L` are those of `W`, and the `a`-letters between two of them form a word equal
to the corresponding tape word of `W` in `F(Y)`. -/
inductive Spells : Word S.Gen → SMachineEmulation.Word Q Y → Prop
  | single (l : Q × Bool) : Spells [stLetter S l] (singleWord l)
  | cons (l : Q × Bool) (u : List (Y × Bool)) {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} :
      Spells L W → Spells (stLetter S l :: (aWordOf S u ++ L)) (consWord l (FreeGroup.mk u) W)

variable {S}

lemma Spells.head? {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    L.head? = some (stLetter S (W.l 0)) := by
  cases h <;> rfl

lemma Spells.ne_nil {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    L ≠ [] := by
  intro e
  have := h.head?
  rw [e] at this
  simp at this

lemma Spells.getLast? {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    L.getLast? = some (stLetter S (W.l (Fin.last W.s))) := by
  induction h with
  | single l => rfl
  | cons l u h ih =>
    rw [consWord_l_last, ← ih, ← List.cons_append, List.getLast?_append_of_ne_nil _ h.ne_nil]

lemma Spells.isQ_head? {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    ∀ p ∈ L.head?, isQ S p.1 = true := by
  intro p hp
  rw [h.head?, Option.mem_def, Option.some.injEq] at hp
  rw [← hp]
  rfl

lemma Spells.isQ_getLast? {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    ∀ p ∈ L.getLast?, isQ S p.1 = true := by
  intro p hp
  rw [h.getLast?, Option.mem_def, Option.some.injEq] at hp
  rw [← hp]
  rfl

lemma aWordOf_append_inj {u u' : List (Y × Bool)} {L L' : Word S.Gen}
    (hL : ∀ p ∈ L.head?, isQ S p.1 = true) (hL' : ∀ p ∈ L'.head?, isQ S p.1 = true)
    (h : aWordOf S u ++ L = aWordOf S u' ++ L') : u = u' ∧ L = L' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, by simpa [aWordOf] using h⟩
    | cons b u' =>
      exfalso
      simp only [aWordOf, List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      have := hL (Sum.inr (Sum.inl b.1), b.2) (by rw [h]; rfl)
      simp [isQ] at this
  | cons a u ih =>
    cases u' with
    | nil =>
      exfalso
      simp only [aWordOf, List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      have := hL' (Sum.inr (Sum.inl a.1), a.2) (by rw [← h]; rfl)
      simp [isQ] at this
    | cons b u' =>
      simp only [aWordOf, List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        Sum.inr.injEq, Sum.inl.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h3
      exact ⟨by rw [Prod.ext h1 h2], rfl⟩

/-- A word spells at most one S-machine word. -/
theorem Spells.unique {L : Word S.Gen} {W W' : SMachineEmulation.Word Q Y} (h : Spells S L W)
    (h' : Spells S L W') : W = W' := by
  induction h generalizing W' with
  | single l =>
    generalize hx : [stLetter S l] = L₀ at h'
    cases h' with
    | single l' =>
      simp only [List.cons.injEq, and_true] at hx
      rw [stLetter_injective S hx]
    | cons l' u' h'' =>
      simp only [List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at hx
      exact absurd hx.2.2 h''.ne_nil
  | @cons l u L W h ih =>
    generalize hx : stLetter S l :: (aWordOf S u ++ L) = L₀ at h'
    cases h' with
    | single l' =>
      simp only [List.cons.injEq, List.append_eq_nil_iff] at hx
      exact absurd hx.2.2 h.ne_nil
    | cons l' u' h'' =>
      simp only [List.cons.injEq] at hx
      obtain ⟨hl, hx⟩ := hx
      obtain ⟨rfl, rfl⟩ := aWordOf_append_inj h.isQ_head? h''.isQ_head? hx
      rw [stLetter_injective S hl, ih h'']

variable (S)

/-- A letter of `Q ∪ Y` as a letter of the generators of `M(S)`. -/
def gLetter : (Q ⊕ Y) × Bool → S.Gen × Bool
  | (Sum.inl q, b) => (Sum.inl q, b)
  | (Sum.inr a, b) => (Sum.inr (Sum.inl a), b)

variable [DecidableEq Y]

/-- An S-machine word written out over the generators of `M(S)`, each tape word in reduced
form. -/
def gSpell (W : SMachineEmulation.Word Q Y) : Word S.Gen := W.spell.map (gLetter S)

lemma length_gSpell (W : SMachineEmulation.Word Q Y) : (gSpell S W).length = W.len := by
  rw [gSpell, List.length_map, Word.length_spell]

/-- Every S-machine word spells itself. -/
theorem spells_gSpell (W : SMachineEmulation.Word Q Y) : Spells S (gSpell S W) W := by
  obtain ⟨s, l, w⟩ := W
  induction s with
  | zero =>
    have e : (⟨0, l, w⟩ : SMachineEmulation.Word Q Y) = singleWord (l 0) := by
      simp only [singleWord, SMachineEmulation.Word.mk.injEq, heq_eq_eq, true_and]
      exact ⟨funext fun i => by rw [Fin.fin_one_eq_zero i], funext fun i => i.elim0⟩
    have e' : gSpell S (singleWord (l 0)) = [stLetter S (l 0)] := by
      simp only [gSpell, singleWord, Word.spell_zero]
      rfl
    rw [e, e']
    exact Spells.single (l 0)
  | succ s ih =>
    have e : (⟨s + 1, l, w⟩ : SMachineEmulation.Word Q Y) =
        consWord (l 0) (FreeGroup.mk (w 0).toWord) (Word.tail s l w) := by
      rw [FreeGroup.mk_toWord]
      simp only [consWord, Word.tail, SMachineEmulation.Word.mk.injEq, heq_eq_eq, true_and]
      exact ⟨(Fin.cons_self_tail l).symm, (Fin.cons_self_tail w).symm⟩
    have h := Spells.cons (S := S) (l 0) (w 0).toWord (ih (fun j => l j.succ) (fun j => w j.succ))
    have e2 : gSpell S ⟨s + 1, l, w⟩ = stLetter S (l 0) ::
        (aWordOf S (w 0).toWord ++ gSpell S (Word.tail s l w)) := by
      rw [gSpell, Word.spell_succ]
      simp only [List.map_cons, List.map_append, gSpell, Word.tapeLetters, List.map_map]
      rfl
    rw [e2, e]
    exact h

end Spelling

/-! ### Admissibility of `q^ε x W` -/

section Cons

variable {H : Hardware Q Y}

lemma admissible_singleWord (l : Q × Bool) : H.Admissible (singleWord l) := fun j => j.elim0

lemma admissible_consWord {l : Q × Bool} {x : FreeGroup Y} {W : SMachineEmulation.Word Q Y}
    (hs : H.IsSector l x (W.l 0)) (hW : H.Admissible W) : H.Admissible (consWord l x W) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hs
  · have := hW j
    show H.IsSector ((Fin.cons l W.l : Fin (W.s + 2) → Q × Bool) j.succ.castSucc)
      ((Fin.cons x W.w : Fin (W.s + 1) → FreeGroup Y) j.succ)
      ((Fin.cons l W.l : Fin (W.s + 2) → Q × Bool) j.succ.succ)
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    exact this

lemma admits_singleWord {ρ : Rule H} {l : Q × Bool} (hl : l.1 = ρ.src (H.part l.1)) :
    ρ.Admits (singleWord l) :=
  ⟨admissible_singleWord l, fun _ => hl, fun j => j.elim0⟩

lemma admits_consWord {ρ : Rule H} {l : Q × Bool} {x : FreeGroup Y}
    {W : SMachineEmulation.Word Q Y} (hs : H.IsSector l x (W.l 0))
    (hl : l.1 = ρ.src (H.part l.1)) (hx : x ∈ wordsOver ρ.dom) (hW : ρ.Admits W) :
    ρ.Admits (consWord l x W) := by
  refine ⟨admissible_consWord hs hW.1, fun j => ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact hl
    · exact hW.2.1 j
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact hx
    · exact hW.2.2 j

lemma apply_singleWord (ρ : Rule H) (l : Q × Bool) :
    ρ.apply (singleWord l) = singleWord (ρ.move l) := by
  simp only [Rule.apply, singleWord, SMachineEmulation.Word.mk.injEq, heq_eq_eq, true_and]
  exact funext fun j => j.elim0

lemma apply_consWord (ρ : Rule H) (l : Q × Bool) (x : FreeGroup Y)
    (W : SMachineEmulation.Word Q Y) :
    ρ.apply (consWord l x W) =
      consWord (ρ.move l) (ρ.after l * x * ρ.before (W.l 0)) (ρ.apply W) := by
  simp only [Rule.apply, consWord, SMachineEmulation.Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · refine Fin.cases rfl (fun j => ?_) j
    rw [Fin.cons_succ, Fin.cons_succ]
  · refine Fin.cases rfl (fun j => ?_) j
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]

lemma mk_mem_wordsOver {T : Set Y} {u : List (Y × Bool)} (hu : ∀ p ∈ u, p.1 ∈ T) :
    FreeGroup.mk u ∈ wordsOver T := by
  induction u with
  | nil => exact one_mem _
  | cons p u ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk]
    refine mul_mem ?_ (ih fun q hq => hu q (List.mem_cons_of_mem _ hq))
    have hp := of_mem_wordsOver (hu p List.mem_cons_self)
    obtain ⟨a, _ | _⟩ := p
    · rw [show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ from rfl]
      exact inv_mem hp
    · exact hp

end Cons

/-! ### The band lemma for words -/

section BandWords

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- The plain side of a cell of a band of the positive rule `ρ`, entered through a `θ`-edge of
index `i` and left through one of index `j`: a letter `a^{±1}` with `a ∈ Y(ρ) ∩ Y_i` and `j = i`
(a `(θ, a)`-cell), or a letter `q^ε` with `q ∈ Q(ρ)` in part `k`, and `(i, j) = (k, k + 1)` if
`ε = 1`, `(k + 1, k)` if `ε = -1` (a `(θ, q)`-cell). -/
def BandLetter (ρ : Rule S.toHardware) (x : S.Gen × Bool) (i j : Fin (S.N + 1)) : Prop :=
  (∃ a b, x = aLetter S a b ∧ a ∈ ρ.dom ∧ S.sec a = i ∧ j = i) ∨
  (∃ q ε, x = qLetter S q ε ∧ q = ρ.src (S.part q) ∧
    i = (if ε then S.part q else S.part q + 1) ∧ j = (if ε then S.part q + 1 else S.part q))

/-- The other side of the cell with plain side `x`: `ω_k q' α_{k+1}` for `q ∈ Q_k`, its inverse for
`q⁻¹`, and `x` itself for an `a`-letter. -/
def decoLetter (ρ : Rule S.toHardware) : S.Gen × Bool → Word S.Gen
  | (Sum.inl q, ε) =>
    aWord S (ρ.before (q, ε)) ++ stLetter S (ρ.move (q, ε)) :: aWord S (ρ.after (q, ε))
  | x => [x]

/-- The word `L` is read along the plain side of a band of `ρ` entered through a `θ`-edge of
index `i`. -/
def BandChain (ρ : Rule S.toHardware) : Fin (S.N + 1) → Word S.Gen → Prop
  | _, [] => True
  | i, x :: L => ∃ j, BandLetter S ρ x i j ∧ BandChain ρ j L

variable {S}

lemma decoLetter_aLetter (ρ : Rule S.toHardware) (a : Y) (b : Bool) :
    decoLetter S ρ (aLetter S a b) = [aLetter S a b] := rfl

lemma bandChain_aLetters {ρ : Rule S.toHardware} {i : Fin (S.N + 1)} :
    ∀ (A L : Word S.Gen), (∀ p ∈ A, isQ S p.1 = false) → BandChain S ρ i (A ++ L) →
      ∃ u : List (Y × Bool), A = aWordOf S u ∧ (∀ p ∈ u, p.1 ∈ ρ.dom ∧ S.sec p.1 = i) ∧
        BandChain S ρ i L ∧ A.flatMap (decoLetter S ρ) = A
  | [], L, _, h => ⟨[], rfl, by simp, h, rfl⟩
  | x :: A, L, hA, h => by
    obtain ⟨j, hx, h⟩ := h
    rcases hx with ⟨a, b, rfl, ha, hs, rfl⟩ | ⟨q, ε, rfl, -⟩
    · obtain ⟨u, rfl, hu, hL, hd⟩ :=
        bandChain_aLetters A L (fun p hp => hA p (List.mem_cons_of_mem _ hp)) h
      refine ⟨(a, b) :: u, rfl, ?_, hL, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨ha, hs⟩
        · exact hu p hp
      · rw [List.flatMap_cons, hd, decoLetter_aLetter]
        rfl
    · exact absurd (hA _ List.mem_cons_self) (by simp [qLetter, isQ])

omit [DecidableEq Y] in
lemma isReduced_of_aWordOf {u : List (Y × Bool)} (h : FreeGroup.IsReduced (aWordOf S u)) :
    FreeGroup.IsReduced u := by
  unfold FreeGroup.IsReduced at h ⊢
  rw [aWordOf, List.isChain_map] at h
  refine h.imp fun a b hab e => hab ?_
  simp [e]

lemma mk_ne_one_of_isReduced {u : List (Y × Bool)} (h : FreeGroup.IsReduced u) (hu : u ≠ []) :
    FreeGroup.mk u ≠ 1 := by
  intro e
  have := congrArg FreeGroup.toWord e
  rw [FreeGroup.toWord_mk, h.reduce_eq, FreeGroup.toWord_one] at this
  exact hu this

omit [DecidableEq Y] in
lemma exists_split_q (L : Word S.Gen) :
    ∃ A L', L = A ++ L' ∧ (∀ p ∈ A, isQ S p.1 = false) ∧ (∀ p ∈ L'.head?, isQ S p.1 = true) := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons z L ih =>
    cases hz : isQ S z.1
    · obtain ⟨A, L', rfl, hA, hL⟩ := ih
      refine ⟨z :: A, L', rfl, fun p hp => ?_, hL⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hz
      · exact hA p hp
    · refine ⟨[], z :: L, rfl, by simp, fun p hp => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      rw [← hp]
      exact hz

/-- **The band lemma for words** (W20 Lemma 6.2, the computation in its proof). Let `L` be a freely
reduced word read along the plain side of a band of the positive rule `ρ` of a cyclic S-machine,
starting and ending with a state letter. Then `L` spells a `ρ`-admissible word `V`, and replacing
each letter of `L` by its other side gives `β M γ` with `β`, `γ` words in `a`-letters and `M`
spelling `V · ρ`. -/
theorem band_spells (hcyc : S.cyclic = true) (ρ : Rule S.toHardware) :
    ∀ (n : ℕ) (L : Word S.Gen) (i : Fin (S.N + 1)), L.length ≤ n → BandChain S ρ i L →
      FreeGroup.IsReduced L → (∀ p ∈ L.head?, isQ S p.1 = true) →
      (∀ p ∈ L.getLast?, isQ S p.1 = true) → L ≠ [] →
      ∃ V M, Spells S L V ∧ ρ.Admits V ∧ Spells S M (ρ.apply V) ∧
        L.flatMap (decoLetter S ρ) = aWord S (ρ.before (V.l 0)) ++ M ++
          aWord S (ρ.after (V.l (Fin.last V.s))) := by
  intro n
  induction n with
  | zero =>
    intro L i hn _ _ _ _ hne
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | succ n ih =>
  intro L i hn hc hred hh hl hne
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨j₀, hx, hc'⟩ := hc
  have hxq : isQ S x.1 = true := hh x rfl
  rcases hx with ⟨a, b, rfl, -⟩ | ⟨q, ε, rfl, hq, hi, hj⟩
  · simp [aLetter, isQ] at hxq
  obtain ⟨A, L'', rfl, hAq, hL''q⟩ := exists_split_q (S := S) L'
  obtain ⟨u, hAu, hu, hc'', hAd⟩ := bandChain_aLetters A L'' hAq hc'
  subst hAu
  have hus : FreeGroup.mk u ∈ wordsOver (S.Ys j₀) := mk_mem_wordsOver fun p hp => (hu p hp).2
  have hud : FreeGroup.mk u ∈ wordsOver ρ.dom := mk_mem_wordsOver fun p hp => (hu p hp).1
  cases L'' with
  | nil =>
    -- a single state letter
    have hA : u = [] := by
      by_contra hA0
      have hA' : aWordOf S u ≠ [] := by simpa [aWordOf] using hA0
      obtain ⟨p, hp⟩ : ∃ p, (aWordOf S u).getLast? = some p :=
        Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hA')
      have h1 : p ∈ (qLetter S q ε :: (aWordOf S u ++ [])).getLast? := by
        rw [List.append_nil, ← List.singleton_append, List.getLast?_append_of_ne_nil _ hA', hp]
        rfl
      have h2 := hl p h1
      rw [hAq p (FreeGroupWords.mem_getLast?_mem (by rw [hp]; rfl))] at h2
      exact absurd h2 (by simp)
    subst hA
    refine ⟨singleWord (q, ε), [stLetter S (ρ.move (q, ε))], Spells.single (q, ε),
      admits_singleWord hq, ?_, ?_⟩
    · rw [apply_singleWord]; exact Spells.single _
    · simp only [aWordOf, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [List.append_assoc, List.singleton_append]
      rfl
  | cons y L''' =>
    have hyq : isQ S y.1 = true := hL''q y rfl
    have hlen : (y :: L''').length ≤ n := by
      simp only [List.length_cons, List.length_append] at hn ⊢
      omega
    have hred'' : FreeGroup.IsReduced (y :: L''') :=
      hred.infix ⟨qLetter S q ε :: aWordOf S u, [], by simp⟩
    have hlast : ∀ p ∈ (y :: L''').getLast?, isQ S p.1 = true := by
      intro p hp
      apply hl p
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hp
    obtain ⟨V', M', hV', hA', hM', hd'⟩ :=
      ih (y :: L''') j₀ hlen hc'' hred'' hL''q hlast (List.cons_ne_nil _ _)
    -- the first state letter of `V'`
    have hy0 := hV'.head?
    simp only [List.head?_cons, Option.some.injEq] at hy0
    obtain ⟨j₁, hy, -⟩ := hc''
    rcases hy with ⟨a, b, rfl, -⟩ | ⟨q₁, ε₁, rfl, hq₁, hi₁, -⟩
    · simp [aLetter, isQ] at hyq
    have hV0 : V'.l 0 = (q₁, ε₁) :=
      (stLetter_injective S (show stLetter S (q₁, ε₁) = stLetter S (V'.l 0) from hy0)).symm
    -- the sector `q^ε u q₁^{ε₁}`
    have hsec : S.IsSector (q, ε) (FreeGroup.mk u) (q₁, ε₁) := by
      have hr : ∀ k, S.HasRight k := fun _ => Or.inl hcyc
      have hlft : ∀ k, S.HasLeft k := fun _ => Or.inl hcyc
      have hne1 : q = q₁ → ε ≠ ε₁ → FreeGroup.mk u ≠ 1 := by
        intro hqq hεε
        apply mk_ne_one_of_isReduced
        · apply isReduced_of_aWordOf
          exact hred.infix ⟨[qLetter S q ε], qLetter S q₁ ε₁ :: L''', by simp⟩
        · rintro rfl
          simp only [aWordOf, List.map_nil, List.nil_append, FreeGroup.isReduced_cons_cons]
            at hred
          exact hεε (hred.1 (by simp [qLetter, hqq]))
      cases ε <;> cases ε₁
      · -- q⁻¹ u q₁⁻¹
        simp only [Bool.false_eq_true, ↓reduceIte] at hj hi₁
        exact Hardware.IsSector.neg (hi₁ ▸ hj).symm (hr _) (by rw [← hj]; exact hus)
      · -- q⁻¹ u q₁
        simp only [Bool.false_eq_true, ↓reduceIte] at hj hi₁
        have hp : S.part q = S.part q₁ := hj.symm.trans hi₁
        have hqq : q = q₁ := by rw [hq, hq₁, hp]
        subst hqq
        exact Hardware.IsSector.left (hne1 rfl (by simp)) (hlft _) (by rw [← hj]; exact hus)
      · -- q u q₁⁻¹
        simp only [Bool.false_eq_true, ↓reduceIte] at hj hi₁
        have hp : S.part q = S.part q₁ := add_right_cancel (hj.symm.trans hi₁)
        have hqq : q = q₁ := by rw [hq, hq₁, hp]
        subst hqq
        exact Hardware.IsSector.right (hne1 rfl (by simp)) (hr _) (by rw [← hj]; exact hus)
      · -- q u q₁
        simp only [↓reduceIte] at hj hi₁
        exact Hardware.IsSector.pos (hi₁.symm.trans hj) (hr _) (by rw [← hi₁]; exact hus)
    rw [← hV0] at hsec
    refine ⟨consWord (q, ε) (FreeGroup.mk u) V',
      stLetter S (ρ.move (q, ε)) :: (aWordOf S ((ρ.after (q, ε)).toWord ++ u ++
        (ρ.before (V'.l 0)).toWord) ++ M'), ?_, admits_consWord hsec hq hud hA', ?_, ?_⟩
    · exact Spells.cons (q, ε) u hV'
    · rw [apply_consWord]
      have h := Spells.cons (S := S) (ρ.move (q, ε))
        ((ρ.after (q, ε)).toWord ++ u ++ (ρ.before (V'.l 0)).toWord) hM'
      convert h using 2
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    · rw [List.flatMap_cons, List.flatMap_append, hAd, hd', consWord_l_last, consWord_l_zero]
      simp only [decoLetter, qLetter, aWord, aWordOf_append, List.append_assoc, List.cons_append]

end BandWords

/-! ### Trimming -/

section Trim

variable (S : SMachine Q Y R)

/-- The part of a word from its first to its last state letter. -/
def trimQ (L : Word S.Gen) : Word S.Gen := trimBy (fun p => isQ S p.1) L

variable {S}

lemma trimQ_eq_of_spells {A M B : Word S.Gen} {W : SMachineEmulation.Word Q Y}
    (hA : ∀ p ∈ A, isQ S p.1 = false) (hB : ∀ p ∈ B, isQ S p.1 = false) (hM : Spells S M W) :
    trimQ S (A ++ M ++ B) = M :=
  trimBy_append hA hB hM.isQ_head? hM.isQ_getLast?

lemma trimQ_of_spells {M : Word S.Gen} {W : SMachineEmulation.Word Q Y} (hM : Spells S M W) :
    trimQ S M = M :=
  trimBy_self hM.isQ_head? hM.isQ_getLast?

end Trim

/-! ### The two sides of a cell of a θ-band -/

section Cells

lemma tLetter_eq_tLetter (S : SMachine Q Y R) {r r' : R} {i i' : Fin (S.N + 1)} {b b' : Bool} :
    tLetter S r i b = tLetter S r' i' b' ↔ (r = r' ∧ i = i') ∧ b = b' := by
  simp [tLetter]

variable {S : SMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
  {w : Word S.Gen} {D : Diagram P w}

omit [DecidableEq Y] in
lemma split_of_eq {c : D.Cell} {F : Word S.Gen}
    (hF : signedWord (D.relator c) (!D.inverted c) = F) {z₁ z₂ : S.Gen × Bool} {P₁ P₂ : Word S.Gen}
    (hs : Split (isT S) F z₁ P₁ z₂ P₂) :
    Split (isT S) (signedWord (D.relator c) (!D.inverted c)) z₁ P₁ z₂ P₂ := hF ▸ hs

lemma invRev_aWord_q (x z : FreeGroup Y) (q : Q) (b : Bool) :
    FreeGroup.invRev (aWord S x ++ qLetter S q b :: aWord S z) =
      aWord S z⁻¹ ++ qLetter S q (!b) :: aWord S x⁻¹ := by
  rw [aWord_inv, aWord_inv, FreeGroup.invRev_append, FreeGroup.invRev_cons, List.append_assoc]
  rfl

lemma decoLetter_src (r : R) (k : Fin (S.N + 1)) (ε : Bool) :
    decoLetter S (S.rule r) (qLetter S ((S.rule r).src k) ε) =
      if ε then aWord S ((S.rule r).ω k) ++ qLetter S ((S.rule r).tgt k) true ::
        aWord S ((S.rule r).α (k + 1))
      else aWord S ((S.rule r).α (k + 1))⁻¹ ++ qLetter S ((S.rule r).tgt k) false ::
        aWord S ((S.rule r).ω k)⁻¹ := by
  cases ε <;>
    simp [decoLetter, qLetter, stLetter, Rule.before, Rule.after, Rule.move, (S.rule r).part_src]

omit [DecidableEq Y] in
lemma bandLetter_src (r : R) (k : Fin (S.N + 1)) (ε : Bool) :
    BandLetter S (S.rule r) (qLetter S ((S.rule r).src k) ε) (if ε then k else k + 1)
      (if ε then k + 1 else k) :=
  Or.inr ⟨_, ε, rfl, by rw [(S.rule r).part_src], by rw [(S.rule r).part_src],
    by rw [(S.rule r).part_src]⟩

/-- **The two sides of a cell of a θ-band.** Let a θ-band of the rule `r` enter the cell `c` through
`edge y`, where `y` carries `θ_i^s`, and leave it through `y'`, which carries `θ_j^s`. Then the cell
has a plain side, which carries one letter `x` (a state letter or an `a`-letter, `BandLetter`), and
the other side carries `decoLetter x`; the plain side is the bottom arc (from `edge y` to `y'`) if
`s = 1` and the inverse of the top arc if `s = -1`. The letter `x` also gives the relator and the
orientation of the cell. -/
theorem bandStep_t_cases (hP : P.rels ⊆ mΩRels S Ω) {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep (tLetters S) c y y') {r : R} {i j : Fin (S.N + 1)} {s : Bool}
    (hy : D.label y = tLetter S r i s) (hy' : D.label y' = tLetter S r j s) :
    ∃ x, BandLetter S (S.rule r) x i j ∧
      (s = true → (arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = [x] ∧
        FreeGroup.invRev ((arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label) =
          decoLetter S (S.rule r) x) ∧
      (s = false →
        FreeGroup.invRev ((arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label) = [x] ∧
        (arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = decoLetter S (S.rule r) x) ∧
      ((∃ q ε, x = qLetter S q ε ∧ D.relator c = thetaQWord S r (S.part q) ∧
          D.inverted c = !(xor ε s)) ∨
        (∃ a b, x = aLetter S a b ∧ D.relator c = thetaAWord S r i a ∧
          D.inverted c = xor b s)) := by
  have hs' : D.BandStep {x | isT S x = true} c y y' := h
  have hey : D.label (D.pairing.edge y) = tLetter S r i (!s) := by rw [D.paired, hy]; rfl
  rcases isTQCell_or_isTACell_of_isZDart_t hP h.mem' h.isZ' with
    ⟨r', k, hrel⟩ | ⟨r', k, a, ⟨had, hak⟩, hrel⟩
  · -- a `(θ, q)`-cell
    cases hinv : D.inverted c
    · have hsp := split_of_eq (by rw [hinv, hrel]; rfl) ((split_thetaQWord_t S r' k).invRev)
      rcases hs'.split_cases hsp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_false, Bool.not_true,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨qLetter S ((S.rule r).src k) true, bandLetter_src r k true,
          fun h => by simp at h, fun _ => ⟨?_, ?_⟩,
          Or.inl ⟨_, true, rfl, by rw [hrel, (S.rule r).part_src], rfl⟩⟩
        · rw [h4, FreeGroup.invRev_invRev]
        · rw [h2, decoLetter_src, invRev_aWord_q]
          simp
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_false, Bool.not_true,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨qLetter S ((S.rule r).src k) false, bandLetter_src r k false,
          fun _ => ⟨?_, ?_⟩, fun h => by simp at h,
          Or.inl ⟨_, false, rfl, by rw [hrel, (S.rule r).part_src], rfl⟩⟩
        · rw [h2]; rfl
        · rw [h4, FreeGroup.invRev_invRev, decoLetter_src]
          simp
    · have hsp := split_of_eq (by rw [hinv, hrel]; rfl) (split_thetaQWord_t S r' k)
      rcases hs'.split_cases hsp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_true,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨qLetter S ((S.rule r).src k) false, bandLetter_src r k false,
          fun h => by simp at h, fun _ => ⟨?_, ?_⟩,
          Or.inl ⟨_, false, rfl, by rw [hrel, (S.rule r).part_src], rfl⟩⟩
        · rw [h4]; rfl
        · rw [h2, decoLetter_src]
          simp
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_false,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨qLetter S ((S.rule r).src k) true, bandLetter_src r k true,
          fun _ => ⟨?_, ?_⟩, fun h => by simp at h,
          Or.inl ⟨_, true, rfl, by rw [hrel, (S.rule r).part_src], rfl⟩⟩
        · rw [h2]
        · rw [h4, invRev_aWord_q, decoLetter_src]
          simp
  · -- a `(θ, a)`-cell
    cases hinv : D.inverted c
    · have hsp := split_of_eq (by rw [hinv, hrel]; rfl) ((split_thetaAWord_t S r' k a).invRev)
      rcases hs'.split_cases hsp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_false, Bool.not_true,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨aLetter S a false, Or.inl ⟨a, false, rfl, had, hak, rfl⟩,
          fun h => by simp at h, fun _ => ⟨?_, ?_⟩, Or.inr ⟨a, false, rfl, hrel, rfl⟩⟩
        · rw [h4, FreeGroup.invRev_invRev]
        · rw [h2]; rfl
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_false, Bool.not_true,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨aLetter S a true, Or.inl ⟨a, true, rfl, had, hak, rfl⟩,
          fun _ => ⟨?_, ?_⟩, fun h => by simp at h, Or.inr ⟨a, true, rfl, hrel, rfl⟩⟩
        · rw [h2]; rfl
        · rw [h4, FreeGroup.invRev_invRev]; rfl
    · have hsp := split_of_eq (by rw [hinv, hrel]; rfl) (split_thetaAWord_t S r' k a)
      rcases hs'.split_cases hsp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_true,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨aLetter S a true, Or.inl ⟨a, true, rfl, had, hak, rfl⟩,
          fun h => by simp at h, fun _ => ⟨?_, ?_⟩, Or.inr ⟨a, true, rfl, hrel, rfl⟩⟩
        · rw [h4]; rfl
        · rw [h2]; rfl
      · rw [hey] at h1; rw [hy'] at h3
        simp only [tLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_false,
          Bool.not_eq_eq_eq_not] at h1 h3
        obtain ⟨⟨hr, hi⟩, hs⟩ := h1
        obtain ⟨⟨-, hj⟩, -⟩ := h3
        subst r' i j s
        refine ⟨aLetter S a false, Or.inl ⟨a, false, rfl, had, hak, rfl⟩,
          fun _ => ⟨?_, ?_⟩, fun h => by simp at h, Or.inr ⟨a, false, rfl, hrel, rfl⟩⟩
        · rw [h2]
        · rw [h4]; rfl

end Cells

/-! ### The band lemma -/

section BandLemma

lemma flatten_ofFn_singleton {α : Type*} : ∀ {m : ℕ} (f : Fin m → α),
    (List.ofFn fun i => [f i]).flatten = List.ofFn f
  | 0, _ => rfl
  | m + 1, f => by
    simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append]
    exact congrArg _ (flatten_ofFn_singleton fun i => f i.succ)

lemma flatten_ofFn_comp {α β : Type*} {m : ℕ} (f : Fin m → α) (g : α → List β) :
    (List.ofFn fun i => g (f i)).flatten = (List.ofFn f).flatMap g := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-- A letter of a word with exactly two `κ`-letters, of opposite signs, that is itself a
`κ`-letter occurs at most once. -/
lemma not_duplicate_of_twoOf {X : Type*} {κ : X → Bool} {r : Word X} (h : TwoOf κ r)
    {x : X × Bool} (hx : κ x.1 = true) : ¬ r.Duplicate x := by
  classical
  obtain ⟨u, v, huv, hs⟩ := h
  intro hd
  have h2 := List.duplicate_iff_two_le_count.mp hd
  rw [← List.count_filter (p := fun p => κ p.1) (l := r) hx, huv] at h2
  simp only [List.count_cons, List.count_nil] at h2
  by_cases hu : u = x <;> by_cases hv : v = x <;> simp_all

variable {S : SMachine Q Y R}

lemma thetaAWord_ne_thetaQWord [DecidableEq Y] {r r' : R} {i k : Fin (S.N + 1)} {a : Y} :
    thetaAWord S r i a ≠ thetaQWord S r' k := by
  intro h
  have := congrArg List.head? h
  simp [thetaAWord, thetaQWord, tLetter, qLetter] at this

/-- The index of a `θ`-letter. -/
def tIdx (S : SMachine Q Y R) : S.Gen → Fin (S.N + 1)
  | Sum.inr (Sum.inr t) => t.2
  | _ => 0

lemma exists_ruleOf {x : S.Gen} (hx : isT S x = true) : ∃ r, ruleOf S x = some r := by
  rcases x with q | a | ⟨r, k⟩
  · simp [isT] at hx
  · simp [isT] at hx
  · exact ⟨r, rfl⟩

lemma eq_tLetter_of_isT {x : S.Gen × Bool} {r : R} (hx : isT S x.1 = true)
    (hr : ruleOf S x.1 = some r) : x = tLetter S r (tIdx S x.1) x.2 := by
  obtain ⟨g, b⟩ := x
  rcases g with q | a | ⟨r', k⟩
  · simp [isT] at hx
  · simp [isT] at hx
  · simp only [ruleOf, Option.some.injEq] at hr
    subst hr
    rfl

variable [DecidableEq Y]

omit [DecidableEq Y] in
lemma bandChain_ofFn {ρ : Rule S.toHardware} : ∀ {m : ℕ} (x : Fin m → S.Gen × Bool)
    (idx : Fin (m + 1) → Fin (S.N + 1)),
    (∀ i, BandLetter S ρ (x i) (idx i.castSucc) (idx i.succ)) →
      BandChain S ρ (idx 0) (List.ofFn x)
  | 0, _, _, _ => trivial
  | m + 1, x, idx, h => by
    rw [List.ofFn_succ]
    exact ⟨idx 1, h 0, bandChain_ofFn (fun i => x i.succ) (fun i => idx i.succ)
      (fun i => h i.succ)⟩

variable {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen} {w : Word S.Gen} {D : Diagram P w}

/-- **The band lemma** (W20 Lemma 6.2, used in W25 §7.3). Let `T` be a θ-band of a dipole-free
diagram over a presentation with the relators of `M_Ω(S)` (for instance `M(S)`), for a cyclic
S-machine `S`, whose first and last cells are `(θ, q)`-cells, and let `θ` be the letter of the dart
`edge (y 0)` (the rule of the band, read from its bottom to its top). Then the trimmed bottom
`tbot(T)` (`trimQ` of `topLabel`) spells a `θ`-admissible word `V`, and the trimmed top `ttop(T)`
(`trimQ` of `botLabel`) spells `V · θ`. -/
theorem IsTBand.exists_admits (hcyc : S.cyclic = true) (hP : P.rels ⊆ mΩRels S Ω)
    (hD : D.DipoleFree) {n : ℕ} {cell : Fin (n + 1) → D.Cell} {y : Fin (n + 2) → D.Dart}
    (hB : IsTBand D (n + 1) cell y) (h0 : IsTQCell D (cell 0))
    (hl : IsTQCell D (cell (Fin.last n))) {θ : R × Bool}
    (hθ : thetaOf S (D.label (D.pairing.edge (y 0))) = some θ) :
    ∃ V, Spells S (trimQ S hB.topLabel) V ∧ (S.rl θ).Admits V ∧
      Spells S (trimQ S hB.botLabel) ((S.rl θ).apply V) := by
  -- the rule `r` and the sign `s` of the band
  obtain ⟨r, hr⟩ := exists_ruleOf (hB.isZ 0)
  set idx : Fin (n + 2) → Fin (S.N + 1) := fun i => tIdx S (D.label (y i)).1 with hidx
  generalize hs : (D.label (y 0)).2 = s
  have hy : ∀ i, D.label (y i) = tLetter S r (idx i) s := fun i => by
    rw [← hs, ← hB.sign_eq i]
    exact eq_tLetter_of_isT (hB.isZ i) ((hB.rule_eq hP i).trans hr)
  have hθ' : θ = (r, !s) := by
    rw [D.paired, hy 0] at hθ
    exact (Option.some.inj hθ).symm
  subst hθ'
  set ρ := S.rule r with hρ
  -- the cells
  have hc : ∀ i : Fin (n + 1), ∃ x, BandLetter S ρ x (idx i.castSucc) (idx i.succ) ∧
      (s = true → hB.botArc i = [x] ∧ FreeGroup.invRev (hB.topArc i) = decoLetter S ρ x) ∧
      (s = false → FreeGroup.invRev (hB.topArc i) = [x] ∧ hB.botArc i = decoLetter S ρ x) ∧
      ((∃ q ε, x = qLetter S q ε ∧ D.relator (cell i) = thetaQWord S r (S.part q) ∧
          D.inverted (cell i) = !(xor ε s)) ∨
        (∃ a b, x = aLetter S a b ∧ D.relator (cell i) = thetaAWord S r (idx i.castSucc) a ∧
          D.inverted (cell i) = xor b s)) :=
    fun i => bandStep_t_cases hP (hB.step i) (hy i.castSucc) (hy i.succ)
  choose x hxB hxT hxF hxR using hc
  -- the plain side is a reduced word starting and ending with a state letter
  have hchain : BandChain S ρ (idx 0) (List.ofFn x) := bandChain_ofFn x idx hxB
  have hq : ∀ i, IsTQCell D (cell i) → isQ S (x i).1 = true := by
    intro i hi
    obtain ⟨r'', k'', hr''⟩ := hi
    rcases hxR i with ⟨q, ε, hx, -⟩ | ⟨a, b, -, hrel, -⟩
    · rw [hx]; rfl
    · exact absurd (hrel.symm.trans hr'') thetaAWord_ne_thetaQWord
  have hred : FreeGroup.IsReduced (List.ofFn x) := by
    unfold FreeGroup.IsReduced
    rw [List.isChain_ofFn]
    intro i hi he
    by_contra hne
    set a : Fin (n + 1) := ⟨i, by omega⟩
    set b : Fin (n + 1) := ⟨i + 1, hi⟩
    have hab : b.castSucc = a.succ := Fin.ext rfl
    have hrel : D.relator (cell b) = D.relator (cell a) ∧
        D.inverted (cell b) = !D.inverted (cell a) ∧ TwoOf (isT S) (D.relator (cell a)) := by
      rcases hxR a with ⟨q, ε, hxa, hra, hia⟩ | ⟨α, β, hxa, hra, hia⟩ <;>
        rcases hxR b with ⟨q', ε', hxb, hrb, hib⟩ | ⟨α', β', hxb, hrb, hib⟩ <;>
        rw [hxa, hxb] at he hne <;> simp only [qLetter, aLetter, reduceCtorEq,
          Sum.inl.injEq, Sum.inr.injEq] at he hne
      · subst he
        refine ⟨by rw [hra, hrb], ?_, by rw [hra]; exact thetaQWord_twoOf_t S _ _⟩
        rw [hia, hib]
        revert hne
        cases ε <;> cases ε' <;> cases s <;> decide
      · subst he
        have hj : idx b.castSucc = idx a.castSucc := by
          rcases hxB a with ⟨a₁, b₁, ha₁, -, -, hj⟩ | ⟨q₁, ε₁, hq₁, -⟩
          · rw [hab, hj]
          · rw [hxa] at hq₁; simp [aLetter, qLetter] at hq₁
        refine ⟨by rw [hra, hrb, hj], ?_, by rw [hra]; exact thetaAWord_twoOf_t S _ _ _⟩
        rw [hia, hib]
        revert hne
        cases β <;> cases β' <;> cases s <;> decide
    apply hD (cell a) (cell b) (y a.succ)
    refine isDipole_of_mirror (fun e => ?_) (hB.step a).mem' ?_ hrel.1 hrel.2.1 ?_
    · have := hB.injective e
      simp [a, b, Fin.ext_iff] at this
    · rw [← hab]; exact (hB.step b).mem
    · rw [D.cellDarts_label]
      exact not_duplicate_of_twoOf (hrel.2.2.signedWord _) (hB.isZ _)
  have hhead : ∀ p ∈ (List.ofFn x).head?, isQ S p.1 = true := by
    intro p hp
    rw [List.ofFn_succ, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    rw [← hp]; exact hq 0 h0
  have hlast : ∀ p ∈ (List.ofFn x).getLast?, isQ S p.1 = true := by
    intro p hp
    rw [List.ofFn_succ', List.concat_eq_append,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.mem_def, Option.some.injEq] at hp
    rw [← hp]; exact hq _ hl
  obtain ⟨V, M, hV, hadm, hM, hflat⟩ := band_spells hcyc ρ (n + 1) (List.ofFn x) (idx 0)
    (by simp) hchain hred hhead hlast (by simp)
  have hnoq : ∀ (z : FreeGroup Y), ∀ p ∈ aWord S z, isQ S p.1 = false :=
    fun z p hp => isQ_aWordOf S hp
  cases s
  · -- `θ = r`: the top label is the plain side
    have htop : hB.topLabel = List.ofFn x := by
      rw [IsBand.topLabel, ← flatten_ofFn_singleton x]
      exact congrArg (fun F => (List.ofFn F).flatten) (funext fun i => (hxF i rfl).1)
    have hbot : hB.botLabel = (List.ofFn x).flatMap (decoLetter S ρ) := by
      rw [IsBand.botLabel, ← flatten_ofFn_comp x (decoLetter S ρ)]
      exact congrArg (fun F => (List.ofFn F).flatten) (funext fun i => (hxF i rfl).2)
    refine ⟨V, ?_, hadm, ?_⟩
    · rw [htop, trimQ_of_spells hV]; exact hV
    · rw [hbot, hflat, trimQ_eq_of_spells (hnoq _) (hnoq _) hM]; exact hM
  · -- `θ = r⁻¹`: the bottom label is the plain side
    have hbot : hB.botLabel = List.ofFn x := by
      rw [IsBand.botLabel, ← flatten_ofFn_singleton x]
      exact congrArg (fun F => (List.ofFn F).flatten) (funext fun i => (hxT i rfl).1)
    have htop : hB.topLabel = (List.ofFn x).flatMap (decoLetter S ρ) := by
      rw [IsBand.topLabel, ← flatten_ofFn_comp x (decoLetter S ρ)]
      exact congrArg (fun F => (List.ofFn F).flatten) (funext fun i => (hxT i rfl).2)
    refine ⟨ρ.apply V, ?_, hadm.apply, ?_⟩
    · rw [htop, hflat, trimQ_eq_of_spells (hnoq _) (hnoq _) hM]; exact hM
    · show Spells S _ (ρ⁻¹.apply (ρ.apply V))
      rw [hadm.inv_apply_apply, hbot, trimQ_of_spells hV]; exact hV

end BandLemma

end SDiagram

end BurnsideDehn
