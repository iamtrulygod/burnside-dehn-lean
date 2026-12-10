/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumBand
import BurnsideDehn.Diagram.VanKampen

/-!
# Every computation is realized by a diagram of the shape of a trapezium

This file proves the algebraic content of Lemma 7.3 of W25 (F. Wagner, arXiv 2509.17841, §7.3):
for a computation `W₀ → ⋯ → W_t` of `S` with history `H = θ₁ ⋯ θ_t`, there are words `p₁`, `p₂`
over the generators of `M(S)`, with `p₂` carrying the history `H` in its `θ`-letters, such that the
word `p₁⁻¹ W₀ p₂ W_t⁻¹` (each `W_i` written out with reduced tape words) is the contour label of a
diagram over `M(S)` with at most `t · max(‖W₀‖, …, ‖W_t‖)` cells.

The proof follows the paper: the step `W → W · θ` is a θ-band with one cell for every letter of the
word on its plain side (`W` for a positive rule, `W · θ` for a negative one), which gives the
identity `θ_{i}⁻¹ W θ_{j} = u (W · θ) v` modulo `‖W‖` relators (`cEq_step`), and the bands are
stacked (`cEq_comp`). Van Kampen's lemma turns the product of conjugates of relators into a
diagram (`Diagram.exists_of_isConjProduct`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

/-! ### Equality modulo `k` relators -/

namespace Presentation

variable {X : Type u} {P : Presentation X}

lemma conj_prod_conjFactor (f : FreeGroup X) : ∀ l : List (FreeGroup X × Word X × Bool),
    f * (l.map conjFactor).prod * f⁻¹ = (l.map fun t => conjFactor (f * t.1, t.2)).prod
  | [] => by simp
  | t :: l => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← conj_prod_conjFactor f l]
    simp only [conjFactor]
    group

lemma IsConjProduct.conj {g : FreeGroup X} {k : ℕ} (h : P.IsConjProduct g k) (f : FreeGroup X) :
    P.IsConjProduct (f * g * f⁻¹) k := by
  obtain ⟨l, hl, hm, rfl⟩ := h
  refine ⟨l.map fun t => (f * t.1, t.2), by simp [hl], ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hm s hs
  · rw [conj_prod_conjFactor, List.map_map]
    rfl

/-- `a = b` in `F(X)` modulo `k` relators: `a b⁻¹` is a product of exactly `k` conjugates of
relators or their inverses. -/
def CEq (P : Presentation X) (k : ℕ) (a b : FreeGroup X) : Prop := P.IsConjProduct (a * b⁻¹) k

namespace CEq

variable {k m k' : ℕ} {a b c d a' b' : FreeGroup X}

lemma refl (a : FreeGroup X) : CEq P 0 a a := isConjProduct_zero_iff.mpr (mul_inv_cancel a)

lemma cast (h : CEq P k a b) (hk : k = k') (ha : a = a') (hb : b = b') : CEq P k' a' b' := by
  subst hk ha hb; exact h

lemma symm (h : CEq P k a b) : CEq P k b a :=
  (IsConjProduct.inv h).of_eq (by group)

lemma trans (h : CEq P k a b) (h' : CEq P m b c) : CEq P (k + m) a c :=
  (IsConjProduct.mul h h').of_eq (by group)

lemma mul (h : CEq P k a b) (h' : CEq P m c d) : CEq P (k + m) (a * c) (b * d) :=
  (IsConjProduct.mul h (IsConjProduct.conj h' b)).of_eq (by group)

lemma conj_mul (h : CEq P k a b) (f g : FreeGroup X) : CEq P k (f * a * g) (f * b * g) :=
  (IsConjProduct.conj h f).of_eq (by group)

end CEq

end Presentation

namespace SDiagram

open FreeGroupWords Diagram Presentation

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### Words over the generators of `M(S)` as elements of the free group -/

section Mk

variable {X : Type*}

lemma mk_true (x : X) : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl

lemma mk_false (x : X) : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ :=
  (FreeGroup.inv_mk (L := [(x, true)])).symm

lemma mk_cons_append (p : X × Bool) (A B : List (X × Bool)) :
    FreeGroup.mk (p :: (A ++ B)) = FreeGroup.mk [p] * FreeGroup.mk A * FreeGroup.mk B := by
  rw [FreeGroup.mul_mk, FreeGroup.mul_mk]; rfl

lemma mk_cons' (p : X × Bool) (A : List (X × Bool)) :
    FreeGroup.mk (p :: A) = FreeGroup.mk [p] * FreeGroup.mk A := by
  rw [FreeGroup.mul_mk]; rfl

end Mk

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}

/-- The generator `θ_i` of the rule `r`, as an element of `F(X)`. -/
def tG (S : SMachine Q Y R) (r : R) (i : Fin (S.N + 1)) : FreeGroup S.Gen :=
  FreeGroup.of (Sum.inr (Sum.inr (r, i)))

/-- The index of the `θ`-letter on the left of a cell of a θ-band whose plain side is the state
letter `l`. -/
def startIdx (S : SMachine Q Y R) (l : Q × Bool) : Fin (S.N + 1) :=
  if l.2 then S.part l.1 else S.part l.1 + 1

/-- The index of the `θ`-letter on the right of a cell of a θ-band whose plain side is the state
letter `l`. -/
def endIdx (S : SMachine Q Y R) (l : Q × Bool) : Fin (S.N + 1) :=
  if l.2 then S.part l.1 + 1 else S.part l.1

/-! ### The cells of a θ-band -/

section Cells

/-- A `(θ, a)`-cell: `θ_i⁻¹ a^{±1} θ_i = a^{±1}` modulo one relator. -/
lemma cEq_a (hrels : mRels S ⊆ P.rels) {r : R} {i : Fin (S.N + 1)} {a : Y}
    (ha : a ∈ (S.rule r).dom ∩ S.Ys i) (b : Bool) :
    CEq P 1 ((tG S r i)⁻¹ * FreeGroup.mk [aLetter S a b] * tG S r i)
      (FreeGroup.mk [aLetter S a b]) := by
  have hR : thetaAWord S r i a ∈ P.rels := hrels (Or.inr ⟨r, i, a, ha, rfl⟩)
  have hmk : FreeGroup.mk (thetaAWord S r i a) =
      tG S r i * FreeGroup.of (Sum.inr (Sum.inl a)) * (tG S r i)⁻¹ *
        (FreeGroup.of (Sum.inr (Sum.inl a)))⁻¹ := by
    rw [show thetaAWord S r i a = [tLetter S r i true] ++ [aLetter S a true] ++
      [tLetter S r i false] ++ [aLetter S a false] from rfl]
    simp only [← FreeGroup.mul_mk, tLetter, aLetter, mk_true, mk_false, tG]
  unfold CEq
  cases b
  · refine (isConjProduct_single hR ((tG S r i)⁻¹ * (FreeGroup.of (Sum.inr (Sum.inl a)))⁻¹)
      false).of_eq ?_
    rw [signedWord_false, hmk]
    simp only [aLetter, mk_false]
    group
  · refine (isConjProduct_single hR (tG S r i)⁻¹ true).of_eq ?_
    rw [signedWord_true, ← FreeGroup.inv_mk, hmk]
    simp only [aLetter, mk_true]
    group

/-- A `(θ, q)`-cell: `θ_i⁻¹ l θ_j = u (l · θ) v` modulo one relator, where `l` is a signed state
letter admitted by the rule. -/
lemma cEq_q (hrels : mRels S ⊆ P.rels) {r : R} {l : Q × Bool}
    (hl : l.1 = (S.rule r).src (S.part l.1)) :
    CEq P 1 ((tG S r (startIdx S l))⁻¹ * FreeGroup.mk [stLetter S l] * tG S r (endIdx S l))
      (FreeGroup.mk (aWord S ((S.rule r).before l)) * FreeGroup.mk [stLetter S ((S.rule r).move l)] *
        FreeGroup.mk (aWord S ((S.rule r).after l))) := by
  obtain ⟨q, ε⟩ := l
  obtain ⟨k, rfl⟩ : ∃ k, q = (S.rule r).src k := ⟨_, hl⟩
  have hk : S.part ((S.rule r).src k) = k := (S.rule r).part_src k
  have hR : thetaQWord S r k ∈ P.rels := hrels (Or.inl ⟨(r, k), rfl⟩)
  have hmk : FreeGroup.mk (thetaQWord S r k) =
      FreeGroup.of (Sum.inl ((S.rule r).src k)) * tG S r (k + 1) *
        (S.aHom ((S.rule r).α (k + 1)))⁻¹ * (FreeGroup.of (Sum.inl ((S.rule r).tgt k)))⁻¹ *
          (S.aHom ((S.rule r).ω k))⁻¹ * (tG S r k)⁻¹ := by
    rw [show thetaQWord S r k = [qLetter S ((S.rule r).src k) true] ++ [tLetter S r (k + 1) true] ++
      aWord S ((S.rule r).α (k + 1))⁻¹ ++ [qLetter S ((S.rule r).tgt k) false] ++
        aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false] by simp [thetaQWord]]
    simp only [← FreeGroup.mul_mk, mk_aWord, map_inv, qLetter, tLetter, mk_true, mk_false, tG]
  unfold CEq
  cases ε
  · refine (isConjProduct_single hR ((tG S r (k + 1))⁻¹ *
      (FreeGroup.of (Sum.inl ((S.rule r).src k)))⁻¹) true).of_eq ?_
    rw [signedWord_true, ← FreeGroup.inv_mk, hmk]
    simp only [startIdx, endIdx, Rule.before, Rule.after, Rule.move, hk, stLetter, qLetter,
      mk_aWord, map_inv, mk_false, Bool.false_eq_true, ↓reduceIte]
    group
  · refine (isConjProduct_single hR (tG S r k)⁻¹ false).of_eq ?_
    rw [signedWord_false, hmk]
    simp only [startIdx, endIdx, Rule.before, Rule.after, Rule.move, hk, stLetter, qLetter,
      mk_aWord, mk_true, ↓reduceIte]
    group

/-- A strip of `(θ, a)`-cells: `θ_i⁻¹ u θ_i = u` modulo `|u|` relators for a word `u` over
`dom(θ) ∩ Y_i`. -/
lemma cEq_aWordOf (hrels : mRels S ⊆ P.rels) {r : R} {i : Fin (S.N + 1)} :
    ∀ u : List (Y × Bool), (∀ p ∈ u, p.1 ∈ (S.rule r).dom ∩ S.Ys i) →
      CEq P u.length ((tG S r i)⁻¹ * FreeGroup.mk (aWordOf S u) * tG S r i)
        (FreeGroup.mk (aWordOf S u))
  | [], _ => (CEq.refl 1).cast rfl (by simp [aWordOf, ← FreeGroup.one_eq_mk]) rfl
  | p :: u, hu => by
    have h1 := cEq_a hrels (hu p List.mem_cons_self) p.2 (P := P)
    have h2 := cEq_aWordOf hrels u fun q hq => hu q (List.mem_cons_of_mem _ hq)
    refine (h1.mul h2).cast (by simp [Nat.add_comm]) ?_ ?_
    · simp only [aWordOf, List.map_cons]
      rw [mk_cons' _ (List.map _ u)]
      simp only [aLetter]
      group
    · simp only [aWordOf, List.map_cons]
      rw [mk_cons' _ (List.map _ u)]
      rfl

end Cells

/-! ### Words of the S-machine -/

section Words

omit [DecidableEq Y] in
lemma word_eq_singleWord (l : Fin 1 → Q × Bool) (w : Fin 0 → FreeGroup Y) :
    (⟨0, l, w⟩ : SMachineEmulation.Word Q Y) = singleWord (l 0) := by
  simp only [singleWord, SMachineEmulation.Word.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun j => by rw [Subsingleton.elim j 0], funext fun j => j.elim0⟩

omit [DecidableEq Y] in
lemma word_eq_consWord (s : ℕ) (l : Fin (s + 2) → Q × Bool) (w : Fin (s + 1) → FreeGroup Y) :
    (⟨s + 1, l, w⟩ : SMachineEmulation.Word Q Y) =
      consWord (l 0) (w 0) ⟨s, fun j => l j.succ, fun j => w j.succ⟩ := by
  simp only [consWord, SMachineEmulation.Word.mk.injEq, heq_eq_eq, true_and]
  exact ⟨(Fin.cons_self_tail l).symm, (Fin.cons_self_tail w).symm⟩

omit [DecidableEq Y] in
/-- Induction on S-machine words, by their first state letter and first tape word. -/
theorem word_induction {motive : SMachineEmulation.Word Q Y → Prop}
    (single : ∀ l, motive (singleWord l))
    (cons : ∀ l x W, motive W → motive (consWord l x W)) : ∀ V, motive V := by
  rintro ⟨s, l, w⟩
  induction s with
  | zero => rw [word_eq_singleWord]; exact single _
  | succ s ih => rw [word_eq_consWord]; exact cons _ _ _ (ih _ _)

omit [DecidableEq Y] in
lemma admits_of_consWord {H : Hardware Q Y} {ρ : Rule H} {l : Q × Bool} {x : FreeGroup Y}
    {W : SMachineEmulation.Word Q Y} (h : ρ.Admits (consWord l x W)) :
    H.IsSector l x (W.l 0) ∧ l.1 = ρ.src (H.part l.1) ∧ x ∈ wordsOver ρ.dom ∧ ρ.Admits W := by
  obtain ⟨hadm, hlet, htape⟩ := h
  exact ⟨hadm ⟨0, Nat.succ_pos W.s⟩, hlet 0, htape ⟨0, Nat.succ_pos W.s⟩, fun j => hadm j.succ,
    fun j => hlet j.succ, fun j => htape j.succ⟩

omit [DecidableEq Y] in
lemma isSector_idx {l l' : Q × Bool} {x : FreeGroup Y} (h : S.toHardware.IsSector l x l') :
    startIdx S l' = endIdx S l ∧ x ∈ wordsOver (S.Ys (endIdx S l)) := by
  cases h with
  | pos hp _ hw =>
    simp only [startIdx, endIdx, ↓reduceIte]
    exact ⟨hp, hp ▸ hw⟩
  | neg hp _ hw =>
    simp only [startIdx, endIdx, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hp.symm, hw⟩
  | right _ _ hw =>
    simp only [startIdx, endIdx, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hw⟩
  | left _ _ hw =>
    simp only [startIdx, endIdx, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hw⟩

variable (S) in
lemma gSpell_singleWord (l : Q × Bool) : gSpell S (singleWord l) = [stLetter S l] := by
  rw [gSpell, singleWord, SMachineEmulation.Word.spell_zero]
  rfl

variable (S) in
lemma gSpell_consWord (l : Q × Bool) (x : FreeGroup Y) (W : SMachineEmulation.Word Q Y) :
    gSpell S (consWord l x W) = stLetter S l :: (aWord S x ++ gSpell S W) := by
  have ht : SMachineEmulation.Word.tail W.s (Fin.cons l W.l) (Fin.cons x W.w) = W := rfl
  have ha : (SMachineEmulation.Word.tapeLetters (Q := Q) x).map (gLetter S) = aWord S x := by
    simp only [SMachineEmulation.Word.tapeLetters, List.map_map]
    rfl
  rw [gSpell, consWord, SMachineEmulation.Word.spell_succ, List.map_cons, List.map_append,
    Fin.cons_zero, Fin.cons_zero, ha, ht]
  rfl

end Words

/-! ### A θ-band -/

section Band

/-- **A θ-band of a positive rule** (the band of the proof of Lemma 7.3 of W25): for a word `V`
admitted by the rule `r`, `θ_i⁻¹ V θ_j = u (V · r) v` modulo `‖V‖` relators, one for every letter
of `V`; `θ_i` and `θ_j` are the `θ`-letters at the two ends of the band and `u`, `v` are the tape
words that the rule writes to the left of the first and to the right of the last state letter. -/
theorem cEq_step (hrels : mRels S ⊆ P.rels) (r : R) : ∀ V : SMachineEmulation.Word Q Y,
    (S.rule r).Admits V →
    CEq P (gSpell S V).length
      ((tG S r (startIdx S (V.l 0)))⁻¹ * FreeGroup.mk (gSpell S V) *
        tG S r (endIdx S (V.l (Fin.last V.s))))
      (FreeGroup.mk (aWord S ((S.rule r).before (V.l 0))) *
        FreeGroup.mk (gSpell S ((S.rule r).apply V)) *
          FreeGroup.mk (aWord S ((S.rule r).after (V.l (Fin.last V.s))))) := by
  refine word_induction (fun l h => ?_) (fun l x W ih h => ?_)
  · rw [apply_singleWord, gSpell_singleWord, gSpell_singleWord]
    exact cEq_q hrels (h.2.1 0)
  · obtain ⟨hs, hl, hx, hW⟩ := admits_of_consWord h
    obtain ⟨hidx, hxs⟩ := isSector_idx hs
    have hq := cEq_q hrels (P := P) hl
    have hb : CEq P x.toWord.length ((tG S r (endIdx S l))⁻¹ * FreeGroup.mk (aWord S x) *
        tG S r (endIdx S l)) (FreeGroup.mk (aWord S x)) := by
      refine cEq_aWordOf hrels x.toWord fun p hp => ?_
      exact (mem_wordsOver_iff.mp (mem_wordsOver_inter.mpr ⟨hx, hxs⟩)) p hp
    have ih' := ih hW
    rw [hidx] at ih'
    refine ((hq.mul hb).mul ih').cast ?_ ?_ ?_
    · rw [gSpell_consWord]
      simp only [List.length_cons, List.length_append, aWord, aWordOf, List.length_map]
      omega
    · rw [consWord_l_zero, consWord_l_last, gSpell_consWord, mk_cons_append]
      group
    · rw [consWord_l_zero, consWord_l_last, apply_consWord, gSpell_consWord, mk_cons_append]
      simp only [mk_aWord, map_mul]
      group

lemma thetaProj_aWord (x : FreeGroup Y) : thetaProj S (aWord S x) = [] := by
  unfold thetaProj aWord aWordOf
  generalize x.toWord = u
  induction u with
  | nil => rfl
  | cons p u ih => rw [List.map_cons, List.filterMap_cons_none rfl]; exact ih

/-- **One step of a computation as a θ-band.** If `V` is `θ`-admissible, then `V · θ` equals
`p₁⁻¹ V p₂` modulo at most `max(‖V‖, ‖V · θ‖)` relators, where the `θ`-letters of `p₂` spell
`θ`. -/
theorem cEq_rl (hrels : mRels S ⊆ P.rels) (θ : R × Bool) {V : SMachineEmulation.Word Q Y}
    (h : (S.rl θ).Admits V) :
    ∃ (p₁ p₂ : Word S.Gen) (k : ℕ), thetaProj S p₂ = [θ] ∧
      k ≤ max (gSpell S V).length (gSpell S ((S.rl θ).apply V)).length ∧
      CEq P k (FreeGroup.mk (gSpell S ((S.rl θ).apply V)))
        (FreeGroup.mk (FreeGroup.invRev p₁) * FreeGroup.mk (gSpell S V) * FreeGroup.mk p₂) := by
  obtain ⟨r, _ | _⟩ := θ
  · -- a negative rule: the plain side of the band is `V · θ`
    simp only [SMachine.rl_false] at h ⊢
    have hV' : (S.rule r).Admits ((S.rule r)⁻¹.apply V) := by simpa using h.apply
    have hVV : (S.rule r).apply ((S.rule r)⁻¹.apply V) = V := by simpa using h.inv_apply_apply
    have hst := cEq_step hrels (P := P) r _ hV'
    rw [hVV] at hst
    set V' := (S.rule r)⁻¹.apply V
    refine ⟨aWord S ((S.rule r).before (V'.l 0))⁻¹ ++ [tLetter S r (startIdx S (V'.l 0)) false],
      aWord S ((S.rule r).after (V'.l (Fin.last _))) ++
        [tLetter S r (endIdx S (V'.l (Fin.last _))) false], _, ?_, le_max_right _ _,
      (hst.conj_mul (tG S r (startIdx S (V'.l 0)))
        (tG S r (endIdx S (V'.l (Fin.last _))))⁻¹).cast rfl ?_ ?_⟩
    · rw [thetaProj, List.filterMap_append]
      rw [show (aWord S _).filterMap (thetaOf S) = [] from thetaProj_aWord _]
      rfl
    · group
    · rw [← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      simp only [mk_aWord, map_inv, tLetter, mk_false, tG]
      group
  · -- a positive rule: the plain side of the band is `V`
    simp only [SMachine.rl_true] at h ⊢
    have hst := cEq_step hrels (P := P) r V h
    refine ⟨[tLetter S r (startIdx S (V.l 0)) true] ++ aWord S ((S.rule r).before (V.l 0)),
      [tLetter S r (endIdx S (V.l (Fin.last _))) true] ++
        aWord S ((S.rule r).after (V.l (Fin.last _)))⁻¹, _, ?_, le_max_left _ _,
      (hst.symm.conj_mul (FreeGroup.mk (aWord S ((S.rule r).before (V.l 0))))⁻¹
        (FreeGroup.mk (aWord S ((S.rule r).after (V.l (Fin.last _)))))⁻¹).cast rfl ?_ ?_⟩
    · rw [thetaProj, List.filterMap_append]
      rw [show (aWord S _).filterMap (thetaOf S) = [] from thetaProj_aWord _]
      rfl
    · group
    · rw [← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      simp only [mk_aWord, map_inv, tLetter, mk_true, tG]
      group

end Band

/-! ### Lemma 7.3 -/

section Lemma73

/-- **Stacking the bands.** A computation `W₀ → ⋯ → W_t` with history `θ₀ ⋯ θ_{t-1}`, all of whose
words have length at most `N`, gives `W_t = p₁⁻¹ W₀ p₂` modulo at most `t N` relators, where the
`θ`-letters of `p₂` spell the history. -/
theorem cEq_comp (hrels : mRels S ⊆ P.rels) : ∀ {t : ℕ} (W : Fin (t + 1) → SMachineEmulation.Word Q Y)
    (θ : Fin t → R × Bool) (N : ℕ), (∀ i, (gSpell S (W i)).length ≤ N) →
    (∀ j, (S.rl (θ j)).Admits (W j.castSucc) ∧ (S.rl (θ j)).apply (W j.castSucc) = W j.succ) →
    ∃ (p₁ p₂ : Word S.Gen) (k : ℕ), thetaProj S p₂ = List.ofFn θ ∧ k ≤ t * N ∧
      CEq P k (FreeGroup.mk (gSpell S (W (Fin.last t))))
        (FreeGroup.mk (FreeGroup.invRev p₁) * FreeGroup.mk (gSpell S (W 0)) * FreeGroup.mk p₂)
  | 0, W, θ, N, _, _ =>
    ⟨[], [], 0, rfl, Nat.zero_le _, (CEq.refl _).cast rfl rfl (by simp [FreeGroup.invRev])⟩
  | t + 1, W, θ, N, hN, h => by
    obtain ⟨p₁, p₂, k, hθ, hk, hc⟩ := cEq_rl hrels (P := P) (θ 0) (h 0).1
    rw [(h 0).2] at hk hc
    obtain ⟨P₁, P₂, K, hΘ, hK, hC⟩ := cEq_comp hrels (fun i => W i.succ) (fun i => θ i.succ) N
      (fun i => hN _) (fun j => h j.succ)
    refine ⟨p₁ ++ P₁, p₂ ++ P₂, K + k, ?_, ?_,
      (hC.trans (hc.conj_mul (FreeGroup.mk (FreeGroup.invRev P₁)) (FreeGroup.mk P₂))).cast rfl
        ?_ ?_⟩
    · simp only [thetaProj, List.filterMap_append] at hθ hΘ ⊢
      rw [hθ, hΘ, List.ofFn_succ]
      rfl
    · exact (Nat.add_le_add hK (hk.trans (max_le (hN _) (hN _)))).trans (Nat.succ_mul t N).ge
    · rw [Fin.succ_last]
    · rw [Fin.castSucc_zero, FreeGroup.invRev_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      group

/-- **Lemma 7.3 of W25**, algebraic and diagrammatic content. For a computation
`W₀ → ⋯ → W_t` of `S` with history `θ₁ ⋯ θ_t` (indexed here from `0`), there are words `p₁` and
`p₂` over the generators of `M(S)`, the `θ`-letters of `p₂` spelling the history, and a diagram over
any presentation containing the relators of `M(S)` whose contour label is `p₁⁻¹ W₀ p₂ W_t⁻¹` (each
`W_i` written out letter by letter with reduced tape words, `gSpell`) and whose area is at most
`t · max(‖W₀‖, …, ‖W_t‖)`. -/
theorem exists_diagram_of_comp (hrels : mRels S ⊆ P.rels) {t : ℕ}
    (W : Fin (t + 1) → SMachineEmulation.Word Q Y) (θ : Fin t → R × Bool)
    (h : ∀ j, (S.rl (θ j)).Admits (W j.castSucc) ∧ (S.rl (θ j)).apply (W j.castSucc) = W j.succ) :
    ∃ p₁ p₂ : Word S.Gen, thetaProj S p₂ = List.ofFn θ ∧
      ∃ D : Diagram P (FreeGroup.invRev p₁ ++ gSpell S (W 0) ++ p₂ ++
          FreeGroup.invRev (gSpell S (W (Fin.last t)))),
        D.area ≤ t * Finset.univ.sup fun i => (W i).len := by
  obtain ⟨p₁, p₂, k, hθ, hk, hc⟩ := cEq_comp hrels (P := P) W θ
    (Finset.univ.sup fun i => (W i).len)
    (fun i => by
      rw [length_gSpell]
      exact Finset.le_sup (f := fun i => (W i).len) (Finset.mem_univ i)) h
  have hw : P.IsConjProduct (FreeGroup.mk (FreeGroup.invRev p₁ ++ gSpell S (W 0) ++ p₂ ++
      FreeGroup.invRev (gSpell S (W (Fin.last t))))) k := by
    refine (IsConjProduct.inv hc).of_eq ?_
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  obtain ⟨D, hD⟩ := Diagram.exists_of_isConjProduct hw
  exact ⟨p₁, p₂, hθ, D, hD.trans hk⟩

end Lemma73

end SDiagram

end BurnsideDehn
