/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Length
import SMachineEmulation.SMachine.Normalize

/-!
# The modified length of the sides of bands

Parts (b) and (d) of W25 Lemma 8.1 = W20 Lemma 7.1 = Lemma 6.2 of Ol'shanskii–Sapir, *Conjugacy
problem in groups with quadratic Dehn function* (W25 is Wagner, arXiv:2509.17841, W20 is Wagner,
arXiv:2010.05381); parts (a) and (c) are in `BurnsideDehn.SDiagram.Length`.

## The form of the rules

W25 says that the lemma is an immediate consequence of W25 Lemma 2.1 (W20 Lemma 3.1): the S-machine
is assumed to have been replaced by an equivalent one whose rules have `|α_{i,θ}|, |ω_{i,θ}| ≤ 1`
in every part. Here this is the explicit hypothesis `ShortRules S`. It holds for the machines of
`SMachineEmulation.RecSMachine.lemma_2_1` (`shortRules_of_isNormalized`). It is used in (b) (a
cell of a q-band contributes a θ-letter or a (θ, a)-syllable to each side) and in the lower bound of
(d) (a `(θ, q)`-cell contributes at most two a-letters to each side); the upper bound of (d) needs
no hypothesis.

## The cells of bands

The core statements assume that the cells of a q-band are `(θ, q)`-cells and that the cells of a
θ-band are `(θ, q)`- or `(θ, a)`-cells. This holds in diagrams over `M(S)` and `M_Ω(S)`
(`IsQBand.isTQCell`, `IsTBand.isTQCell_or_isTACell`) and over `G(S)` and `G_Ω(S)`
(`IsQBand.isTQCell_gΩ`, `IsTBand.isTQCell_or_isTACell_gΩ`: the hub has no θ-letters, and its
q-letters all have the same sign, so it is not a band cell).

## Main results

* `IsQBand.mlen_botLabel`, `IsQBand.mlen_topLabel` (**W25 Lemma 8.1 (b)**): the bottom and the top
  of a q-band have length `c`, their number of θ-edges (which is the number of cells,
  `IsQBand.tCount_botLabel`); `IsQBand.pathLen_bot`, `IsQBand.pathLen_top` for the sides as paths.
* `IsTBand.card_cells_bot`, `IsTBand.card_cells_top` (**W25 Lemma 8.1 (d)**): a θ-band whose base
  has length `l_b` and whose bottom (top) has `l_a` a-edges has between `l_a - l_b` and
  `l_a + 3 l_b` cells. The upper bound holds in the sharper form `l_a + l_b`
  (`IsTBand.card_le_aCount_add_bot`, `IsTBand.card_le_aCount_add_top`), without `ShortRules`.
* The versions over `M(S)`, `M_Ω(S)` (`…_mΩ`) and over `G(S)`, `G_Ω(S)` (`…_gΩ`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open Diagram FreeGroupWords

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### The form of the rules -/

/-- The form of the rules given by W25 Lemma 2.1 (W20 Lemma 3.1, in the weaker form used by W25):
in every part of every rule, the words `α_{i,θ}` and `ω_{i,θ}` have at most one letter. -/
def ShortRules (S : SMachine Q Y R) [DecidableEq Y] : Prop :=
  ∀ r i, ((S.rule r).α i).norm ≤ 1 ∧ ((S.rule r).ω i).norm ≤ 1

/-- The machines of `SMachineEmulation.RecSMachine.lemma_2_1` have short rules. -/
theorem shortRules_of_isNormalized [DecidableEq Y] {S : SMachine Q Y R} (h : S.IsNormalized) :
    ShortRules S :=
  fun r i => ⟨(h r i).1, (h r i).2.1⟩

section Machine

variable (S : SMachine Q Y R)

/-- The number of q-letters of a word. -/
def qCount (u : Word S.Gen) : ℕ := u.countP fun p => isQ S p.1

variable {S}

lemma qCount_append (u v : Word S.Gen) : qCount S (u ++ v) = qCount S u + qCount S v :=
  List.countP_append

lemma tCount_invRev (u : Word S.Gen) : tCount S (FreeGroup.invRev u) = tCount S u :=
  countP_invRev u

lemma aCount_invRev (u : Word S.Gen) : aCount S (FreeGroup.invRev u) = aCount S u :=
  countP_invRev u

lemma qCount_invRev (u : Word S.Gen) : qCount S (FreeGroup.invRev u) = qCount S u :=
  countP_invRev u

lemma countP_flatten_ofFn {α : Type*} (p : α → Bool) {k : ℕ} (F : Fin k → List α) :
    (List.ofFn F).flatten.countP p = ∑ i, (F i).countP p := by
  rw [List.countP_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-! ### Arcs with one θ-letter -/

/-- A word with one θ-letter, no q-letters and at most two letters: a θ-letter or a
(θ, a)-syllable. -/
def IsTArc (u : Word S.Gen) : Prop :=
  tCount S u = 1 ∧ qCount S u = 0 ∧ u.length ≤ 2

lemma IsTArc.isFactor {u : Word S.Gen} (h : IsTArc u) :
    IsFactor S u ∧ ∀ δ, factorLen S δ u = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases u with _ | ⟨p, _ | ⟨p', _ | ⟨p'', rest⟩⟩⟩
  · simp [tCount] at h1
  · refine ⟨isFactor_singleton p, fun δ => ?_⟩
    rcases p with ⟨q | a | t, b⟩ <;> simp [tCount, isT, factorLen, letterLen, isTape] at h1 ⊢
  · refine ⟨Or.inr ⟨h2, h1, ?_⟩, fun δ => rfl⟩
    rcases p with ⟨q | a | t, b⟩ <;> rcases p' with ⟨q' | a' | t', b'⟩ <;>
      simp [tCount, qCount, isT, isQ, isTape] at h1 h2 ⊢
  · simp at h3

lemma IsTArc.invRev {u : Word S.Gen} (h : IsTArc u) : IsTArc (FreeGroup.invRev u) :=
  ⟨by rw [tCount_invRev]; exact h.1, by rw [qCount_invRev]; exact h.2.1,
    by rw [FreeGroup.invRev_length]; exact h.2.2⟩

/-- A word `w = u₁ ⋯ u_k` whose pieces are θ-letters or (θ, a)-syllables has length `k`, its number
of θ-letters. -/
theorem mlen_flatten_ofFn_isTArc {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ} (F : Fin k → Word S.Gen)
    (hF : ∀ i, IsTArc (F i)) :
    mlen S δ (List.ofFn F).flatten = tCount S (List.ofFn F).flatten ∧
      tCount S (List.ofFn F).flatten = k := by
  have ht : tCount S (List.ofFn F).flatten = k := by
    rw [tCount, countP_flatten_ofFn]
    have : ∀ i, (F i).countP (fun p => isT S p.1) = 1 := fun i => (hF i).1
    simp [this]
  have hd : IsDecomp S (List.ofFn F).flatten (List.ofFn F) :=
    ⟨rfl, fun u hu => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact (hF i).isFactor.1⟩
  have hl : decompLen S δ (List.ofFn F) = k := by
    rw [decompLen, List.map_ofFn, List.sum_ofFn]
    have : ∀ i, factorLen S δ (F i) = 1 := fun i => (hF i).isFactor.2 δ
    simp [this]
  have h1 := mlen_le_decompLen δ hd
  have h2 := tCount_le_mlen (S := S) hδ (List.ofFn F).flatten
  rw [hl] at h1
  rw [ht] at h2 ⊢
  exact ⟨le_antisymm h1 h2, rfl⟩

/-! ### The arcs of a band cell -/

/-- A property of words that does not depend on the direction of reading holds for the bottom and
the top arc of a band cell whose relator splits as `z₁ P₁ z₂ P₂`, if it holds for `P₁` and `P₂`. -/
theorem _root_.BurnsideDehn.Diagram.BandStep.arc_of_split {X : Type*} {P : Presentation X}
    {w : Word X} {D : Diagram P w} {κ : X → Bool} {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep {x | κ x = true} c y y') {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (hs : Split κ (D.relator c) z₁ P₁ z₂ P₂) (Φ : Word X → Prop)
    (hΦ : ∀ W, Φ (FreeGroup.invRev W) ↔ Φ W) (h₁ : Φ P₁) (h₂ : Φ P₂) :
    Φ ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label) ∧
      Φ ((arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label) := by
  rcases h.arcs_cases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, h₁⟩
  · exact ⟨(hΦ _).mpr h₁, (hΦ _).mpr h₂⟩
  · exact ⟨(hΦ _).mpr h₂, (hΦ _).mpr h₁⟩

variable [DecidableEq Y]

omit [DecidableEq Y] in
lemma tCount_aWordOf (L : List (Y × Bool)) : tCount S (aWordOf S L) = 0 :=
  (noneOf_aWordOf_t S L).countP_eq_zero

omit [DecidableEq Y] in
lemma qCount_aWordOf (L : List (Y × Bool)) : qCount S (aWordOf S L) = 0 :=
  (noneOf_aWordOf_q S L).countP_eq_zero

omit [DecidableEq Y] in
lemma aCount_aWordOf (L : List (Y × Bool)) : aCount S (aWordOf S L) = L.length := by
  rw [aCount, aWordOf, List.countP_map]
  exact List.countP_eq_length.mpr fun _ _ => rfl

lemma length_aWord (x : FreeGroup Y) : (aWord S x).length = x.norm := by
  simp [aWord, aWordOf, FreeGroup.norm]

lemma aCount_aWord (x : FreeGroup Y) : aCount S (aWord S x) = x.norm := by
  rw [aWord, aCount_aWordOf]
  rfl

lemma isTArc_split_q₁ (r : R) (j : Fin (S.N + 1)) (hα : ((S.rule r).α (j + 1)).norm ≤ 1) :
    IsTArc (tLetter S r (j + 1) true :: aWord S ((S.rule r).α (j + 1))⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tCount, List.countP_cons, ← tCount, aWord, tCount_aWordOf]
    rfl
  · rw [qCount, List.countP_cons, ← qCount, aWord, qCount_aWordOf]
    rfl
  · rw [List.length_cons, length_aWord, FreeGroup.norm_inv_eq]
    omega

lemma isTArc_split_q₂ (r : R) (j : Fin (S.N + 1)) (hω : ((S.rule r).ω j).norm ≤ 1) :
    IsTArc (aWord S ((S.rule r).ω j)⁻¹ ++ [tLetter S r j false]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tCount_append, aWord, tCount_aWordOf]
    rfl
  · rw [qCount_append, aWord, qCount_aWordOf]
    rfl
  · rw [List.length_append, length_aWord, FreeGroup.norm_inv_eq]
    simp only [List.length_singleton]
    omega

/-! ### Lemma 8.1 (b): the sides of a q-band -/

variable {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen} {w : Word S.Gen} {D : Diagram P w}
  {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- Every arc of a cell of a q-band (on either side) is a θ-letter or a (θ, a)-syllable. -/
theorem IsQBand.isTArc_arcs (hS : ShortRules S) (hc : ∀ i, IsTQCell D (cell i))
    (hB : IsQBand D m cell y) (i : Fin m) :
    IsTArc (hB.botArc i) ∧ IsTArc (hB.topArc i) := by
  obtain ⟨r, j, hr⟩ := hc i
  have hs := split_thetaQWord_q S r j
  rw [← hr] at hs
  exact (hB.step i : D.BandStep {x | isQ S x = true} _ _ _).arc_of_split hs IsTArc
    (fun W => ⟨fun h => by simpa [FreeGroup.invRev_invRev] using h.invRev, IsTArc.invRev⟩)
    (isTArc_split_q₁ r j (hS r (j + 1)).1) (isTArc_split_q₂ r j (hS r j).2)

/-- The bottom of a q-band has one θ-letter for each cell. -/
theorem IsQBand.tCount_botLabel (hS : ShortRules S) (hc : ∀ i, IsTQCell D (cell i))
    (hB : IsQBand D m cell y) : tCount S hB.botLabel = m :=
  (mlen_flatten_ofFn_isTArc le_rfl _ fun i => (hB.isTArc_arcs hS hc i).1).2

/-- The top of a q-band has one θ-letter for each cell. -/
theorem IsQBand.tCount_topLabel (hS : ShortRules S) (hc : ∀ i, IsTQCell D (cell i))
    (hB : IsQBand D m cell y) : tCount S hB.topLabel = m :=
  (mlen_flatten_ofFn_isTArc le_rfl _ fun i => (hB.isTArc_arcs hS hc i).2.invRev).2

/-- **W25 Lemma 8.1 (b)** (W20 Lemma 7.1 (b)), bottom: the bottom of a q-band with `c` θ-edges
has length `c`. -/
theorem IsQBand.mlen_botLabel (hS : ShortRules S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, IsTQCell D (cell i)) (hB : IsQBand D m cell y) :
    mlen S δ hB.botLabel = tCount S hB.botLabel :=
  (mlen_flatten_ofFn_isTArc hδ _ fun i => (hB.isTArc_arcs hS hc i).1).1

/-- **W25 Lemma 8.1 (b)** (W20 Lemma 7.1 (b)), top: the top of a q-band with `c` θ-edges has
length `c`. -/
theorem IsQBand.mlen_topLabel (hS : ShortRules S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, IsTQCell D (cell i)) (hB : IsQBand D m cell y) :
    mlen S δ hB.topLabel = tCount S hB.topLabel :=
  (mlen_flatten_ofFn_isTArc hδ _ fun i => (hB.isTArc_arcs hS hc i).2.invRev).1

/-- **W25 Lemma 8.1 (b)** for the bottom of a q-band as a path: its length is its number of
θ-edges, the number `m` of cells. -/
theorem IsQBand.pathLen_bot (hS : ShortRules S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, IsTQCell D (cell i)) (hB : IsQBand D m cell y) :
    pathLen D δ hB.bot = (hB.bot.countP fun x => isT S (D.label x).1 : ℕ) ∧
      hB.bot.countP (fun x => isT S (D.label x).1) = m := by
  rw [pathLen, ← tCount_map_label, ← IsBand.botLabel_eq]
  exact ⟨hB.mlen_botLabel hS hδ hc, hB.tCount_botLabel hS hc⟩

/-- **W25 Lemma 8.1 (b)** for the top of a q-band as a path (the list of darts `IsBand.top`, read
in the orientation of the cells): its length is its number of θ-edges, the number `m` of cells. -/
theorem IsQBand.pathLen_top (hS : ShortRules S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, IsTQCell D (cell i)) (hB : IsQBand D m cell y) :
    pathLen D δ hB.top = (hB.top.countP fun x => isT S (D.label x).1 : ℕ) ∧
      hB.top.countP (fun x => isT S (D.label x).1) = m := by
  have e : hB.top.map D.label = (List.ofFn hB.topArc).flatten := by
    simp only [IsBand.top, List.map_flatten, List.map_ofFn]
    rfl
  rw [pathLen, ← tCount_map_label, e]
  exact mlen_flatten_ofFn_isTArc hδ _ fun i => (hB.isTArc_arcs hS hc i).2

/-! ### Lemma 8.1 (d): the number of cells of a θ-band -/

/-- The a-letters and q-letters of an arc of a θ-band cell: `q₀` q-letters (the same on both
sides), and at least `1 - q₀` and at most `A₀` a-letters. -/
def TArcCounts (q₀ A₀ : ℕ) (u : Word S.Gen) : Prop :=
  qCount S u = q₀ ∧ 1 ≤ aCount S u + q₀ ∧ aCount S u ≤ A₀

omit [DecidableEq Y] in
lemma tArcCounts_invRev (q₀ A₀ : ℕ) (u : Word S.Gen) :
    TArcCounts q₀ A₀ (FreeGroup.invRev u) ↔ TArcCounts q₀ A₀ u := by
  simp only [TArcCounts, qCount_invRev, aCount_invRev]

/-- The counts of letters on the two arcs of a cell of a θ-band: a `(θ, q)`-cell of the rule `θ`
in part `j` has one q-letter and at most `|α_{j+1,θ}| + |ω_{j,θ}|` a-letters on each side; a
`(θ, a)`-cell has no q-letters and one a-letter on each side. -/
theorem IsTBand.arcCounts (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i))
    (hB : IsTBand D m cell y) (i : Fin m) :
    ∃ q₀ A₀ : ℕ, (q₀ = 0 ∧ A₀ = 1 ∨ q₀ = 1 ∧ ∃ r j,
        A₀ = ((S.rule r).α (j + 1)).norm + ((S.rule r).ω j).norm) ∧
      TArcCounts q₀ A₀ (hB.botArc i) ∧ TArcCounts q₀ A₀ (hB.topArc i) := by
  have hstep := (hB.step i : D.BandStep {x | isT S x = true} _ _ _)
  rcases hc i with ⟨r, j, hr⟩ | ⟨r, j, a, -, hr⟩
  · have hs := split_thetaQWord_t S r j
    rw [← hr] at hs
    refine ⟨1, ((S.rule r).α (j + 1)).norm + ((S.rule r).ω j).norm, Or.inr ⟨rfl, r, j, rfl⟩,
      hstep.arc_of_split hs _ (tArcCounts_invRev _ _) ?_ ?_⟩
    · have e : qLetter S ((S.rule r).tgt j) false :: aWord S ((S.rule r).ω j)⁻¹ =
          [qLetter S ((S.rule r).tgt j) false] ++ aWord S ((S.rule r).ω j)⁻¹ := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [e, qCount_append, qCount_append, aWord, aWord, qCount_aWordOf, qCount_aWordOf]
        simp [qCount, qLetter, isQ]
      · omega
      · rw [e, aCount_append, aCount_append, aCount_aWord, aCount_aWord, FreeGroup.norm_inv_eq,
          FreeGroup.norm_inv_eq]
        simp [aCount, qLetter, isTape]
    · refine ⟨?_, ?_, ?_⟩
      · simp [qCount, qLetter, isQ]
      · omega
      · simp [aCount, qLetter, isTape]
  · have hs := split_thetaAWord_t S r j a
    rw [← hr] at hs
    refine ⟨0, 1, Or.inl ⟨rfl, rfl⟩, hstep.arc_of_split hs _ (tArcCounts_invRev _ _) ?_ ?_⟩ <;>
      exact ⟨by simp [qCount, aLetter, isQ], by simp [aCount, aLetter, isTape],
        by simp [aCount, aLetter, isTape]⟩

omit [DecidableEq Y] in
/-- The number of letters of a kind on the bottom of a band is the sum over its arcs. -/
lemma countP_botLabel {Z : Set S.Gen} (κ : S.Gen → Bool) (hB : D.IsBand Z m cell y) :
    hB.botLabel.countP (fun p => κ p.1) = ∑ i, (hB.botArc i).countP (fun p => κ p.1) :=
  countP_flatten_ofFn _ _

omit [DecidableEq Y] in
/-- The number of letters of a kind on the top of a band is the sum over its arcs. -/
lemma countP_topLabel {Z : Set S.Gen} (κ : S.Gen → Bool) (hB : D.IsBand Z m cell y) :
    hB.topLabel.countP (fun p => κ p.1) = ∑ i, (hB.topArc i).countP (fun p => κ p.1) := by
  rw [IsBand.topLabel, countP_flatten_ofFn]
  exact Finset.sum_congr rfl fun i _ => countP_invRev _

/-- The length of the base of a θ-band is its number of `(θ, q)`-cells, read on either side: the
number of q-letters of its bottom and of its top. -/
theorem IsTBand.tBase_length_eq (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i))
    (hB : IsTBand D m cell y) :
    (tBase hB).length = qCount S hB.botLabel ∧ qCount S hB.topLabel = qCount S hB.botLabel := by
  refine ⟨by rw [tBase, length_baseProj]; rfl, ?_⟩
  rw [qCount, qCount, countP_botLabel, countP_topLabel]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨q₀, A₀, -, hb, ht⟩ := hB.arcCounts hc i
  exact ht.1.trans hb.1.symm

/-- The upper bound of **W25 Lemma 8.1 (d)** in a sharper form, bottom: a θ-band whose base has
length `l_b` and whose bottom has `l_a` a-edges has at most `l_a + l_b` cells. -/
theorem IsTBand.card_le_aCount_add_bot (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i))
    (hB : IsTBand D m cell y) : m ≤ aCount S hB.botLabel + (tBase hB).length := by
  rw [(hB.tBase_length_eq hc).1, aCount, qCount, countP_botLabel, countP_botLabel,
    ← Finset.sum_add_distrib]
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      obtain ⟨q₀, A₀, -, hb, -⟩ := hB.arcCounts hc i
      have := hb.2.1
      rw [← hb.1] at this
      exact this

/-- The upper bound of **W25 Lemma 8.1 (d)** in a sharper form, top: a θ-band whose base has length
`l_b` and whose top has `l_a` a-edges has at most `l_a + l_b` cells. -/
theorem IsTBand.card_le_aCount_add_top (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i))
    (hB : IsTBand D m cell y) : m ≤ aCount S hB.topLabel + (tBase hB).length := by
  rw [(hB.tBase_length_eq hc).1, ← (hB.tBase_length_eq hc).2, aCount, qCount, countP_topLabel,
    countP_topLabel, ← Finset.sum_add_distrib]
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      obtain ⟨q₀, A₀, -, -, ht⟩ := hB.arcCounts hc i
      have := ht.2.1
      rw [← ht.1] at this
      exact this

lemma IsTBand.aCount_le_bound (hS : ShortRules S)
    (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i)) (hB : IsTBand D m cell y) (i : Fin m) :
    aCount S (hB.botArc i) ≤ 1 + qCount S (hB.botArc i) ∧
      aCount S (hB.topArc i) ≤ 1 + qCount S (hB.topArc i) := by
  obtain ⟨q₀, A₀, hq, hb, ht⟩ := hB.arcCounts hc i
  have hA : A₀ ≤ 1 + q₀ := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, r, j, rfl⟩
    · exact le_rfl
    · have := (hS r (j + 1)).1
      have := (hS r j).2
      omega
  rw [hb.1, ht.1]
  exact ⟨hb.2.2.trans hA, ht.2.2.trans hA⟩

/-- The lower bound of **W25 Lemma 8.1 (d)**, bottom: a θ-band whose base has length `l_b` and
whose bottom has `l_a` a-edges has at least `l_a - l_b` cells. -/
theorem IsTBand.aCount_le_card_add_bot (hS : ShortRules S)
    (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i)) (hB : IsTBand D m cell y) :
    aCount S hB.botLabel ≤ m + (tBase hB).length := by
  rw [(hB.tBase_length_eq hc).1, aCount, qCount, countP_botLabel, countP_botLabel]
  calc ∑ i, (hB.botArc i).countP (fun p => isTape S p.1)
      ≤ ∑ i, (1 + (hB.botArc i).countP (fun p => isQ S p.1)) :=
        Finset.sum_le_sum fun i _ => (hB.aCount_le_bound hS hc i).1
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The lower bound of **W25 Lemma 8.1 (d)**, top: a θ-band whose base has length `l_b` and whose
top has `l_a` a-edges has at least `l_a - l_b` cells. -/
theorem IsTBand.aCount_le_card_add_top (hS : ShortRules S)
    (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i)) (hB : IsTBand D m cell y) :
    aCount S hB.topLabel ≤ m + (tBase hB).length := by
  rw [(hB.tBase_length_eq hc).1, ← (hB.tBase_length_eq hc).2, aCount, qCount, countP_topLabel,
    countP_topLabel]
  calc ∑ i, (hB.topArc i).countP (fun p => isTape S p.1)
      ≤ ∑ i, (1 + (hB.topArc i).countP (fun p => isQ S p.1)) :=
        Finset.sum_le_sum fun i _ => (hB.aCount_le_bound hS hc i).2
    _ = _ := by simp [Finset.sum_add_distrib]

/-- **W25 Lemma 8.1 (d)** (W20 Lemma 7.1 (d)), bottom: a θ-band `T` of `m` cells whose base has
length `l_b` and whose bottom has `l_a` a-edges has `l_a - l_b ≤ m ≤ l_a + 3 l_b`. -/
theorem IsTBand.card_cells_bot (hS : ShortRules S)
    (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i)) (hB : IsTBand D m cell y) :
    (aCount S hB.botLabel : ℤ) - (tBase hB).length ≤ m ∧
      m ≤ aCount S hB.botLabel + 3 * (tBase hB).length := by
  have h1 := hB.aCount_le_card_add_bot hS hc
  have h2 := hB.card_le_aCount_add_bot hc
  omega

/-- **W25 Lemma 8.1 (d)** (W20 Lemma 7.1 (d)), top: a θ-band `T` of `m` cells whose base has
length `l_b` and whose top has `l_a` a-edges has `l_a - l_b ≤ m ≤ l_a + 3 l_b`. -/
theorem IsTBand.card_cells_top (hS : ShortRules S)
    (hc : ∀ i, IsTQCell D (cell i) ∨ IsTACell D (cell i)) (hB : IsTBand D m cell y) :
    (aCount S hB.topLabel : ℤ) - (tBase hB).length ≤ m ∧
      m ≤ aCount S hB.topLabel + 3 * (tBase hB).length := by
  have h1 := hB.aCount_le_card_add_top hS hc
  have h2 := hB.card_le_aCount_add_top hc
  omega

/-! ### The cells of bands over the groups of `S` -/

/-- Over `M(S)` and `M_Ω(S)`, every cell of a q-band is a `(θ, q)`-cell. -/
theorem IsQBand.isTQCell (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y) (i : Fin m) :
    IsTQCell D (cell i) :=
  isTQCell_of_isZDart_q hP (hB.step i).mem' (hB.step i).isZ'

/-- Over `M(S)` and `M_Ω(S)`, every cell of a θ-band is a `(θ, q)`-cell or a `(θ, a)`-cell. -/
theorem IsTBand.isTQCell_or_isTACell (hP : P.rels ⊆ mΩRels S Ω) (hB : IsTBand D m cell y)
    (i : Fin m) : IsTQCell D (cell i) ∨ IsTACell D (cell i) :=
  isTQCell_or_isTACell_of_isTBand hP hB i

/-- A cell whose relator is a relator of `M_Ω(S)` and which has a q-edge is a `(θ, q)`-cell. -/
lemma isTQCell_of_mem_mΩRels {c : D.Cell} (hr : D.relator c ∈ mΩRels S Ω) {x : D.Dart}
    (hx : x ∈ D.cellDarts c) (hq : D.IsZDart (qLetters S) x) : IsTQCell D c := by
  rcases hr with (⟨⟨r, i⟩, h⟩ | ⟨r, i, a, -, h⟩) | ⟨z, -, h⟩
  · exact ⟨r, i, h.symm⟩
  · exact absurd hq (not_isZDart_of_noneOf (h ▸ thetaAWord_noneOf_q S r i a) hx)
  · exact absurd hq (not_isZDart_of_noneOf (h ▸ omegaWord_noneOf_q S z) hx)

/-- A cell whose relator is a relator of `M_Ω(S)` and which has a θ-edge is a `(θ, q)`-cell or a
`(θ, a)`-cell. -/
lemma isTQCell_or_isTACell_of_mem_mΩRels {c : D.Cell} (hr : D.relator c ∈ mΩRels S Ω)
    {x : D.Dart} (hx : x ∈ D.cellDarts c) (ht : D.IsZDart (tLetters S) x) :
    IsTQCell D c ∨ IsTACell D c := by
  rcases hr with (⟨⟨r, i⟩, h⟩ | ⟨r, i, a, ha, h⟩) | ⟨z, -, h⟩
  · exact Or.inl ⟨r, i, h.symm⟩
  · exact Or.inr ⟨r, i, a, ha, h⟩
  · exact absurd ht (not_isZDart_of_noneOf (h ▸ omegaWord_noneOf_t S z) hx)

omit [DecidableEq Y] in
lemma sign_of_mem_signedWord {X : Type*} {r : Word X} (hr : ∀ p ∈ r, p.2 = true) {b : Bool}
    {p : X × Bool} (hp : p ∈ signedWord r b) : p.2 = !b := by
  cases b
  · exact hr p hp
  · simp only [signedWord_true, FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp [hr q hq]

end Machine

section Hub

variable [DecidableEq Y] {S : RecSMachine Q Y R} {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
  {w : Word S.Gen} {D : Diagram P w} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

omit [DecidableEq Y] in
lemma hubWord_pos : ∀ p ∈ hubWord S, p.2 = true := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  rfl

omit [DecidableEq Y] in
/-- A cell of a band is not a hub: all the letters of the hub have the same sign, while the two
`Z`-edges of a band cell have letters of opposite signs. -/
lemma relator_ne_hubWord_of_bandStep {Z : Set S.Gen} {c : D.Cell} {x x' : D.Dart}
    (h : D.BandStep Z c x x') : D.relator c ≠ hubWord S := by
  intro he
  have hsign : ∀ z ∈ D.cellDarts c, (D.label z).2 = !(!D.inverted c) := by
    intro z hz
    have hm : D.label z ∈ signedWord (D.relator c) (!D.inverted c) := by
      rw [← D.cellDarts_label c]
      exact List.mem_map_of_mem hz
    rw [he] at hm
    exact sign_of_mem_signedWord hubWord_pos hm
  have h1 := hsign _ h.mem
  have h2 := hsign _ h.mem'
  rw [sign_edge] at h1
  rw [h.sign] at h2
  rw [h2] at h1
  cases hb : D.inverted c <;> simp [hb] at h1

/-- Over `G(S)` and `G_Ω(S)`, every cell of a q-band is a `(θ, q)`-cell. -/
theorem IsQBand.isTQCell_gΩ (hP : P.rels ⊆ gΩRels S Ω) (hB : IsQBand D m cell y) (i : Fin m) :
    IsTQCell D (cell i) := by
  have hs := hB.step i
  rcases hP (D.relator_mem (cell i)) with hr | hr
  · exact isTQCell_of_mem_mΩRels hr hs.mem' hs.isZ'
  · exact absurd hr (relator_ne_hubWord_of_bandStep hs)

/-- Over `G(S)` and `G_Ω(S)`, every cell of a θ-band is a `(θ, q)`-cell or a `(θ, a)`-cell. -/
theorem IsTBand.isTQCell_or_isTACell_gΩ (hP : P.rels ⊆ gΩRels S Ω) (hB : IsTBand D m cell y)
    (i : Fin m) : IsTQCell D (cell i) ∨ IsTACell D (cell i) := by
  have hs := hB.step i
  rcases hP (D.relator_mem (cell i)) with hr | hr
  · exact isTQCell_or_isTACell_of_mem_mΩRels hr hs.mem' hs.isZ'
  · exact absurd hr (relator_ne_hubWord_of_bandStep hs)

end Hub

end SDiagram

end

end BurnsideDehn
