/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrStrip

/-!
# One θ-band as a diagram

For a word `V` admitted by a positive rule `r`, we build the θ-band of the proof of Lemma 7.3 of
W25 (Lemma 6.3 of W20) as a strip of cells over `M(S)`: one cell for every letter `x` of the
written-out word `gSpell V`, a `(θ, q)`-cell for a state letter and a `(θ, a)`-cell for a tape
letter. The plain side of the cell carries `x`, the other side `decoLetter x`; the sign `s`
chooses whether the plain side is the top (`s = false`, the band of `r`) or the bottom
(`s = true`, the band of `r⁻¹`) in the conventions of `IsBand`.

## Main results

* `SDiagram.bandSpec`: the data of the cell of a letter.
* `SDiagram.bandSpec_ok`: the cell exists (its contour is a rotation of a relator of `M(S)`).
* `SDiagram.chain_gSpell`: along `gSpell V`, the right `θ`-index of each letter is the left one of
  the next.
* `SDiagram.flatMap_decoLetter_gSpell`: the other side spells `V · r` between two tape words.
* `SDiagram.exists_band`: the band as a strip of `‖V‖` cells.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Spec

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- The index of the `θ`-letter on the left of the cell of a band whose plain side is `x`. -/
def lIdx : S.Gen × Bool → Fin (S.N + 1)
  | (Sum.inl q, ε) => startIdx S (q, ε)
  | (Sum.inr (Sum.inl a), _) => S.sec a
  | (Sum.inr (Sum.inr t), _) => t.2

/-- The index of the `θ`-letter on the right of the cell of a band whose plain side is `x`. -/
def rIdx : S.Gen × Bool → Fin (S.N + 1)
  | (Sum.inl q, ε) => endIdx S (q, ε)
  | (Sum.inr (Sum.inl a), _) => S.sec a
  | (Sum.inr (Sum.inr t), _) => t.2

/-- The relator of the cell of a band of the rule `r` with plain side `x`. -/
def bandRel (r : R) : S.Gen → Word S.Gen
  | Sum.inl q => thetaQWord S r (S.part q)
  | Sum.inr (Sum.inl a) => thetaAWord S r (S.sec a) a
  | Sum.inr (Sum.inr _) => []

/-- The orientation of the cell of a band of sign `s` with plain side `x`. -/
def bandInv (s : Bool) : S.Gen × Bool → Bool
  | (Sum.inl _, ε) => !(xor ε s)
  | (Sum.inr _, b) => xor b s

/-- The data of the cell of a band of the positive rule `r` and sign `s` whose plain side carries
the letter `x`: its left dart carries `θ_i^{-s}`, its right dart `θ_j^{s}`, and the plain side is
the top for `s = false` and the bottom for `s = true`. -/
def bandSpec (r : R) (s : Bool) (x : S.Gen × Bool) : CellSpec S.Gen where
  tl := tLetter S r (lIdx S x) (!s)
  tr := tLetter S r (rIdx S x) s
  B := cond s [x] (decoLetter S (S.rule r) x)
  T := cond s (decoLetter S (S.rule r) x) [x]
  rel := bandRel S r x.1
  inv := bandInv S s x

end Spec

section SpecOk

variable {S : SMachine Q Y R} [DecidableEq Y]

omit [DecidableEq Y] in
lemma invRev_cons_pair {X : Type*} (g : X) (b : Bool) (L : List (X × Bool)) :
    FreeGroup.invRev ((g, b) :: L) = FreeGroup.invRev L ++ [(g, !b)] := by
  simp [FreeGroup.invRev]

/-- **The cell of a letter exists**: its relator is a relator of `M(S)` and its contour is a
rotation of the relator (or its inverse). -/
theorem bandSpec_ok {r : R} (s : Bool) {x : S.Gen × Bool}
    (h : BandLetter S (S.rule r) x (lIdx S x) (rIdx S x)) :
    (bandSpec S r s x).rel ∈ mRels S ∧ (bandSpec S r s x).rel ≠ [] ∧
      signedWord (bandSpec S r s x).rel (bandSpec S r s x).inv ~r (bandSpec S r s x).contour := by
  rcases h with ⟨a, b, rfl, ha, -, -⟩ | ⟨q, ε, rfl, hq, -, -⟩
  · refine ⟨thetaAWord_mem_mRels S ⟨ha, rfl⟩, by simp [bandSpec, bandRel, aLetter, thetaAWord],
      ?_⟩
    cases b <;> cases s
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, q = (S.rule r).src k := ⟨_, hq⟩
    have hk : S.part ((S.rule r).src k) = k := (S.rule r).part_src k
    refine ⟨thetaQWord_mem_mRels S r _, by simp [bandSpec, bandRel, qLetter, thetaQWord], ?_⟩
    have hR : thetaQWord S r k = (Sum.inl ((S.rule r).src k), true) ::
        (Sum.inr (Sum.inr (r, k + 1)), true) ::
          (FreeGroup.invRev (aWord S ((S.rule r).α (k + 1))) ++
            (Sum.inl ((S.rule r).tgt k), false) ::
              (FreeGroup.invRev (aWord S ((S.rule r).ω k)) ++
                [(Sum.inr (Sum.inr (r, k)), false)])) := by
      simp only [thetaQWord, aWord_inv]
      rfl
    have hRi : FreeGroup.invRev (thetaQWord S r k) = (Sum.inr (Sum.inr (r, k)), true) ::
        (aWord S ((S.rule r).ω k) ++ (Sum.inl ((S.rule r).tgt k), true) ::
          (aWord S ((S.rule r).α (k + 1)) ++
            [(Sum.inr (Sum.inr (r, k + 1)), false), (Sum.inl ((S.rule r).src k), false)])) := by
      rw [hR]
      simp only [invRev_cons_pair, FreeGroup.invRev_append, FreeGroup.invRev_invRev,
        FreeGroup.invRev_empty, List.append_assoc, List.cons_append,
        List.nil_append, Bool.not_true, Bool.not_false]
    have hd1 : decoLetter S (S.rule r) (Sum.inl ((S.rule r).src k), true) =
        aWord S ((S.rule r).ω k) ++ (Sum.inl ((S.rule r).tgt k), true) ::
          aWord S ((S.rule r).α (k + 1)) := decoLetter_src (S := S) r k true
    have hd0 : decoLetter S (S.rule r) (Sum.inl ((S.rule r).src k), false) =
        FreeGroup.invRev (aWord S ((S.rule r).α (k + 1))) ++ (Sum.inl ((S.rule r).tgt k), false) ::
          FreeGroup.invRev (aWord S ((S.rule r).ω k)) := by
      rw [← aWord_inv, ← aWord_inv]
      exact decoLetter_src (S := S) r k false
    cases ε <;> cases s <;>
      simp only [qLetter, bandSpec, bandRel, bandInv, CellSpec.contour, lIdx, rIdx, startIdx,
        endIdx, hk, hd1, hd0, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, signedWord_true,
        signedWord_false, invLetter, tLetter, invRev_cons_pair, FreeGroup.invRev_append,
        FreeGroup.invRev_invRev, FreeGroup.invRev_empty, List.cons_append, List.append_assoc,
        List.nil_append, hR]
    · -- `ε = -1`, `s = false`
      convert List.isRotated_append (l := (Sum.inr (Sum.inr (r, k)), true) ::
        (aWord S ((S.rule r).ω k) ++ (Sum.inl ((S.rule r).tgt k), true) ::
          aWord S ((S.rule r).α (k + 1))))
        (l' := [(Sum.inr (Sum.inr (r, k + 1)), false), (Sum.inl ((S.rule r).src k), false)])
        using 1 <;>
        simp only [List.cons_append, List.append_assoc, List.nil_append]
    · -- `ε = -1`, `s = true`
      convert List.isRotated_append (l := [(Sum.inl ((S.rule r).src k), true)])
        (l' := (Sum.inr (Sum.inr (r, k + 1)), true) ::
          (FreeGroup.invRev (aWord S ((S.rule r).α (k + 1))) ++
            (Sum.inl ((S.rule r).tgt k), false) ::
              (FreeGroup.invRev (aWord S ((S.rule r).ω k)) ++
                [(Sum.inr (Sum.inr (r, k)), false)]))) using 1 <;>
        simp only [List.cons_append, List.append_assoc, List.nil_append]
    · -- `ε = 1`, `s = false`
      convert List.isRotated_append (l := (Sum.inl ((S.rule r).src k), true) ::
          (Sum.inr (Sum.inr (r, k + 1)), true) ::
            (FreeGroup.invRev (aWord S ((S.rule r).α (k + 1))) ++
              (Sum.inl ((S.rule r).tgt k), false) ::
                FreeGroup.invRev (aWord S ((S.rule r).ω k))))
        (l' := [(Sum.inr (Sum.inr (r, k)), false)]) using 1 <;>
        simp only [List.cons_append, List.append_assoc, List.nil_append]
    · -- `ε = 1`, `s = true`
      exact List.IsRotated.refl _

end SpecOk

/-! ### The letters along a written-out word -/

section Chain

variable {S : SMachine Q Y R} [DecidableEq Y]

/-- `BChain ρ i L j`: the letters of `L` are plain sides of cells of a band of `ρ`, the first one
entered through a `θ`-edge of index `i`, each one left through the index at which the next one is
entered, and the last one left through index `j`. -/
def BChain (ρ : Rule S.toHardware) : Fin (S.N + 1) → Word S.Gen → Fin (S.N + 1) → Prop
  | i, [], j => i = j
  | i, x :: L, j => lIdx S x = i ∧ BandLetter S ρ x (lIdx S x) (rIdx S x) ∧ BChain ρ (rIdx S x) L j

omit [DecidableEq Y] in
lemma BChain.append {ρ : Rule S.toHardware} {i j k : Fin (S.N + 1)} :
    ∀ {L₁ L₂ : Word S.Gen}, BChain ρ i L₁ j → BChain ρ j L₂ k → BChain ρ i (L₁ ++ L₂) k
  | [], _, h₁, h₂ => by cases h₁; exact h₂
  | _ :: _, _, ⟨h1, h2, h3⟩, h₂ => ⟨h1, h2, BChain.append h3 h₂⟩

omit [DecidableEq Y] in
lemma bChain_aWordOf {ρ : Rule S.toHardware} {k : Fin (S.N + 1)} :
    ∀ u : List (Y × Bool), (∀ p ∈ u, p.1 ∈ ρ.dom ∩ S.Ys k) → BChain ρ k (aWordOf S u) k
  | [], _ => rfl
  | p :: u, hu => by
    have hp := hu p List.mem_cons_self
    have hs : S.sec p.1 = k := hp.2
    refine ⟨hs, Or.inl ⟨p.1, p.2, rfl, hp.1, rfl, rfl⟩, ?_⟩
    change BChain ρ (S.sec p.1) (aWordOf S u) k
    rw [hs]
    exact bChain_aWordOf u fun q hq => hu q (List.mem_cons_of_mem _ hq)

omit [DecidableEq Y] in
lemma bChain_stLetter {ρ : Rule S.toHardware} {l : Q × Bool} (hl : l.1 = ρ.src (S.part l.1)) :
    BChain ρ (startIdx S l) [stLetter S l] (endIdx S l) := by
  obtain ⟨q, ε⟩ := l
  exact ⟨rfl, Or.inr ⟨q, ε, rfl, hl, rfl, rfl⟩, rfl⟩

/-- The letters of the written-out form of a word admitted by `ρ` form a chain of plain sides. -/
theorem chain_gSpell (ρ : Rule S.toHardware) : ∀ V : SMachineEmulation.Word Q Y, ρ.Admits V →
    BChain ρ (startIdx S (V.l 0)) (gSpell S V) (endIdx S (V.l (Fin.last V.s))) := by
  refine word_induction (fun l h => ?_) (fun l x W ih h => ?_)
  · rw [gSpell_singleWord]
    exact bChain_stLetter (h.2.1 0)
  · obtain ⟨hs, hl, hx, hW⟩ := admits_of_consWord h
    obtain ⟨hidx, hxs⟩ := isSector_idx hs
    rw [gSpell_consWord, consWord_l_zero, consWord_l_last, ← List.singleton_append]
    refine (bChain_stLetter hl).append (BChain.append (j := endIdx S l) ?_ ?_)
    · exact bChain_aWordOf _ fun p hp =>
        (mem_wordsOver_iff.mp (mem_wordsOver_inter.mpr ⟨hx, hxs⟩)) p hp
    · rw [← hidx]
      exact ih hW

omit [DecidableEq Y] in
lemma BChain.getElem {ρ : Rule S.toHardware} :
    ∀ {i j : Fin (S.N + 1)} {L : Word S.Gen}, BChain ρ i L j → ∀ k (hk : k < L.length),
      BandLetter S ρ L[k] (lIdx S L[k]) (rIdx S L[k]) ∧
        (k = 0 → lIdx S L[k] = i) ∧ (k + 1 = L.length → rIdx S L[k] = j) ∧
        ∀ hk' : k + 1 < L.length, rIdx S L[k] = lIdx S L[k + 1]
  | _, _, [], _, k, hk => absurd hk (by simp)
  | i, j, x :: L, ⟨h1, h2, h3⟩, k, hk => by
    rcases k with _ | k
    · refine ⟨h2, fun _ => h1, fun e => ?_, fun hk' => ?_⟩
      · have hL : L.length = 0 := by simp only [List.length_cons] at e; omega
        rw [List.length_eq_zero_iff] at hL
        subst hL
        exact h3
      · cases L with
        | nil => simp at hk'
        | cons y L => exact h3.1.symm
    · obtain ⟨g1, -, g3, g4⟩ := BChain.getElem h3 k (by simpa using hk)
      exact ⟨g1, fun e => absurd e (by omega), fun e => g3 (by simpa using e), fun hk' => g4 _⟩

end Chain

/-! ### The other side of the band -/

section Deco

variable {S : SMachine Q Y R} [DecidableEq Y]

lemma flatMap_decoLetter_aWordOf (ρ : Rule S.toHardware) :
    ∀ u : List (Y × Bool), (aWordOf S u).flatMap (decoLetter S ρ) = aWordOf S u
  | [] => rfl
  | p :: u => by
    change decoLetter S ρ (aLetter S p.1 p.2) ++ (aWordOf S u).flatMap (decoLetter S ρ) = _
    rw [flatMap_decoLetter_aWordOf ρ u, decoLetter_aLetter]
    rfl

/-- **The other side of a band**: replacing every letter of `gSpell V` by its other side gives
`u M v`, where `u`, `v` are the tape words the rule writes on the left of the first and on the
right of the last state letter, and `M` spells `V · ρ`. -/
theorem flatMap_decoLetter_gSpell (ρ : Rule S.toHardware) : ∀ V : SMachineEmulation.Word Q Y,
    ∃ M, Spells S M (ρ.apply V) ∧ (gSpell S V).flatMap (decoLetter S ρ) =
      aWord S (ρ.before (V.l 0)) ++ M ++ aWord S (ρ.after (V.l (Fin.last V.s))) := by
  refine word_induction (fun l => ?_) (fun l x W ih => ?_)
  · refine ⟨[stLetter S (ρ.move l)], ?_, ?_⟩
    · rw [apply_singleWord]; exact Spells.single _
    · rw [gSpell_singleWord]
      obtain ⟨q, ε⟩ := l
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stLetter, qLetter,
        decoLetter, List.append_assoc, List.singleton_append]
      rfl
  · obtain ⟨M, hM, hd⟩ := ih
    refine ⟨stLetter S (ρ.move l) :: (aWordOf S ((ρ.after l).toWord ++ x.toWord ++
      (ρ.before (W.l 0)).toWord) ++ M), ?_, ?_⟩
    · rw [apply_consWord]
      have h := Spells.cons (S := S) (ρ.move l)
        ((ρ.after l).toWord ++ x.toWord ++ (ρ.before (W.l 0)).toWord) hM
      convert h using 2
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord,
        FreeGroup.mk_toWord]
    · rw [gSpell_consWord, consWord_l_zero, consWord_l_last, List.flatMap_cons,
        List.flatMap_append, hd]
      unfold aWord
      rw [flatMap_decoLetter_aWordOf]
      obtain ⟨q, ε⟩ := l
      simp only [stLetter, qLetter, decoLetter, aWord, aWordOf_append, List.append_assoc,
        List.cons_append]

end Deco

/-! ### The band -/

section Band

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}

lemma ofFn_getD_eq_map {α β : Type*} {L : List α} {m : ℕ} (hm : L.length = m + 1) (d : α)
    (f : α → β) : List.ofFn (fun i : Fin (m + 1) => f (L.getD i d)) = L.map f := by
  refine List.ext_getElem (by simp [hm]) fun n h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map]
  rw [List.getD_eq_getElem]

/-- The cells of the band of the positive rule `r` and sign `s` along the word `L`. -/
def bandσ (S : SMachine Q Y R) (r : R) (s : Bool) (L : Word S.Gen)
    (d : S.Gen × Bool) : ℕ → CellSpec S.Gen :=
  fun k => bandSpec S r s (L.getD k d)

/-- **One θ-band** (the band of the proof of Lemma 7.3 of W25): for a word `V` admitted by the
positive rule `r`, a strip of `‖V‖` cells over any presentation containing the relators of
`M(S)`, the `k`-th cell with plain side the `k`-th letter of `gSpell V`. -/
theorem exists_band (hrels : mRels S ⊆ P.rels) (r : R) (s : Bool) {V : SMachineEmulation.Word Q Y}
    (hV : (S.rule r).Admits V) (m : ℕ) (hm : (gSpell S V).length = m + 1) (d : S.Gen × Bool) :
    ∃ (v : Word S.Gen) (D : Diagram P v) (c : ℕ → D.Cell) (lt rt : ℕ → D.Dart)
      (Bs Ts : ℕ → List D.Dart), IsStrip D (m + 1) (bandσ S r s (gSpell S V) d) c lt rt Bs Ts ∧
        D.Rim (stripRim (m + 1) lt rt Bs Ts) ∧ D.area = m + 1 := by
  have hc := (chain_gSpell (S.rule r) V hV).getElem
  refine exists_strip _ m (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : i < (gSpell S V).length := by omega
    have h := bandSpec_ok (r := r) s (hc i hi').1
    simp only [bandσ, List.getD_eq_getElem _ _ hi']
    exact ⟨hrels h.1, h.2⟩
  · have hi' : i + 1 < (gSpell S V).length := by omega
    simp only [bandσ, bandSpec, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by omega :
      i < (gSpell S V).length), (hc i (by omega)).2.2.2 hi']
    cases s <;> rfl

end Band

end SDiagram

end

end BurnsideDehn
