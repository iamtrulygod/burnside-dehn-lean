/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrRedCell

/-!
# The sides of a θ-band are not freely trivial

The plain side of the θ-band of a step `V → V · ρ` is the written-out form `gSpell V` of an
admissible word, which is freely reduced (`SDiagram.isReduced_gSpell`). The other side replaces
each letter `x` by `decoLetter x`; the homomorphism `SDiagram.undeco` undoes this replacement
(`SDiagram.undeco_flatMap`). So the part of either side along any nonempty run of consecutive
cells is not freely trivial, and `SDiagram.band_mirror_false` excludes the configurations that
mirror cells of one band would produce.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R}

/-! ### The plain side is reduced -/

section Reduced

variable (S) in
/-- The generator of `M(S)` of a letter of an S-machine word. -/
def gGen : Q ⊕ Y → S.Gen := Sum.elim Sum.inl fun a => Sum.inr (Sum.inl a)

lemma gGen_injective : Function.Injective (gGen S) := by
  rintro (a | a) (b | b) h <;> simp_all [gGen]

variable [DecidableEq Y]

lemma gSpell_eq_map (V : SMachineEmulation.Word Q Y) :
    gSpell S V = V.spell.map fun p => (gGen S p.1, p.2) := by
  unfold gSpell
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨a | a, b⟩ := p <;> rfl

/-- The written-out form of an admissible word is freely reduced. -/
lemma isReduced_gSpell {V : SMachineEmulation.Word Q Y} (hV : S.toHardware.Admissible V) :
    FreeGroup.IsReduced (gSpell S V) := by
  rw [gSpell_eq_map]
  exact isReduced_map gGen_injective (S.toHardware.isReduced_spell hV)

end Reduced

/-! ### Undoing the other side -/

section Undeco

variable [DecidableEq Y]

open Classical in
/-- On generators: the state letter `q' = ρ.tgt k` goes back to `ω_k⁻¹ q α_{k+1}⁻¹` with
`q = ρ.src k`; the other generators are fixed. -/
def undecoGen (ρ : Rule S.toHardware) : S.Gen → FreeGroup S.Gen
  | Sum.inl q => if q = ρ.tgt (S.part q) then
      (S.aHom (ρ.ω (S.part q)))⁻¹ * FreeGroup.of (Sum.inl (ρ.src (S.part q))) *
        (S.aHom (ρ.α (S.part q + 1)))⁻¹
    else FreeGroup.of (Sum.inl q)
  | Sum.inr g => FreeGroup.of (Sum.inr g)

/-- **Undoing the other side of a band of `ρ`.** -/
def undeco (ρ : Rule S.toHardware) : FreeGroup S.Gen →* FreeGroup S.Gen :=
  FreeGroup.lift (undecoGen ρ)

omit [DecidableEq Y] in
lemma undeco_aHom (ρ : Rule S.toHardware) (z : FreeGroup Y) : undeco ρ (S.aHom z) = S.aHom z := by
  have h : (undeco ρ).comp S.aHom = S.aHom := FreeGroup.ext_hom _ _ fun a => by
    simp [undeco, undecoGen, SMachine.aHom]
  exact DFunLike.congr_fun h z

lemma mk_letter {X : Type*} (g : X) (b : Bool) :
    FreeGroup.mk [(g, b)] = cond b (FreeGroup.of g) (FreeGroup.of g)⁻¹ := by
  cases b
  · rw [Bool.cond_false, FreeGroup.of, FreeGroup.inv_mk]
    rfl
  · rfl

omit [DecidableEq Y] in
lemma undeco_mk_letter (ρ : Rule S.toHardware) (g : S.Gen) (b : Bool) :
    undeco ρ (FreeGroup.mk [(g, b)]) = cond b (undecoGen ρ g) (undecoGen ρ g)⁻¹ := by
  rw [mk_letter]
  cases b <;> simp [undeco]

lemma mk_decoLetter_q (ρ : Rule S.toHardware) (q : Q) (ε : Bool) :
    FreeGroup.mk (decoLetter S ρ (Sum.inl q, ε)) =
      S.aHom (ρ.before (q, ε)) * FreeGroup.mk [stLetter S (ρ.move (q, ε))] *
        S.aHom (ρ.after (q, ε)) := by
  show FreeGroup.mk (aWord S (ρ.before (q, ε)) ++ stLetter S (ρ.move (q, ε)) ::
    aWord S (ρ.after (q, ε))) = _
  rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_aWord, mk_aWord,
    mul_assoc]

/-- `undeco` turns the other side of a cell back into its plain side. -/
lemma undeco_deco (ρ : Rule S.toHardware) {x : S.Gen × Bool} {i j : Fin (S.N + 1)}
    (hx : BandLetter S ρ x i j) : undeco ρ (FreeGroup.mk (decoLetter S ρ x)) = FreeGroup.mk [x] := by
  rcases hx with ⟨a, b, rfl, -, -, -⟩ | ⟨q, ε, rfl, hq, -, -⟩
  · rw [decoLetter_aLetter]
    show undeco ρ (FreeGroup.mk [(Sum.inr (Sum.inl a), b)]) = _
    rw [undeco_mk_letter, mk_letter]
    rfl
  · have ht : S.part (ρ.tgt (S.part q)) = S.part q := ρ.part_tgt _
    have hg : undecoGen ρ (Sum.inl (ρ.tgt (S.part q))) =
        (S.aHom (ρ.ω (S.part q)))⁻¹ * FreeGroup.of (Sum.inl q) *
          (S.aHom (ρ.α (S.part q + 1)))⁻¹ := by
      simp only [undecoGen, ht, ite_true]
      rw [← hq]
    show undeco ρ (FreeGroup.mk (decoLetter S ρ (Sum.inl q, ε))) = FreeGroup.mk [(Sum.inl q, ε)]
    rw [mk_decoLetter_q, map_mul, map_mul, undeco_aHom, undeco_aHom]
    have hm : stLetter S (ρ.move (q, ε)) = (Sum.inl (ρ.tgt (S.part q)), ε) := rfl
    rw [hm, undeco_mk_letter, hg, mk_letter]
    cases ε
    · simp only [Rule.before, Rule.after, Bool.cond_false, map_inv]
      group
    · simp only [Rule.before, Rule.after, Bool.cond_true]
      group

/-- `undeco` turns the other side of a run of cells back into its plain side. -/
lemma undeco_flatMap (ρ : Rule S.toHardware) :
    ∀ M : List (S.Gen × Bool), (∀ x ∈ M, ∃ i j, BandLetter S ρ x i j) →
      undeco ρ (FreeGroup.mk (M.flatMap (decoLetter S ρ))) = FreeGroup.mk M
  | [], _ => by rw [List.flatMap_nil, ← FreeGroup.one_eq_mk, map_one]
  | x :: M, h => by
    obtain ⟨i, j, hx⟩ := h x List.mem_cons_self
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, undeco_deco ρ hx,
      undeco_flatMap ρ M fun y hy => h y (List.mem_cons_of_mem _ hy), FreeGroup.mul_mk]
    rfl

end Undeco

/-! ### Runs of cells of a band -/

section Runs

variable [DecidableEq Y]

lemma map_range_getD {α : Type*} (L : List α) (dflt : α) {a p : ℕ} (h : a + p ≤ L.length) :
    ((List.range p).map fun k => a + k).map (fun t => L.getD t dflt) = (L.drop a).take p := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem]

lemma bandLetter_of_mem {ρ : Rule S.toHardware} {V : SMachineEmulation.Word Q Y} (hV : ρ.Admits V)
    {x : S.Gen × Bool} (hx : x ∈ gSpell S V) : ∃ i j, BandLetter S ρ x i j := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨_, _, ((chain_gSpell ρ V hV).getElem k hk).1⟩

/-- **The configurations of mirror cells in one band are impossible.** In the band of `ρ` along
`gSpell V` (`V` admitted by `ρ`), with side `cond t [x] (decoLetter x)`, two cells `a < b` whose
plain letters are inverse and whose side between them is freely trivial do not exist. -/
theorem band_mirror_false {ρ : Rule S.toHardware} {V : SMachineEmulation.Word Q Y}
    (hV : ρ.Admits V) (t : Bool) (dflt : S.Gen × Bool) {a b : ℕ} (hab : a < b)
    (hb : b < (gSpell S V).length)
    (hinv : (gSpell S V)[b] = invLetter ((gSpell S V)[a]'(by omega)))
    (hmid : FreeGroup.mk (((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap
      fun k => cond t [(gSpell S V).getD k dflt] (decoLetter S ρ ((gSpell S V).getD k dflt))) = 1) :
    False := by
  classical
  have hred : FreeGroup.IsReduced (gSpell S V) := isReduced_gSpell hV.1
  rcases Nat.lt_or_ge (a + 1) b with hlt | hge
  · -- a nonempty run between the two cells
    have hMne : ((gSpell S V).drop (a + 1)).take (b - (a + 1)) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hMred : FreeGroup.IsReduced (((gSpell S V).drop (a + 1)).take (b - (a + 1))) :=
      hred.infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    have hMmk := mk_ne_one_of_isReduced hMred hMne
    have e : (((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap
        fun k => cond t [(gSpell S V).getD k dflt] (decoLetter S ρ ((gSpell S V).getD k dflt))) =
        (((gSpell S V).drop (a + 1)).take (b - (a + 1))).flatMap
          fun x => cond t [x] (decoLetter S ρ x) := by
      rw [← map_range_getD (gSpell S V) dflt (by omega)]
      simp only [List.flatMap_map]
    rw [e] at hmid
    cases t
    · have hu := undeco_flatMap ρ (((gSpell S V).drop (a + 1)).take (b - (a + 1))) fun x hx =>
        bandLetter_of_mem hV (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      simp only [Bool.cond_false] at hmid
      rw [hmid, map_one] at hu
      exact hMmk hu.symm
    · simp only [Bool.cond_true, List.flatMap_singleton'] at hmid
      exact hMmk hmid
  · -- two consecutive cells
    obtain rfl : b = a + 1 := by omega
    have h2 : ((gSpell S V).drop a).take 2 = [(gSpell S V)[a], (gSpell S V)[a + 1]] := by
      refine List.ext_getElem (by simp; omega) fun k h1 h3 => ?_
      have hk : k < 2 := by simpa using h3
      interval_cases k <;> simp
    have hr : FreeGroup.IsReduced [(gSpell S V)[a], (gSpell S V)[a + 1]] := by
      rw [← h2]
      exact hred.infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    have hc := (List.isChain_cons_cons.mp hr).1
    rw [hinv] at hc
    have := hc rfl
    simp [invLetter] at this

end Runs

end SDiagram

end

end BurnsideDehn
