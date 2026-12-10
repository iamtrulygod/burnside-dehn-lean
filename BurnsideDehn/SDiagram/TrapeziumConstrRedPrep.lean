/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrPrep

/-!
# The θ-band of one step, with its plain word

`SDiagram.exists_prepBand'` is `SDiagram.exists_prepBand` together with the word whose written-out
form is the plain side of the band, and the places of the four pieces of the contour on the
sides of the band.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Prep

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}

/-- **The θ-band of one step**, cut into the four pieces of its contour (`exists_prepBand`), with
the plain word of the band and the places of the four pieces on its sides. -/
theorem exists_prepBand' (hrels : mRels S ⊆ P.rels) (θ : R × Bool)
    {V : SMachineEmulation.Word Q Y} (hθ : (S.rl θ).Admits V) :
    ∃ (v : Word S.Gen) (D : Diagram P v) (m : ℕ) (σ : ℕ → CellSpec S.Gen) (c : ℕ → D.Cell)
      (lt rt : ℕ → D.Dart) (Bs Ts : ℕ → List D.Dart) (Lp TN Rp BN : List D.Dart),
      IsStrip D (m + 1) σ c lt rt Bs Ts ∧ BandFacts S m σ θ V ((S.rl θ).apply V) ∧
      m + 1 ≤ max V.len ((S.rl θ).apply V).len ∧ D.area = m + 1 ∧
      D.Rim (Lp ++ TN ++ Rp ++ BN) ∧
      TN.map (fun x => invLetter (D.label x)) =
        trimQ S (List.ofFn fun i : Fin (m + 1) => (σ i).T).flatten ∧
      BN.map (fun x => invLetter (D.label x)) =
        FreeGroup.invRev (trimQ S (List.ofFn fun i : Fin (m + 1) => (σ i).B).flatten) ∧
      (∀ d ∈ TN.head?, d ∈ Ts 0) ∧ (∀ d ∈ TN.getLast?, d ∈ Ts m) ∧
      (∀ d ∈ BN.getLast?, d ∈ Bs 0 ∧ isQ S (D.label d).1 = true) ∧
      (∀ d ∈ BN.head?, d ∈ Bs m ∧ isQ S (D.label d).1 = true) ∧
      (∃ V₀ : SMachineEmulation.Word Q Y, (S.rule θ.1).Admits V₀ ∧
        (gSpell S V₀).length = m + 1 ∧
        σ = bandσ S θ.1 (!θ.2) (gSpell S V₀) (stLetter S (V₀.l 0))) ∧
      (∃ BA BB TA TB : List D.Dart, (List.range (m + 1)).flatMap Bs = BA ++ BN.reverse ++ BB ∧
        (List.range (m + 1)).flatMap (fun i => (Ts i).reverse) = TA ++ TN ++ TB ∧
        Lp = BA.reverse ++ lt 0 :: TA ∧ Rp = TB ++ rt m :: BB.reverse) := by
  obtain ⟨r, b⟩ := θ
  -- the plain side and the sign
  obtain ⟨V₀, hV₀, hlen, hTop, hBot⟩ : ∃ V₀ : SMachineEmulation.Word Q Y, (S.rule r).Admits V₀ ∧
      V₀.len ≤ max V.len ((S.rl (r, b)).apply V).len ∧
      (b = true → V₀ = V) ∧ (b = false → V₀ = (S.rl (r, b)).apply V) := by
    cases b
    · refine ⟨(S.rl (r, false)).apply V, ?_, le_max_right _ _, by simp, fun _ => rfl⟩
      have h := hθ.apply
      simp only [SMachine.rl_false, inv_inv] at h
      exact h
    · exact ⟨V, hθ, le_max_left _ _, fun _ => rfl, by simp⟩
  obtain ⟨m, hm⟩ : ∃ m, (gSpell S V₀).length = m + 1 :=
    ⟨(gSpell S V₀).length - 1, by rw [length_gSpell]; have := len_pos V₀; omega⟩
  obtain ⟨M, hM, hdeco⟩ := flatMap_decoLetter_gSpell (S.rule r) V₀
  obtain ⟨v, D, c, lt, rt, Bs, Ts, hS, hR, ha⟩ :=
    exists_band hrels r (!b) hV₀ m hm (stLetter S (V₀.l 0))
  have hσ : ∀ i, bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i =
      bandSpec S r (!b) ((gSpell S V₀).getD i (stLetter S (V₀.l 0))) := fun i => rfl
  -- the first and the last letter of the plain side
  have hL0 : (gSpell S V₀).getD 0 (stLetter S (V₀.l 0)) = stLetter S (V₀.l 0) := by
    have h := (spells_gSpell S V₀).head?
    rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h]
    rfl
  have hLm : (gSpell S V₀).getD m (stLetter S (V₀.l 0)) =
      stLetter S (V₀.l (Fin.last V₀.s)) := by
    have h := (spells_gSpell S V₀).getLast?
    rw [List.getLast?_eq_getElem?, hm, Nat.add_sub_cancel] at h
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  -- the two sides
  have hTw : (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).T).flatten =
      cond (!b) ((gSpell S V₀).flatMap (decoLetter S (S.rule r))) (gSpell S V₀) := by
    simp only [hσ, bandSpec]
    rw [ofFn_getD_eq_map hm _ (fun x => cond (!b) (decoLetter S (S.rule r) x) [x])]
    cases b
    · rfl
    · exact List.flatMap_singleton' _
  have hBw : (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).B).flatten =
      cond (!b) (gSpell S V₀) ((gSpell S V₀).flatMap (decoLetter S (S.rule r))) := by
    simp only [hσ, bandSpec]
    rw [ofFn_getD_eq_map hm _ (fun x => cond (!b) [x] (decoLetter S (S.rule r) x))]
    cases b
    · exact List.flatMap_singleton' _
    · rfl
  have hnoq : ∀ (z : FreeGroup Y), ∀ p ∈ aWord S z, isQ S p.1 = false :=
    fun z p hp => isQ_aWordOf S hp
  have hTs : Spells S (trimQ S (cond (!b) ((gSpell S V₀).flatMap (decoLetter S (S.rule r)))
      (gSpell S V₀))) V := by
    cases b
    · rw [Bool.not_false, Bool.cond_true, hdeco, trimQ_eq_of_spells (hnoq _) (hnoq _) hM]
      have e : (S.rule r).apply V₀ = V := by
        rw [hBot rfl]
        simpa using hθ.inv_apply_apply
      rw [e] at hM
      exact hM
    · rw [Bool.not_true, Bool.cond_false, trimQ_of_spells (spells_gSpell S V₀), hTop rfl]
      exact spells_gSpell S V
  have hBs : Spells S (trimQ S (cond (!b) (gSpell S V₀)
      ((gSpell S V₀).flatMap (decoLetter S (S.rule r))))) ((S.rl (r, b)).apply V) := by
    cases b
    · rw [Bool.not_false, Bool.cond_true, trimQ_of_spells (spells_gSpell S V₀), ← hBot rfl]
      exact spells_gSpell S V₀
    · rw [Bool.not_true, Bool.cond_false, hdeco, trimQ_eq_of_spells (hnoq _) (hnoq _) hM]
      rw [hTop rfl] at hM
      exact hM
  -- the cells at the two ends
  have hends : ∀ l : Q × Bool,
      (∃ u a u', (bandSpec S r (!b) (stLetter S l)).T = aWordOf S u ++ a :: aWordOf S u' ∧
        isQ S a.1 = true) ∧
      (∃ u a u', (bandSpec S r (!b) (stLetter S l)).B = aWordOf S u ++ a :: aWordOf S u' ∧
        isQ S a.1 = true) := by
    intro l
    cases b
    · exact ⟨⟨_, _, _, decoLetter_stLetter _ l, rfl⟩, ⟨[], _, [], rfl, rfl⟩⟩
    · exact ⟨⟨[], _, [], rfl, rfl⟩, ⟨_, _, _, decoLetter_stLetter _ l, rfl⟩⟩
  obtain ⟨⟨u₀, a₀, u₀', hT0, ha₀⟩, ⟨w₀, b₀, w₀', hB0, hb₀⟩⟩ := hends (V₀.l 0)
  obtain ⟨⟨u₁, a₁, u₁', hT1, ha₁⟩, ⟨w₁, b₁, w₁', hB1, hb₁⟩⟩ := hends (V₀.l (Fin.last V₀.s))
  have hTi : ∀ i < m + 1, ((Ts i).reverse).map (fun x => invLetter (D.label x)) =
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).T := by
    intro i hi
    rw [← (hS.shape i hi).top, ← invRev_reverse_map, List.reverse_reverse]
  have hBi : ∀ i < m + 1, (Bs i).map D.label =
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).B :=
    fun i hi => (hS.shape i hi).bot
  obtain ⟨TA, TN, TB, hDt, hTA, hTB, hTNh, hTNl⟩ := exists_trim_split
    (fun x => invLetter (D.label x)) m (fun i => (Ts i).reverse) ha₀ ha₁
    (by rw [hTi 0 (by omega), hσ, hL0, hT0]) (by rw [hTi m (by omega), hσ, hLm, hT1])
  obtain ⟨BA, BN, BB, hDb, hBA, hBB, hBNh, hBNl⟩ := exists_trim_split
    D.label m Bs hb₀ hb₁
    (by rw [hBi 0 (by omega), hσ, hL0, hB0]) (by rw [hBi m (by omega), hσ, hLm, hB1])
  -- the trimmed sides
  have htrim : ∀ {α : Type _} (φ : α → S.Gen × Bool) (A N B : List α) (u v : List (Y × Bool))
      (x z : S.Gen × Bool), A.map φ = aWordOf S u → B.map φ = aWordOf S v → isQ S x.1 = true →
      isQ S z.1 = true → (∀ d ∈ N.head?, φ d = x) → (∀ d ∈ N.getLast?, φ d = z) →
      trimQ S ((A ++ N ++ B).map φ) = N.map φ := by
    intro α φ A N B u v x z hA hB hx hz hh hl
    rw [List.map_append, List.map_append, hA, hB]
    refine trimBy_append (fun p hp => isQ_aWordOf S hp) (fun p hp => isQ_aWordOf S hp) ?_ ?_
    · intro p hp
      rw [List.head?_map] at hp
      obtain ⟨d, hd, rfl⟩ := Option.mem_map.mp hp
      rw [hh d hd]; exact hx
    · intro p hp
      rw [List.getLast?_map] at hp
      obtain ⟨d, hd, rfl⟩ := Option.mem_map.mp hp
      rw [hl d hd]; exact hz
  have hTtrim : TN.map (fun x => invLetter (D.label x)) = trimQ S (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).T).flatten := by
    rw [← map_flatMap_range _ _ _ (m + 1) hTi, hDt]
    exact (htrim _ _ _ _ _ _ _ _ hTA hTB ha₀ ha₁ (fun d hd => (hTNh d hd).2)
      (fun d hd => (hTNl d hd).2)).symm
  have hBtrim : BN.map D.label = trimQ S (List.ofFn fun i : Fin (m + 1) =>
      (bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)) i).B).flatten := by
    rw [← map_flatMap_range _ _ _ (m + 1) hBi, hDb]
    exact (htrim _ _ _ _ _ _ _ _ hBA hBB hb₀ hb₁ (fun d hd => (hBNh d hd).2)
      (fun d hd => (hBNl d hd).2)).symm
  -- rotating the contour
  have hrim : stripRim (m + 1) lt rt Bs Ts =
      (lt 0 :: (TA ++ TN ++ TB ++ rt m :: (BB.reverse ++ BN.reverse))) ++ BA.reverse := by
    simp only [stripRim, Nat.add_sub_cancel, hDt, hDb, List.reverse_append, List.cons_append,
      List.append_assoc]
  rw [hrim] at hR
  obtain ⟨v₁, E, f, hRE, haE⟩ := exists_rotate hR
    (lt 0 :: (TA ++ TN ++ TB ++ rt m :: (BB.reverse ++ BN.reverse))).length
  rw [List.rotate_append_length_eq] at hRE
  have hout : ∀ x ∈ BA.reverse ++ lt 0 :: (TA ++ TN ++ TB ++ rt m :: (BB.reverse ++ BN.reverse)),
      x ∉ D.outside := fun x hx => hR.not_mem (by simp only [List.mem_append] at hx ⊢; tauto)
  refine ⟨v₁, E, m, bandσ S r (!b) (gSpell S V₀) (stLetter S (V₀.l 0)),
    fun i => f.cell (c i), fun i => f.dart (lt i), fun i => f.dart (rt i),
    fun i => (Bs i).map f.dart, fun i => (Ts i).map f.dart,
    (BA.reverse ++ lt 0 :: TA).map f.dart, TN.map f.dart,
    (TB ++ rt m :: BB.reverse).map f.dart, BN.reverse.map f.dart, hS.map f, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ⟨V₀, hV₀, hm, rfl⟩, ⟨BA.map f.dart, BB.map f.dart, TA.map f.dart,
      TB.map f.dart, ?_, ?_, ?_, ?_⟩⟩
  · -- the facts about the cells
    refine ⟨fun i hi => ⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨r, _, by rw [hσ, hL0]; rfl⟩,
      ⟨r, _, by rw [hσ, hLm]; rfl⟩, by cases b <;> rfl, by rw [hTw]; exact hTs,
      by rw [hBw]; exact hBs⟩
    · have hx := isT_gSpell V₀ ((gSpell S V₀).getD i (stLetter S (V₀.l 0))) (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      intro y hy
      simp only [hσ, bandSpec] at hy
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] at hy
      · rw [List.mem_singleton.mp hy]; exact hx
      · exact isT_decoLetter _ hx y hy
    · have hx := isT_gSpell V₀ ((gSpell S V₀).getD i (stLetter S (V₀.l 0))) (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      intro y hy
      simp only [hσ, bandSpec] at hy
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] at hy
      · exact isT_decoLetter _ hx y hy
      · rw [List.mem_singleton.mp hy]; exact hx
    · simp [hσ, bandSpec, tLetter]
  · exact (le_of_eq (by rw [← hm, length_gSpell])).trans hlen
  · rw [haE, ha]
  · simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] using hRE
  · rw [List.map_map, ← hTtrim]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [f.label_dart (hout x (by simp [hx]))]
  · have e : FreeGroup.invRev (BN.map D.label) =
        BN.reverse.map (fun x => invLetter (D.label x)) := by
      rw [← invRev_reverse_map, List.reverse_reverse]
    rw [← hBtrim, e, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [f.label_dart (hout x (by simp [List.mem_reverse.mp hx]))]
  · intro d hd
    rw [List.head?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    exact List.mem_map_of_mem (List.mem_reverse.mp (hTNh d' hd').1)
  · intro d hd
    rw [List.getLast?_map] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    exact List.mem_map_of_mem (List.mem_reverse.mp (hTNl d' hd').1)
  · intro d hd
    rw [List.getLast?_map, List.getLast?_reverse] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    refine ⟨List.mem_map_of_mem (hBNh d' hd').1, ?_⟩
    rw [f.label_dart (hout d' (by simp [List.mem_of_mem_head? hd'])), (hBNh d' hd').2]
    exact hb₀
  · intro d hd
    rw [List.head?_map, List.head?_reverse] at hd
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.mp hd
    refine ⟨List.mem_map_of_mem (hBNl d' hd').1, ?_⟩
    rw [f.label_dart (hout d' (by simp [List.mem_of_mem_getLast? hd'])), (hBNl d' hd').2]
    exact hb₁
  · have e : (List.range (m + 1)).flatMap (fun i => (Bs i).map f.dart) =
        ((List.range (m + 1)).flatMap Bs).map f.dart := by
      rw [List.map_flatMap]
    rw [e, hDb]
    simp [List.map_reverse]
  · have e : (List.range (m + 1)).flatMap (fun i => ((Ts i).map f.dart).reverse) =
        ((List.range (m + 1)).flatMap fun i => (Ts i).reverse).map f.dart := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      rw [List.map_reverse]
    rw [e, hDt]
    simp
  · simp [List.map_reverse]
  · simp [List.map_reverse]

end Prep

end SDiagram

end

end BurnsideDehn
