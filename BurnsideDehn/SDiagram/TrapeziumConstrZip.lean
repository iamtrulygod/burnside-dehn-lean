/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrBand

/-!
# Gluing two sides that spell the same word

If the contour of a diagram contains `M'⁻¹ M` where `M'` and `M` spell the same S-machine word,
the two subpaths can be glued: the first and the last state letters of the two words are
identified edge by edge, and the tape words between them, which are equal in the free group, are
folded away (`Diagram.exists_red`). This is how consecutive θ-bands of a trapezium are attached to
each other (W20 §6.3, the gluing in the proof of Lemma 6.3; W25 Lemma 7.3).

## Main results

* `SDiagram.Spells.mk_eq`: two words spelling the same S-machine word are equal in the free group.
* `SDiagram.exists_zip`: the gluing, with the two pairs of identified state edges.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace Diagram

variable {X : Type*} {P : Presentation X} {w v : Word X} {D : Diagram P w} {E : Diagram P v}

/-- An embedding keeps an edge between two inner darts. -/
lemma Emb.edge_eq (f : Emb D E) {a b : D.Dart} (ha : a ∉ D.outside) (hb : b ∉ D.outside)
    (h : D.pairing.edge a = b) : E.pairing.edge (f.dart a) = f.dart b := by
  rw [f.edge_dart a ha (h ▸ hb), h]

lemma red_nil_of_mk_eq_one {L : List (X × Bool)} (h : FreeGroup.mk L = 1) : FreeGroup.Red L [] := by
  rw [FreeGroup.one_eq_mk] at h
  obtain ⟨c, h1, h2⟩ := FreeGroup.Red.exact.mp h
  rw [FreeGroup.Red.nil_iff.mp h2] at h1
  exact h1

end Diagram

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Spells

variable {S : SMachine Q Y R}

lemma consWord_inj {l l' : Q × Bool} {x x' : FreeGroup Y} {W W' : SMachineEmulation.Word Q Y}
    (h : consWord l x W = consWord l' x' W') : l = l' ∧ x = x' ∧ W = W' := by
  obtain ⟨s, lv, wv⟩ := W
  obtain ⟨s', lv', wv'⟩ := W'
  simp only [consWord, SMachineEmulation.Word.mk.injEq, Nat.add_right_cancel_iff] at h
  obtain ⟨rfl, h1, h2⟩ := h
  rw [heq_iff_eq, Fin.cons_inj] at h1 h2
  exact ⟨h1.1, h2.1, by rw [h1.2, h2.2]⟩

lemma singleWord_ne_consWord {l l' : Q × Bool} {x : FreeGroup Y}
    {W : SMachineEmulation.Word Q Y} : singleWord l ≠ consWord l' x W := by
  intro h
  have := congrArg SMachineEmulation.Word.s h
  simp [singleWord, consWord] at this

lemma singleWord_inj {l l' : Q × Bool} (h : (singleWord l : SMachineEmulation.Word Q Y) =
    singleWord l') : l = l' :=
  congrArg (fun V : SMachineEmulation.Word Q Y => V.l 0) h

/-- Two words spelling the same S-machine word are equal in the free group. -/
theorem Spells.mk_eq {L L' : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W)
    (h' : Spells S L' W) : FreeGroup.mk L = FreeGroup.mk L' := by
  induction h generalizing L' with
  | single l =>
    generalize hW : singleWord l = W₀ at h'
    cases h' with
    | single l' => rw [singleWord_inj hW]
    | cons l' u' h'' => exact absurd hW singleWord_ne_consWord
  | @cons l u L W h ih =>
    generalize hW : consWord l (FreeGroup.mk u) W = W₀ at h'
    cases h' with
    | single l' => exact absurd hW.symm singleWord_ne_consWord
    | cons l' u' h'' =>
      obtain ⟨rfl, hu, rfl⟩ := consWord_inj hW
      rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ih h'',
        ← List.singleton_append (l := aWordOf S u' ++ _), ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        mk_aWordOf, mk_aWordOf, hu]

/-- The shape of a word spelling an S-machine word: one state letter, or a first and a last state
letter around a middle part. -/
lemma Spells.shape {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    (W.s = 0 ∧ L = [stLetter S (W.l 0)]) ∨
      (0 < W.s ∧ ∃ mid, L = stLetter S (W.l 0) :: (mid ++ [stLetter S (W.l (Fin.last W.s))])) := by
  cases h with
  | single l => exact Or.inl ⟨rfl, rfl⟩
  | @cons l u L W h =>
    refine Or.inr ⟨Nat.succ_pos _, ?_⟩
    obtain ⟨L₀, z, hL⟩ : ∃ L₀ z, L = L₀ ++ [z] := by
      rcases List.eq_nil_or_concat L with h0 | ⟨L₀, z, h0⟩
      · exact absurd h0 h.ne_nil
      · exact ⟨L₀, z, by rw [h0, List.concat_eq_append]⟩
    have hz := h.getLast?
    rw [hL, List.getLast?_concat, Option.some.injEq] at hz
    refine ⟨aWordOf S u ++ L₀, ?_⟩
    rw [consWord_l_last, ← hz, hL, List.append_assoc]
    rfl

end Spells

/-! ### The zip -/

section Zip

variable {S : SMachine Q Y R} {P : Presentation S.Gen}

lemma invLetter_inj {X : Type*} {a b : X × Bool} (h : invLetter a = invLetter b) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [invLetter, Prod.mk.injEq, Bool.not_inj_iff] at h
  rw [h.1, h.2]

lemma invLetter_invLetter {X : Type*} (a : X × Bool) : invLetter (invLetter a) = a := by
  simp [invLetter]

/-- **Gluing two sides spelling the same word.** If the contour of `D` reads `M'⁻¹` along `Tp`
followed by `M` along `TN`, where `M'` and `M` spell the same S-machine word, then `Tp` and `TN`
can be glued: the result has contour `X Z`, the last dart of `Tp` is glued to the first dart of
`TN` and the first dart of `Tp` to the last dart of `TN`. -/
theorem exists_zip {M' M : Word S.Gen} {W : SMachineEmulation.Word Q Y} (hM' : Spells S M' W)
    (hM : Spells S M W) {w : Word S.Gen} (D : Diagram P w) (X Tp TN Z : List D.Dart)
    (hR : D.Rim (X ++ Tp ++ TN ++ Z))
    (hTp : Tp.map (fun x => invLetter (D.label x)) = FreeGroup.invRev M')
    (hTN : TN.map (fun x => invLetter (D.label x)) = M) :
    ∃ (v : Word S.Gen) (E : Diagram P v) (f : Emb D E), E.Rim ((X ++ Z).map f.dart) ∧
      E.area = D.area ∧
      (∀ a ∈ Tp.getLast?, ∀ b ∈ TN.head?, E.pairing.edge (f.dart a) = f.dart b) ∧
      (∀ a ∈ Tp.head?, ∀ b ∈ TN.getLast?, E.pairing.edge (f.dart a) = f.dart b) := by
  have hmk := hM'.mk_eq hM
  rcases hM'.shape with ⟨e1, h1⟩ | ⟨e1, mid', h1⟩ <;>
    rcases hM.shape with ⟨e2, h2⟩ | ⟨e2, mid, h2⟩
  · -- one state letter
    subst h1 h2
    obtain ⟨a, Tp', rfl, ha, hTp'⟩ := List.map_eq_cons_iff.mp hTp
    obtain rfl : Tp' = [] := List.map_eq_nil_iff.mp hTp'
    obtain ⟨c, TN', rfl, hc, hTN'⟩ := List.map_eq_cons_iff.mp hTN
    obtain rfl : TN' = [] := List.map_eq_nil_iff.mp hTN'
    have hR' : D.Rim (X ++ a :: c :: Z) := by simpa using hR
    have hac : D.label a = invLetter (D.label c) := by
      rw [hc, invLetter_inj ha]
    obtain ⟨v, E, f, hRE, hedge, harea⟩ := exists_fold hR' hac
    refine ⟨v, E, f, hRE, harea, ?_, ?_⟩ <;>
    · intro a' ha' b' hb'
      simp only [List.getLast?_singleton, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ha' hb'
      subst ha' hb'
      exact hedge
  · omega
  · omega
  · -- the general case
    have hl : W.l 0 = W.l 0 := rfl
    subst h1 h2
    set q₀ := stLetter S (W.l 0)
    set q₁ := stLetter S (W.l (Fin.last W.s))
    have hTp' : Tp.map (fun x => invLetter (D.label x)) =
        invLetter q₁ :: (FreeGroup.invRev mid' ++ [invLetter q₀]) := by
      rw [hTp]
      simp [FreeGroup.invRev, invLetter]
    obtain ⟨a, Tp₁, rfl, ha, hTp₁⟩ := List.map_eq_cons_iff.mp hTp'
    obtain ⟨Tm, Tb, rfl, hTm, hTb⟩ := List.map_eq_append_iff.mp hTp₁
    obtain ⟨b, Tb', rfl, hb, hTb'⟩ := List.map_eq_cons_iff.mp hTb
    obtain rfl : Tb' = [] := List.map_eq_nil_iff.mp hTb'
    obtain ⟨c, TN₁, rfl, hc, hTN₁⟩ := List.map_eq_cons_iff.mp hTN
    obtain ⟨Nm, Nd, rfl, hNm, hNd⟩ := List.map_eq_append_iff.mp hTN₁
    obtain ⟨d, Nd', rfl, hd, hNd'⟩ := List.map_eq_cons_iff.mp hNd
    obtain rfl : Nd' = [] := List.map_eq_nil_iff.mp hNd'
    -- the inner state letters
    have hR1 : D.Rim ((X ++ a :: Tm) ++ b :: c :: (Nm ++ d :: Z)) := by simpa using hR
    have hbc : D.label b = invLetter (D.label c) := by
      rw [hc, invLetter_inj hb]
    obtain ⟨v₁, E₁, f₁, hR₁, he₁, ha₁⟩ := exists_fold hR1 hbc
    -- the tape words in between
    have hR1' : E₁.Rim ((X ++ [a]).map f₁.dart ++ (Tm ++ Nm).map f₁.dart ++
        (d :: Z).map f₁.dart) := by simpa using hR₁
    have hout : ∀ x ∈ X ++ a :: Tm ++ b :: c :: (Nm ++ d :: Z), x ∉ D.outside :=
      fun x hx => hR.not_mem (by simpa using hx)
    have hlab : ((Tm ++ Nm).map f₁.dart).map (fun x => invLetter (E₁.label x)) =
        FreeGroup.invRev mid' ++ mid := by
      rw [List.map_map, List.map_append, ← hTm, ← hNm]
      congr 1 <;> refine List.map_congr_left fun x hx => ?_ <;>
        simp only [Function.comp_apply] <;> rw [f₁.label_dart (hout x (by simp [hx]))]
    have hred : FreeGroup.Red (((Tm ++ Nm).map f₁.dart).map
        (fun x => invLetter (E₁.label x))) [] := by
      rw [hlab]
      refine red_nil_of_mk_eq_one ?_
      have e1 : FreeGroup.mk (q₀ :: (mid' ++ [q₁])) =
          FreeGroup.mk [q₀] * FreeGroup.mk mid' * FreeGroup.mk [q₁] := by
        rw [FreeGroup.mul_mk, FreeGroup.mul_mk]; rfl
      have e2 : FreeGroup.mk (q₀ :: (mid ++ [q₁])) =
          FreeGroup.mk [q₀] * FreeGroup.mk mid * FreeGroup.mk [q₁] := by
        rw [FreeGroup.mul_mk, FreeGroup.mul_mk]; rfl
      rw [e1, e2, mul_left_inj, mul_right_inj] at hmk
      rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hmk, inv_mul_cancel]
    obtain ⟨v₂, E₂, f₂, hR₂, ha₂⟩ := exists_red _ E₁ _ _ _ le_rfl hR1' hred
    -- the outer state letters
    have hR2 : E₂.Rim (X.map (fun x => f₂.dart (f₁.dart x)) ++ f₂.dart (f₁.dart a) ::
        f₂.dart (f₁.dart d) :: Z.map (fun x => f₂.dart (f₁.dart x))) := by
      simpa [List.map_map, Function.comp_def] using hR₂
    have ha' : a ∉ D.outside := hout a (by simp)
    have hd' : d ∉ D.outside := hout d (by simp)
    have had : E₂.label (f₂.dart (f₁.dart a)) = invLetter (E₂.label (f₂.dart (f₁.dart d))) := by
      rw [f₂.label_dart (f₁.not_mem_outside ha'), f₁.label_dart ha',
        f₂.label_dart (f₁.not_mem_outside hd'), f₁.label_dart hd', hd, invLetter_inj ha]
    obtain ⟨v₃, E₃, f₃, hR₃, he₃, ha₃⟩ := exists_fold hR2 had
    refine ⟨v₃, E₃, f₁.trans (f₂.trans f₃), ?_, by rw [ha₃, ha₂, ha₁], ?_, ?_⟩
    · have e : (f₁.trans (f₂.trans f₃)).dart = fun x => f₃.dart (f₂.dart (f₁.dart x)) := rfl
      rw [e]
      simpa [List.map_map, Function.comp_def] using hR₃
    · intro a' ha'' b' hb'
      simp only [List.getLast?_cons, List.getLast?_append,
        Option.mem_def, List.head?_cons, Option.some.injEq, Option.some_or] at ha'' hb'
      subst hb'
      have hb0 : b ∉ D.outside := hout b (by simp)
      have hc0 : c ∉ D.outside := hout c (by simp)
      have e : a' = b := by
        rw [← ha'']
        cases Tm.getLast? <;> rfl
      subst e
      have h2 := f₂.edge_eq (f₁.not_mem_outside hb0) (f₁.not_mem_outside hc0) he₁
      exact f₃.edge_eq (f₂.not_mem_outside (f₁.not_mem_outside hb0))
        (f₂.not_mem_outside (f₁.not_mem_outside hc0)) h2
    · intro a' ha'' b' hb'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, List.getLast?_cons,
        List.getLast?_append, Option.some_or] at ha'' hb'
      subst ha''
      have e : b' = d := by
        rw [← hb']
        cases Nm.getLast? <;> rfl
      subst e
      exact he₃

end Zip

end SDiagram

end

end BurnsideDehn
