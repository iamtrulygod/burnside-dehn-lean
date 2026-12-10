/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrRedFold

/-!
# Gluing two sides, with a record of the new edges

`SDiagram.exists_zip'` is `SDiagram.exists_zip` together with the kinds of the new edges: each
glued dart is glued to a dart of the other side, or to a dart of its own side with a freely trivial
word between the two (`SDiagram.ZipCls`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- The kinds of edges made by gluing `Tp` to `TN`: across the two sides, or inside one side with
a freely trivial word between the two darts. -/
def ZipCls {X α : Type*} (lab : α → X × Bool) (Tp TN : List α) (x y : α) : Prop :=
  (x ∈ Tp ∧ y ∈ TN) ∨ (x ∈ TN ∧ y ∈ Tp) ∨ RedPair lab Tp x y ∨ RedPair lab TN x y

section Zip

variable {S : SMachine Q Y R} {P : Presentation S.Gen}

/-- **Gluing two sides spelling the same word, with the new edges** (`exists_zip` with a record of
the kinds of the new edges). -/
theorem exists_zip' {M' M : Word S.Gen} {W : SMachineEmulation.Word Q Y} (hM' : Spells S M' W)
    (hM : Spells S M W) {w : Word S.Gen} (D : Diagram P w) (X Tp TN Z : List D.Dart)
    (hR : D.Rim (X ++ Tp ++ TN ++ Z))
    (hTp : Tp.map (fun x => invLetter (D.label x)) = FreeGroup.invRev M')
    (hTN : TN.map (fun x => invLetter (D.label x)) = M) :
    ∃ (v : Word S.Gen) (E : Diagram P v) (f : Emb D E), E.Rim ((X ++ Z).map f.dart) ∧
      E.area = D.area ∧
      (∀ a ∈ Tp.getLast?, ∀ b ∈ TN.head?, E.pairing.edge (f.dart a) = f.dart b) ∧
      (∀ a ∈ Tp.head?, ∀ b ∈ TN.getLast?, E.pairing.edge (f.dart a) = f.dart b) ∧
      ∀ x ∈ Tp ++ TN, ∃ y ∈ Tp ++ TN, E.pairing.edge (f.dart x) = f.dart y ∧
        ZipCls (fun x => invLetter (D.label x)) Tp TN x y := by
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
    refine ⟨v, E, f, hRE, harea, ?_, ?_, ?_⟩
    · intro a' ha' b' hb'
      simp only [List.getLast?_singleton, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ha' hb'
      subst ha' hb'
      exact hedge
    · intro a' ha' b' hb'
      simp only [List.getLast?_singleton, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ha' hb'
      subst ha' hb'
      exact hedge
    · intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨c, by simp, hedge, Or.inl ⟨by simp, by simp⟩⟩
      · refine ⟨a, by simp, ?_, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
        rw [← hedge, E.pairing.edge_edge]
  · omega
  · omega
  · -- the general case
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
    obtain ⟨v₂, E₂, f₂, hR₂, ha₂, hp₂⟩ := exists_red' _ E₁ _ _ _ le_rfl hR1' hred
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
    have hF : (f₁.trans (f₂.trans f₃)).dart = fun x => f₃.dart (f₂.dart (f₁.dart x)) := rfl
    have hb0 : b ∉ D.outside := hout b (by simp)
    have hc0 : c ∉ D.outside := hout c (by simp)
    have hbc' : E₃.pairing.edge (f₃.dart (f₂.dart (f₁.dart b))) = f₃.dart (f₂.dart (f₁.dart c)) :=
      f₃.edge_eq (f₂.not_mem_outside (f₁.not_mem_outside hb0))
        (f₂.not_mem_outside (f₁.not_mem_outside hc0))
        (f₂.edge_eq (f₁.not_mem_outside hb0) (f₁.not_mem_outside hc0) he₁)
    refine ⟨v₃, E₃, f₁.trans (f₂.trans f₃), ?_, by rw [ha₃, ha₂, ha₁], ?_, ?_, ?_⟩
    · rw [hF]
      simpa [List.map_map, Function.comp_def] using hR₃
    · intro a' ha'' b' hb'
      simp only [List.getLast?_cons, List.getLast?_append,
        Option.mem_def, List.head?_cons, Option.some.injEq, Option.some_or] at ha'' hb'
      subst hb'
      have e : a' = b := by
        rw [← ha'']
        cases Tm.getLast? <;> rfl
      subst e
      exact hbc'
    · intro a' ha'' b' hb'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, List.getLast?_cons,
        List.getLast?_append, Option.some_or] at ha'' hb'
      subst ha''
      have e : b' = d := by
        rw [← hb']
        cases Nm.getLast? <;> rfl
      subst e
      exact he₃
    · -- the kinds of the new edges
      rw [hF]
      beta_reduce
      have hin : ∀ x ∈ Tm ++ Nm, x ∉ D.outside := fun x hx => hout x (by
        simp only [List.mem_append] at hx; simp only [List.mem_append, List.mem_cons]; tauto)
      have hmid : ∀ x ∈ Tm ++ Nm, ∃ y ∈ Tm ++ Nm,
          E₃.pairing.edge (f₃.dart (f₂.dart (f₁.dart x))) = f₃.dart (f₂.dart (f₁.dart y)) ∧
            RedPair (fun x => invLetter (D.label x)) (Tm ++ Nm) x y := by
        intro x hx
        obtain ⟨y', hy', he', hp'⟩ := hp₂ (f₁.dart x) (List.mem_map_of_mem hx)
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
        refine ⟨y, hy, ?_, ?_⟩
        · exact f₃.edge_eq (f₂.not_mem_outside (f₁.not_mem_outside (hin x hx)))
            (f₂.not_mem_outside (f₁.not_mem_outside (hin y hy))) he'
        · exact RedPair.of_map (lab := fun x => invLetter (D.label x))
            (fun u hu u' hu' e => f₁.dart_inj u u' (hin u hu) (hin u' hu') e)
            (fun u hu => by rw [f₁.label_dart (hin u hu)]) hx hy hp'
      have hdisj : ∀ x ∈ Tm, x ∈ Nm → False := by
        intro x h1 h2
        have hnd := hR1.nodup
        rw [List.nodup_append] at hnd
        exact hnd.2.2 x (by simp [h1]) x (by simp [h2]) rfl
      intro x hx
      have hx' : x = a ∨ x ∈ Tm ∨ x = b ∨ x = c ∨ x ∈ Nm ∨ x = d := by
        simpa using hx
      rcases hx' with rfl | hx' | rfl | rfl | hx' | rfl
      · exact ⟨d, by simp, he₃, Or.inl ⟨by simp, by simp⟩⟩
      · obtain ⟨y, hy, he, hp⟩ := hmid x (List.mem_append_left _ hx')
        refine ⟨y, by simp only [List.mem_append] at hy; simp; tauto, he, ?_⟩
        rcases hp.append_cases with ⟨-, hy'⟩ | ⟨hx'', -⟩ | hp | hp
        · exact Or.inl ⟨by simp [hx'], by simp [hy']⟩
        · exact (hdisj x hx' hx'').elim
        · exact Or.inr (Or.inr (Or.inl (by simpa using hp.extend [a] [b])))
        · exact (hdisj x hx' hp.mem.1).elim
      · exact ⟨c, by simp, hbc', Or.inl ⟨by simp, by simp⟩⟩
      · refine ⟨b, by simp, ?_, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
        rw [← hbc', E₃.pairing.edge_edge]
      · obtain ⟨y, hy, he, hp⟩ := hmid x (List.mem_append_right _ hx')
        refine ⟨y, by simp only [List.mem_append] at hy; simp; tauto, he, ?_⟩
        rcases hp.append_cases with ⟨hx'', -⟩ | ⟨-, hy'⟩ | hp | hp
        · exact (hdisj x hx'' hx').elim
        · exact Or.inr (Or.inl ⟨by simp [hx'], by simp [hy']⟩)
        · exact (hdisj x hp.mem.1 hx').elim
        · exact Or.inr (Or.inr (Or.inr (by simpa using hp.extend [c] [d])))
      · refine ⟨a, by simp, ?_, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
        rw [← he₃, E₃.pairing.edge_edge]

end Zip

end SDiagram

end

end BurnsideDehn
