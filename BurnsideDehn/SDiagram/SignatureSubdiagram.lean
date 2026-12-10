/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Signature

/-!
# Subdiagrams of diminished and D-minimal diagrams

W20 (Wagner, arXiv:2010.05381) §9.1 and W25 (Wagner, arXiv:2509.17841) §10.1 note that a subdiagram of
a diminished (D-minimal) diagram is diminished (D-minimal), and that a subdiagram of a diagram
satisfying (M3) satisfies (M3). For the subdiagram on one side of a simple closed path:

* a dipole of the subdiagram is a dipole of the diagram (`Diagram.dipoleFree_subdiagram`), so the
  subdiagram of a dipole-free diagram is dipole-free;
* with the cut-and-paste inequalities of `Signature`, the subdiagram of a diminished (D-minimal, (M3))
  diagram is diminished (D-minimal, (M3)) (`IsDiminished.subdiagram`, `IsDMinimal.subdiagram`,
  `IsM3.subdiagram`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation MapCut Equiv Equiv.Perm

universe u v w

noncomputable section

namespace Diagram

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w} {k : ℕ}
  {g : Fin k → D.Dart} (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
  (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x))

lemma subdiagram_face_pow_val (n : ℕ) (z : (subdiagram hγ s hext).Dart) :
    (((subdiagram hγ s hext).pairing.face ^ n) z).val = ((cut hγ).face ^ n) z.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]
    rfl

lemma subdiagram_face_inv_pow_val (n : ℕ) (z : (subdiagram hγ s hext).Dart) :
    (((subdiagram hγ s hext).pairing.face⁻¹ ^ n) z).val = ((cut hγ).face⁻¹ ^ n) z.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]
    rfl

lemma cut_face_pow_inl (n : ℕ) (x : D.Dart) :
    ((cut hγ).face ^ n) (Sum.inl x) = Sum.inl ((D.pairing.face ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    rfl

lemma cut_face_inv_pow_inl (n : ℕ) (x : D.Dart) :
    ((cut hγ).face⁻¹ ^ n) (Sum.inl x) = Sum.inl ((D.pairing.face⁻¹ ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    rfl

/-- **A dipole of the subdiagram on one side of a simple closed path is a dipole of the diagram**, so
the subdiagram of a dipole-free diagram is dipole-free. -/
theorem dipoleFree_subdiagram (hD : D.DipoleFree) : (subdiagram hγ s hext).DipoleFree := by
  intro c₁ c₂ d h
  obtain ⟨hne, hm1, hm2, hlen, hmir⟩ := h
  have hm1' : d.val ∈ (D.cellDarts c₁.1).map Sum.inl := (List.mem_attachWith _ _).mp hm1
  have hm2' : ((subdiagram hγ s hext).pairing.edge d).val ∈ (D.cellDarts c₂.1).map Sum.inl :=
    (List.mem_attachWith _ _).mp hm2
  obtain ⟨x, hx, hxd⟩ := List.mem_map.mp hm1'
  obtain ⟨y, hy, hyd⟩ := List.mem_map.mp hm2'
  have hedge : ((subdiagram hγ s hext).pairing.edge d).val = (cut hγ).edge d.val := rfl
  rw [hedge, ← hxd, cut_edge] at hyd
  obtain ⟨hg, he⟩ : (∀ i, g i ≠ x) ∧ ∀ i, D.pairing.edge (g i) ≠ x := by
    rcases dart_cases (M := D.pairing) (g := g) x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h
    · rw [cutEdge_inl_g hγ] at hyd
      exact absurd hyd Sum.inl_ne_inr
    · rw [cutEdge_inl_edge hγ] at hyd
      exact absurd hyd Sum.inl_ne_inr
    · exact h
  rw [cutEdge_inl_other hg he] at hyd
  have hyx : y = D.pairing.edge x := Sum.inl.inj hyd
  subst hyx
  have hlab : ∀ z : (subdiagram hγ s hext).Dart,
      (subdiagram hγ s hext).label z = D.cutLabel g z.val := fun _ => rfl
  have e1 : (cut hγ).edge d.val = Sum.inl (D.pairing.edge x) := by
    rw [← hxd, cut_edge, cutEdge_inl_other hg he]
  refine hD c₁.1 c₂.1 x ⟨fun h => hne (Subtype.ext h), hx, hy, ?_, fun i => ?_⟩
  · have : ∀ c : (subdiagram hγ s hext).Cell,
        ((subdiagram hγ s hext).cellDarts c).length = (D.cellDarts c.1).length := by
      intro c
      change (((D.cellDarts c.1).map Sum.inl).attachWith _ _).length = _
      simp
    rw [← this, ← this]
    exact hlen
  · have h := hmir i
    rw [hlab, hlab, subdiagram_face_inv_pow_val, subdiagram_face_pow_val, hedge, e1, ← hxd,
      cut_face_inv_pow_inl, cut_face_pow_inl, cutLabel_inl, cutLabel_inl] at h
    exact h

end Diagram

namespace SDiagram

open Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w} {Ω : Set (FreeGroup Y)}
  {Dk : Set (Word S.Gen)} {tP : Set (Fin (S.N + 1))} {k : ℕ} {g : Fin k → D.Dart}
  (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
  (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x))

/-- **A subdiagram of a diminished diagram is diminished** (W20 §9.1, W25 §10.1), for the subdiagram
on one side of a simple closed path. -/
theorem IsDiminished.subdiagram (hD : IsDiminished Dk tP Ω D) :
    IsDiminished Dk tP Ω (subdiagram hγ s hext) :=
  ⟨dipoleFree_subdiagram hγ s hext hD.1, fun E _ => hD.sig_subdiagram_le hγ s hext E⟩

omit [DecidableEq Y] in
/-- **A subdiagram of a D-minimal diagram is D-minimal.** -/
theorem IsDMinimal.subdiagram (hD : IsDMinimal Dk D) : IsDMinimal Dk (subdiagram hγ s hext) :=
  ⟨dipoleFree_subdiagram hγ s hext hD.1, fun E _ => hD.sig₁_subdiagram_le hγ s hext E⟩

/-- **A subdiagram of a diagram satisfying (M3) satisfies (M3).** -/
theorem IsM3.subdiagram (hD : IsM3 Dk tP D) : IsM3 Dk tP (subdiagram hγ s hext) :=
  fun E _ => hD.sig₂_subdiagram_le hγ s hext E

end SDiagram

end

end BurnsideDehn
