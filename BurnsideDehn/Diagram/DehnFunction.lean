/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.VanKampen

/-!
# The Dehn function

The Dehn function `δ_P(n) = max{Area(W) : |W| ≤ n}` of a presentation (Wagner, arXiv:2010.05381,
§1), the maximum being over words `W` equal to `1` in `G`, and the preorder `≼` and the
equivalence `∼` on functions `ℕ → ℕ` up to which Dehn functions are considered (W20 §1).

W20 defines `δ_P` for finite presentations. The definition below makes sense for every
presentation; when the alphabet is finite there are finitely many words of length at most `n`,
and `δ_P(n)` is a maximum (`Presentation.exists_dehnFunction_eq`). Finiteness of the relator set
is not needed for these facts.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures

universe u
variable {X : Type u}

namespace Presentation
variable (P : Presentation X)

/-- The Dehn function `δ_P(n) = max{Area(W) : |W| ≤ n}` (W20 §1), the maximum taken over the
words `W` of length at most `n` that are equal to `1` in `G`; `Area(W)` is the minimal area of a
van Kampen diagram with contour label `W` (W20 §2.1, `Presentation.area`). Defined as a supremum
in `ℕ`, which is a maximum when `X` is finite. -/
noncomputable def dehnFunction (n : ℕ) : ℕ :=
  sSup (P.area '' {w : Word X | w.length ≤ n ∧ P.IsNull w})

variable {P}

lemma nil_isNull : P.IsNull [] := by
  simp [IsNull, ← FreeGroup.one_eq_mk]

lemma finite_area_image [Finite X] (n : ℕ) :
    (P.area '' {w : Word X | w.length ≤ n ∧ P.IsNull w}).Finite := by
  apply Set.Finite.image
  exact (List.finite_length_le (X × Bool) n).subset fun w (hw : w.length ≤ n ∧ P.IsNull w) => hw.1

lemma nonempty_area_image (n : ℕ) :
    (P.area '' {w : Word X | w.length ≤ n ∧ P.IsNull w}).Nonempty :=
  ⟨P.area [], [], ⟨Nat.zero_le n, nil_isNull⟩, rfl⟩

lemma area_le_dehnFunction [Finite X] {w : Word X} {n : ℕ} (hn : w.length ≤ n)
    (hw : P.IsNull w) : P.area w ≤ P.dehnFunction n :=
  le_csSup (finite_area_image n).bddAbove ⟨w, ⟨hn, hw⟩, rfl⟩

lemma dehnFunction_le_iff [Finite X] {n m : ℕ} :
    P.dehnFunction n ≤ m ↔ ∀ w : Word X, w.length ≤ n → P.IsNull w → P.area w ≤ m := by
  rw [dehnFunction, csSup_le_iff (finite_area_image n).bddAbove (nonempty_area_image n)]
  constructor
  · intro h w hn hw
    exact h _ ⟨w, ⟨hn, hw⟩, rfl⟩
  · rintro h _ ⟨w, ⟨hn, hw⟩, rfl⟩
    exact h w hn hw

/-- `δ_P(n) ≤ m` if and only if every word of length at most `n` that is equal to `1` in `G` is
the contour label of a van Kampen diagram with at most `m` cells. -/
theorem dehnFunction_le_iff_diagram [Finite X] {n m : ℕ} :
    P.dehnFunction n ≤ m ↔
      ∀ w : Word X, w.length ≤ n → P.IsNull w → ∃ D : Diagram P w, D.area ≤ m := by
  rw [dehnFunction_le_iff]
  refine forall_congr' fun w => forall_congr' fun _ => forall_congr' fun hw => ?_
  constructor
  · intro h
    obtain ⟨D, hD⟩ := exists_diagram_area_eq hw
    exact ⟨D, hD.trans_le h⟩
  · rintro ⟨D, hD⟩
    exact (area_le D).trans hD

/-- For a finite alphabet the supremum defining `δ_P(n)` is attained. -/
theorem exists_dehnFunction_eq [Finite X] (n : ℕ) :
    ∃ w : Word X, w.length ≤ n ∧ P.IsNull w ∧ P.area w = P.dehnFunction n := by
  obtain ⟨w, ⟨hn, hw⟩, he⟩ := (nonempty_area_image (P := P) n).csSup_mem (finite_area_image n)
  exact ⟨w, hn, hw, he⟩

lemma dehnFunction_mono [Finite X] : Monotone P.dehnFunction := by
  intro n m hnm
  rw [dehnFunction_le_iff]
  intro w hn hw
  exact area_le_dehnFunction (hn.trans hnm) hw

end Presentation

/-- The preorder `f ≼ g` on functions `ℕ → ℕ` (W20 §1): there is `C > 0` with
`f(n) ≤ C g(Cn) + Cn + C` for all `n ∈ ℕ`. -/
def FunLE (f g : ℕ → ℕ) : Prop := ∃ C : ℕ, 0 < C ∧ ∀ n, f n ≤ C * g (C * n) + C * n + C

/-- The equivalence `f ∼ g` on functions `ℕ → ℕ` (W20 §1): `f ≼ g` and `g ≼ f`. -/
def FunEquiv (f g : ℕ → ℕ) : Prop := FunLE f g ∧ FunLE g f

@[inherit_doc] scoped infix:50 " ≼ " => FunLE
@[inherit_doc] scoped infix:50 " ∼ " => FunEquiv

namespace FunLE

lemma refl (f : ℕ → ℕ) : f ≼ f := ⟨1, Nat.one_pos, fun n => by simp; omega⟩

lemma of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) : f ≼ g :=
  ⟨1, Nat.one_pos, fun n => by simpa using (h n).trans (by omega)⟩

/-- Transitivity of `≼`, for a non-decreasing third function (Dehn functions are
non-decreasing, `Presentation.dehnFunction_mono`). -/
lemma trans {f g h : ℕ → ℕ} (hh : Monotone h) (hfg : f ≼ g) (hgh : g ≼ h) : f ≼ h := by
  obtain ⟨C, hC, hf⟩ := hfg
  obtain ⟨D, hD, hg⟩ := hgh
  refine ⟨C * C * D + C * D + C, by positivity, fun n => ?_⟩
  set E := C * C * D + C * D + C
  have hCD : C * D ≤ E := by simp only [E]; omega
  have hmono : h (D * (C * n)) ≤ h (E * n) := hh (by
    rw [← mul_assoc, mul_comm D C]
    exact Nat.mul_le_mul_right n hCD)
  have h1 := hf n
  have h2 := hg (C * n)
  calc f n ≤ C * g (C * n) + C * n + C := h1
    _ ≤ C * (D * h (D * (C * n)) + D * (C * n) + D) + C * n + C := by gcongr
    _ = (C * D) * h (D * (C * n)) + (C * C * D + C) * n + (C * D + C) := by ring
    _ ≤ E * h (E * n) + E * n + E := by
      gcongr
      · simp only [E]; omega
      · simp only [E]; omega

end FunLE

namespace FunEquiv

lemma refl (f : ℕ → ℕ) : f ∼ f := ⟨FunLE.refl f, FunLE.refl f⟩

lemma symm {f g : ℕ → ℕ} (h : f ∼ g) : g ∼ f := ⟨h.2, h.1⟩

lemma trans {f g h : ℕ → ℕ} (hf : Monotone f) (hh : Monotone h) (hfg : f ∼ g) (hgh : g ∼ h) :
    f ∼ h :=
  ⟨hfg.1.trans hh hgh.1, hgh.2.trans hf hfg.2⟩

end FunEquiv

end BurnsideDehn
