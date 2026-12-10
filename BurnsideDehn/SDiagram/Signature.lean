/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.CellCount
import BurnsideDehn.SDiagram.MMinimal

/-!
# Signatures; diminished, D-minimal and minimal diagrams

W20 (Wagner, arXiv:2010.05381) §9.1, W25 (Wagner, arXiv:2509.17841) §10.1. The **signature** of a
diagram is `s(Δ) = (α₁, α₂, α₃, α₄)`: the numbers of disks, of (θ, t)-cells, of (θ, q)-cells and of
a-cells, ordered lexicographically. A reduced diagram is

* **diminished** if its signature is least among the reduced diagrams with its contour label,
* **D-minimal** if its number of disks `s₁` is least, and satisfies **(M3)** if its 2-signature
  `s₂ = (α₁, α₂)` is least,
* **minimal** if it satisfies (M1) and (M2), the conditions (MM1) and (MM2) of M-minimal diagrams,
  and (M3).

Which relators are disks and which parts of the base are `t`-letters depends on the machine: here
they are parameters, a set `Dk` of relators (the disk relators of the papers) and a set `tP` of parts
(`{t(2)}, …, {t(L)}` in the papers). Reduced diagrams are dipole-free diagrams, as everywhere in this
library.

## The general results

* `exists_isDiminished`: every word equal to `1` labels a diminished diagram. The papers obtain this
  from a grading of the presentation and the strengthened van Kampen lemma (W20 Lemmas 9.1 and 9.9,
  first step); here it is the well-foundedness of the lexicographic order on `ℕ⁴` together with
  `Diagram.exists_dipoleFree_le` (cancelling dipoles raises no count).
* `IsDiminished.isDMinimal`, `IsDiminished.m3`: a diminished diagram is D-minimal and satisfies (M3);
  `IsMinimal.isMMinimal`: a minimal diagram is M-minimal (in the papers: when it has no disks; here
  (M1) and (M2) are literally the conditions of `IsMMinimal`).
* **Cut and paste** (`IsDiminished.sig_subdiagram_le`, `IsDMinimal.sig₁_subdiagram_le`,
  `IsM3.sig₂_subdiagram_le`): the subdiagram on one side of a simple closed path of a diminished
  (D-minimal, (M3)) diagram has least signature (number of disks, 2-signature) among all diagrams with
  its contour label; this is the papers' remark that subdiagrams inherit these properties, and the
  form in which Lemmas 9.1, 9.2 and 9.5 of W20 use excision and pasting.
  `IsDiminished.false_of_paste_area` is the variant for a diminished diagram of least area.
* `IsDiminished.false_of_two_aCells`, `IsDiminished.m2`: the general part of **W25 Lemma 10.2 (W20
  Lemma 9.2)**: a diminished diagram satisfies (M2) as soon as the subdiagram `Δ₀` formed by two
  a-cells and an a-band joining them is bounded by a simple closed path whose label bounds a diagram
  with no disks, no (θ, q)-cells and at most one a-cell (the papers' `Γ₀`, machine-specific).
* `IsDiminished.isMinimal`: a diminished diagram satisfying (M1) and (M2) is minimal (the remark after
  W25 Lemma 10.2).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation MapCut

universe u v w

noncomputable section

namespace SDiagram

open Diagram

/-- Signatures: `ℕ⁴` with the lexicographic order. -/
abbrev Sig := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- Componentwise `≤` gives lexicographic `≤`. -/
lemma lex4_le {a b c d a' b' c' d' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') :
    (toLex (a, toLex (b, toLex (c, d))) : Sig) ≤ toLex (a', toLex (b', toLex (c', d'))) := by
  simp only [Prod.Lex.toLex_le_toLex]
  omega

/-- Addition of signatures is componentwise. -/
lemma lex4_add (a b c d a' b' c' d' : ℕ) :
    (toLex (a, toLex (b, toLex (c, d))) : Sig) + toLex (a', toLex (b', toLex (c', d'))) =
      toLex (a + a', toLex (b + b', toLex (c + c', d + d'))) := rfl

variable {Q : Type u} {Y : Type v} {R : Type w} (S : SMachine Q Y R) [DecidableEq Y]

/-- A `(θ, t)`-relator: a `(θ, q)`-relator for a part in `tP`. -/
def IsTTRel (tP : Set (Fin (S.N + 1))) (r : Word S.Gen) : Prop :=
  ∃ ρ, ∃ i ∈ tP, r = thetaQWord S ρ i

/-- A `(θ, q)`-relator. -/
def IsTQRel (r : Word S.Gen) : Prop := ∃ ρ i, r = thetaQWord S ρ i

/-- An `a`-relator. -/
def IsARel (Ω : Set (FreeGroup Y)) (r : Word S.Gen) : Prop := ∃ x ∈ Ω, r = omegaWord S x

lemma IsTTRel.isTQRel {tP : Set (Fin (S.N + 1))} {r : Word S.Gen} (h : IsTTRel S tP r) :
    IsTQRel S r := by
  obtain ⟨ρ, i, -, rfl⟩ := h
  exact ⟨ρ, i, rfl⟩

variable {S} {P : Presentation S.Gen} {w : Word S.Gen}

section Defs

variable (Dk : Set (Word S.Gen)) (tP : Set (Fin (S.N + 1))) (Ω : Set (FreeGroup Y))

/-- **The signature** `s(Δ) = (α₁, α₂, α₃, α₄)` (W20 §9.1, W25 §10.1): numbers of disks (cells with a
relator in `Dk`), of (θ, t)-cells, of (θ, q)-cells and of a-cells, ordered lexicographically. -/
def sig (D : Diagram P w) : Sig :=
  toLex (D.cellCount (· ∈ Dk), toLex (D.cellCount (IsTTRel S tP),
    toLex (D.cellCount (IsTQRel S), D.cellCount (IsARel S Ω))))

/-- The 2-signature `s₂(Δ) = (α₁, α₂)`. -/
def sig₂ (D : Diagram P w) : ℕ ×ₗ ℕ := toLex (D.cellCount (· ∈ Dk), D.cellCount (IsTTRel S tP))

/-- The 1-signature `s₁(Δ) = α₁`, the number of disks. -/
def sig₁ (D : Diagram P w) : ℕ := D.cellCount (· ∈ Dk)

/-- **Diminished diagrams** (W20 §9.1, W25 §10.1): reduced diagrams whose signature is least among
the reduced diagrams with the same contour label. -/
def IsDiminished (D : Diagram P w) : Prop :=
  D.DipoleFree ∧ ∀ E : Diagram P w, E.DipoleFree → sig Dk tP Ω D ≤ sig Dk tP Ω E

/-- **D-minimal diagrams**: reduced diagrams with the least number of disks. -/
def IsDMinimal (D : Diagram P w) : Prop :=
  D.DipoleFree ∧ ∀ E : Diagram P w, E.DipoleFree → sig₁ Dk D ≤ sig₁ Dk E

/-- **Condition (M3)**: the 2-signature is least among reduced diagrams with the same label. -/
def IsM3 (D : Diagram P w) : Prop :=
  ∀ E : Diagram P w, E.DipoleFree → sig₂ Dk tP D ≤ sig₂ Dk tP E

/-- **Minimal diagrams** (W20 §9.1, W25 §10.1): reduced diagrams satisfying (M1) and (M2) (stated as
in `IsMMinimal`: the papers note that they are (MM1) and (MM2)) and (M3). -/
def IsMinimal (D : Diagram P w) : Prop := IsMMinimal Ω D ∧ IsM3 Dk tP D

end Defs

variable {Dk : Set (Word S.Gen)} {tP : Set (Fin (S.N + 1))} {Ω : Set (FreeGroup Y)}

/-- Counts that do not go up give a signature that does not go up. -/
lemma sig_le_of_cellCount_le {D : Diagram P w} {E : Diagram P w}
    (h : ∀ p, D.cellCount p ≤ E.cellCount p) : sig Dk tP Ω D ≤ sig Dk tP Ω E :=
  lex4_le (h _) (h _) (h _) (h _)

lemma sig₂_le_of_cellCount_le {D : Diagram P w} {E : Diagram P w}
    (h : ∀ p, D.cellCount p ≤ E.cellCount p) : sig₂ Dk tP D ≤ sig₂ Dk tP E := by
  simp only [sig₂, Prod.Lex.toLex_le_toLex]
  have := h (· ∈ Dk)
  have := h (IsTTRel S tP)
  omega

/-- **Diminished diagrams exist** (first step of W20 Lemmas 9.1 and 9.9, W25 Lemmas 10.1 and 10.9):
every word equal to `1` in the group of `P` labels a diminished diagram. -/
theorem exists_isDiminished (Dk tP Ω) (h : P.IsNull w) :
    ∃ D : Diagram P w, IsDiminished Dk tP Ω D := by
  obtain ⟨D₀, hD₀, -⟩ := Diagram.exists_dipoleFree h
  let T : Set Sig := {σ | ∃ E : Diagram P w, E.DipoleFree ∧ sig Dk tP Ω E = σ}
  have hT : T.Nonempty := ⟨_, D₀, hD₀, rfl⟩
  obtain ⟨σ, ⟨D, hD, hDσ⟩, hmin⟩ := (wellFounded_lt (α := Sig)).has_min T hT
  refine ⟨D, hD, fun E hE => ?_⟩
  rw [hDσ]
  exact not_lt.mp (hmin _ ⟨E, hE, rfl⟩)

/-- A diminished diagram of least area among the diminished diagrams with its contour label exists
for every word equal to `1`. -/
theorem exists_isDiminished_area_min (Dk tP Ω) (h : P.IsNull w) :
    ∃ D : Diagram P w, IsDiminished Dk tP Ω D ∧
      ∀ E : Diagram P w, IsDiminished Dk tP Ω E → D.area ≤ E.area := by
  classical
  have hex : ∃ n, ∃ D : Diagram P w, IsDiminished Dk tP Ω D ∧ D.area = n := by
    obtain ⟨D, hD⟩ := exists_isDiminished Dk tP Ω h
    exact ⟨_, D, hD, rfl⟩
  obtain ⟨D, hD, hDn⟩ := Nat.find_spec hex
  refine ⟨D, hD, fun E hE => ?_⟩
  rw [hDn]
  exact Nat.find_min' hex ⟨E, hE, rfl⟩

namespace IsDiminished

variable {D : Diagram P w} (hD : IsDiminished Dk tP Ω D)
include hD

/-- A diminished diagram has least signature among **all** diagrams with its contour label:
cancelling the dipoles of a diagram does not raise its signature. -/
theorem sig_le (E : Diagram P w) : sig Dk tP Ω D ≤ sig Dk tP Ω E := by
  obtain ⟨E', hE', -, hc⟩ := Diagram.exists_dipoleFree_le E
  exact (hD.2 E' hE').trans (sig_le_of_cellCount_le hc)

/-- A diminished diagram is D-minimal. -/
theorem isDMinimal : IsDMinimal Dk D := by
  refine ⟨hD.1, fun E hE => ?_⟩
  have h := hD.2 E hE
  simp only [sig, Prod.Lex.toLex_le_toLex] at h
  simp only [sig₁]
  omega

/-- A diminished diagram satisfies (M3). -/
theorem m3 : IsM3 Dk tP D := by
  intro E hE
  have h := hD.2 E hE
  simp only [sig, sig₂, Prod.Lex.toLex_le_toLex] at h ⊢
  omega

/-- A diminished diagram satisfying (M1) and (M2) is minimal (W20 and W25 after Lemma 9.2 / 10.2). -/
theorem isMinimal (hM : IsMMinimal Ω D) : IsMinimal Dk tP Ω D := ⟨hM, hD.m3⟩

variable {k : ℕ} {g : Fin k → D.Dart} (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
  (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x))

omit hD in
/-- The counts of a pasted diagram. -/
lemma sig_paste_eq {E : Diagram P (D.sideWord g s)} {D' : Diagram P w}
    (hD' : ∀ p : Word S.Gen → Prop,
      D'.cellCount p + (subdiagram hγ s hext).cellCount p = D.cellCount p + E.cellCount p) :
    sig Dk tP Ω D' + sig Dk tP Ω (subdiagram hγ s hext) = sig Dk tP Ω D + sig Dk tP Ω E := by
  simp only [sig, lex4_add, hD']

/-- **Cut and paste for diminished diagrams.** The subdiagram `Γ` on one side of a simple closed path
in a diminished diagram (the exterior face lying on the other side) has least signature among all
diagrams with its contour label: pasting a diagram of smaller signature in place of `Γ` and
cancelling dipoles would give a reduced diagram of smaller signature with the label of `D`. -/
theorem sig_subdiagram_le (E : Diagram P (D.sideWord g s)) :
    sig Dk tP Ω (subdiagram hγ s hext) ≤ sig Dk tP Ω E := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨D', hD'⟩ := exists_paste_cellCount hγ s hext E
  have hadd := sig_paste_eq (Dk := Dk) (tP := tP) (Ω := Ω) hγ s hext hD'
  have h1 : sig Dk tP Ω D' + sig Dk tP Ω (subdiagram hγ s hext) <
      sig Dk tP Ω D + sig Dk tP Ω (subdiagram hγ s hext) := by
    rw [hadd]
    exact add_lt_add_right hlt _
  exact (hD.sig_le D').not_gt (lt_of_add_lt_add_right h1)

/-- **Cut and paste for a diminished diagram of least area.** If the label of the subdiagram `Γ` on
one side of a simple closed path bounds a diagram `E` with no larger signature and fewer cells, the
diminished diagram `D` does not have least area among the diminished diagrams with its label. -/
theorem false_of_paste_area (hmin : ∀ E : Diagram P w, IsDiminished Dk tP Ω E → D.area ≤ E.area)
    (E : Diagram P (D.sideWord g s)) (hsig : sig Dk tP Ω E ≤ sig Dk tP Ω (subdiagram hγ s hext))
    (harea : E.area < (subdiagram hγ s hext).area) : False := by
  obtain ⟨D', hD'⟩ := exists_paste_cellCount hγ s hext E
  have hadd := sig_paste_eq (Dk := Dk) (tP := tP) (Ω := Ω) hγ s hext hD'
  have h1 : sig Dk tP Ω D' ≤ sig Dk tP Ω D := by
    have h2 : sig Dk tP Ω D' + sig Dk tP Ω (subdiagram hγ s hext) ≤
        sig Dk tP Ω D + sig Dk tP Ω (subdiagram hγ s hext) := by
      rw [hadd]
      exact add_le_add_right hsig _
    exact le_of_add_le_add_right h2
  have ha := hD' (fun _ => True)
  simp only [cellCount_true] at ha
  obtain ⟨D'', hD'', ha'', hc''⟩ := Diagram.exists_dipoleFree_le D'
  have hs'' := (sig_le_of_cellCount_le (Dk := Dk) (tP := tP) (Ω := Ω) hc'').trans h1
  have hdim : IsDiminished Dk tP Ω D'' := ⟨hD'', fun F hF => hs''.trans (hD.2 F hF)⟩
  have := hmin D'' hdim
  omega

end IsDiminished

omit [DecidableEq Y] in
/-- **Cut and paste for D-minimal diagrams**: the subdiagram on one side of a simple closed path has
the least number of disks among all diagrams with its contour label. -/
theorem IsDMinimal.sig₁_subdiagram_le {D : Diagram P w} (hD : IsDMinimal Dk D) {k : ℕ}
    {g : Fin k → D.Dart} (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
    (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x)) (E : Diagram P (D.sideWord g s)) :
    sig₁ Dk (subdiagram hγ s hext) ≤ sig₁ Dk E := by
  by_contra hlt
  obtain ⟨D', hD'⟩ := exists_paste_cellCount hγ s hext E
  obtain ⟨D'', hD'', -, hc''⟩ := Diagram.exists_dipoleFree_le D'
  have h1 := hD.2 D'' hD''
  have h2 := hc'' (· ∈ Dk)
  have h3 := hD' (· ∈ Dk)
  simp only [sig₁] at h1 hlt
  omega

/-- **Cut and paste for (M3)**: the subdiagram on one side of a simple closed path of a diagram
satisfying (M3) has least 2-signature among all diagrams with its contour label. -/
theorem IsM3.sig₂_subdiagram_le {D : Diagram P w} (hD : IsM3 Dk tP D) {k : ℕ}
    {g : Fin k → D.Dart} (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
    (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x)) (E : Diagram P (D.sideWord g s)) :
    sig₂ Dk tP (subdiagram hγ s hext) ≤ sig₂ Dk tP E := by
  by_contra hlt
  obtain ⟨D', hD'⟩ := exists_paste_cellCount hγ s hext E
  obtain ⟨D'', hD'', -, hc''⟩ := Diagram.exists_dipoleFree_le D'
  have h1 := hD D'' hD''
  have h2 := hc'' (· ∈ Dk)
  have h2' := hc'' (IsTTRel S tP)
  have h3 := hD' (· ∈ Dk)
  have h3' := hD' (IsTTRel S tP)
  simp only [sig₂, Prod.Lex.toLex_le_toLex] at h1 hlt
  omega

/-- A minimal diagram is M-minimal (the papers: when it has no disks; here (M1) and (M2) are the
conditions of `IsMMinimal`). -/
theorem IsMinimal.isMMinimal {D : Diagram P w} (hD : IsMinimal Dk tP Ω D) : IsMMinimal Ω D := hD.1

/-- A minimal diagram is reduced. -/
theorem IsMinimal.dipoleFree {D : Diagram P w} (hD : IsMinimal Dk tP Ω D) : D.DipoleFree := hD.1.1

/-! ### W25 Lemma 10.2 (W20 Lemma 9.2), general part -/

/-- Two distinct a-cells on side `s` give at least two a-cells in the subdiagram. -/
lemma two_le_cellCount_aRel {D : Diagram P w} {k : ℕ} {g : Fin k → D.Dart}
    (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
    (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x)) {π₁ π₂ : D.Cell} (hne : π₁ ≠ π₂)
    (h₁ : IsACell (Ω := Ω) D π₁) (h₂ : IsACell (Ω := Ω) D π₂) (hs₁ : CellOnSide hγ s π₁)
    (hs₂ : CellOnSide hγ s π₂) : 2 ≤ (subdiagram hγ s hext).cellCount (IsARel S Ω) := by
  rw [cellCount_subdiagram]
  have hf : Function.Injective (fun i : Fin 2 =>
      (if i = 0 then ⟨π₁, hs₁, h₁⟩ else ⟨π₂, hs₂, h₂⟩ :
        {c : D.Cell // CellOnSide hγ s c ∧ IsARel S Ω (D.relator c)})) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, eq_comm]
  have := Nat.card_le_card_of_injective _ hf
  simpa using this

/-- **The surgery of W25 Lemma 10.2 (W20 Lemma 9.2).** In a diminished diagram, let a simple closed
path enclose (on the side `s` without the exterior face) two distinct a-cells. Then its contour label
bounds no diagram with no disks, no (θ, q)-cells and at most one a-cell. -/
theorem IsDiminished.false_of_two_aCells {D : Diagram P w} (hD : IsDiminished Dk tP Ω D) {k : ℕ}
    {g : Fin k → D.Dart} (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
    (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x)) {π₁ π₂ : D.Cell} (hne : π₁ ≠ π₂)
    (h₁ : IsACell (Ω := Ω) D π₁) (h₂ : IsACell (Ω := Ω) D π₂) (hs₁ : CellOnSide hγ s π₁)
    (hs₂ : CellOnSide hγ s π₂) (E : Diagram P (D.sideWord g s))
    (hEd : E.cellCount (· ∈ Dk) = 0) (hEq : E.cellCount (IsTQRel S) = 0)
    (hEa : E.cellCount (IsARel S Ω) ≤ 1) : False := by
  have h1 := hD.sig_subdiagram_le hγ s hext E
  have h2 := two_le_cellCount_aRel hγ s hext hne h₁ h₂ hs₁ hs₂
  have h3 : E.cellCount (IsTTRel S tP) = 0 :=
    Nat.eq_zero_of_le_zero (hEq ▸ E.cellCount_mono fun r hr => hr.isTQRel)
  simp only [sig, Prod.Lex.toLex_le_toLex] at h1
  omega

/-- **W25 Lemma 10.2 (W20 Lemma 9.2), general part: every diminished diagram satisfies (M2)**, given
the machine-specific surgery input. The input `hΓ₀` says: if an a-band joins two distinct a-cells
`π, π'`, then the subdiagram `Δ₀` formed by `π`, `π'` and the band is (contained in) the side `s` of
a simple closed path, and the contour label of that side bounds a diagram `Γ₀` with no disks, no
(θ, q)-cells and at most one a-cell. In the papers `Δ₀` has contour `u H v H⁻¹`, and `Γ₀` consists
of (θ, a)-cells (they exist because every rule of the history `H` has the whole alphabet of the
special input sector in its domain) around one a-cell for `uv`, which is trivial in `B(A, n)` (by
W20 Lemma 9.1 and the choice of `Ω`); both facts are specific to the papers' machine and `Ω`. -/
theorem IsDiminished.m2 {D : Diagram P w} (hD : IsDiminished Dk tP Ω D)
    (hΓ₀ : ∀ (a : Y) (n : ℕ) (cB : Fin n → D.Cell) (yB : Fin (n + 1) → D.Dart),
      IsABand D a n cB yB → ∀ π π', IsACell (Ω := Ω) D π → IsACell (Ω := Ω) D π' →
        yB 0 ∈ D.cellDarts π → D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π' → π ≠ π' →
          ∃ (k : ℕ) (g : Fin k → D.Dart) (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
            (_ : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x)),
            CellOnSide hγ s π ∧ CellOnSide hγ s π' ∧
              ∃ E : Diagram P (D.sideWord g s), E.cellCount (· ∈ Dk) = 0 ∧
                E.cellCount (IsTQRel S) = 0 ∧ E.cellCount (IsARel S Ω) ≤ 1) :
    ∀ (a : Y) (n : ℕ) (cB : Fin n → D.Cell) (yB : Fin (n + 1) → D.Dart), IsABand D a n cB yB →
      ∀ π π', IsACell (Ω := Ω) D π → IsACell (Ω := Ω) D π' → yB 0 ∈ D.cellDarts π →
        D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π' → π = π' := by
  intro a n cB yB hB π π' hπ hπ' h0 h1
  by_contra hne
  obtain ⟨k, g, hγ, s, hext, hs, hs', E, hEd, hEq, hEa⟩ := hΓ₀ a n cB yB hB π π' hπ hπ' h0 h1 hne
  exact hD.false_of_two_aCells hγ s hext hne hπ hπ' hs hs' E hEd hEq hEa

open Classical in
/-- **W25 Lemma 10.2 and the remark after it**: with the surgery input of `IsDiminished.m2`, a
diminished diagram satisfying (M1) is minimal. -/
theorem IsDiminished.isMinimal_of_m1 {D : Diagram P w} (hD : IsDiminished Dk tP Ω D)
    (hM1 : ∀ π, IsACell (Ω := Ω) D π → ∀ (L : ℕ) (cT : Fin L → D.Cell) (yT : Fin (L + 1) → D.Dart),
      IsTBand D L cT yT →
        2 * ((D.cellDarts π).filter fun x => decide (StartsCrossing D x cT)).length ≤
          (D.cellDarts π).length)
    (hΓ₀ : ∀ (a : Y) (n : ℕ) (cB : Fin n → D.Cell) (yB : Fin (n + 1) → D.Dart),
      IsABand D a n cB yB → ∀ π π', IsACell (Ω := Ω) D π → IsACell (Ω := Ω) D π' →
        yB 0 ∈ D.cellDarts π → D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π' → π ≠ π' →
          ∃ (k : ℕ) (g : Fin k → D.Dart) (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
            (_ : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x)),
            CellOnSide hγ s π ∧ CellOnSide hγ s π' ∧
              ∃ E : Diagram P (D.sideWord g s), E.cellCount (· ∈ Dk) = 0 ∧
                E.cellCount (IsTQRel S) = 0 ∧ E.cellCount (IsARel S Ω) ≤ 1) :
    IsMinimal Dk tP Ω D :=
  hD.isMinimal ⟨hD.1, hM1, hD.m2 hΓ₀⟩

end SDiagram

end

end BurnsideDehn
