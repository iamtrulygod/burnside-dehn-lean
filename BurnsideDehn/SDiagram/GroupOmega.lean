/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.DiskPres

/-!
# `G(S) ≅ G_Ω(S)` when the a-relators already hold in `G(S)`

W20 (Wagner, arXiv:2010.05381) Lemma 11.2 and W25 (Wagner, arXiv:2509.17841) Lemma 12.2 state that
the groups `G(M)` and `G_Ω(M)` of the machine `M` built there are isomorphic. Both proofs have a
machine-specific step and a general step:

* machine-specific: the relators of a presentation `⟨A | rels₁⟩` of the group in question hold in
  `G(M)` after copying the letters into the tape alphabet (W20 Lemma 11.1: `uⁿ = 1`; W25
  Lemma 12.1: `w = 1` for `w ∈ R₁`), proved with the accepting computations of `M`;
* general (von Dyck): then every a-relator `ω ∈ Ω`, being a consequence of `rels₁`, holds in
  `G(M)`, and the identity on the generators induces `G(M) ≅ G_Ω(M)`.

This file proves the general step for every recognizing S-machine `S`, for the canonical
presentations and for the disk presentations.

## Main results

* `BurnsideDehn.SDiagram.gΩGroupEquiv`: if every `ω ∈ Ω` is trivial in `G(S)`, the identity on
  the generators induces `G(S) ≃* G_Ω(S)`.
* `BurnsideDehn.SDiagram.lemma_11_2`: the same, if `Ω` lies in the normal closure of a set
  `rels₁ ⊆ F(Y)` whose elements are trivial in `G(S)`.
* `BurnsideDehn.SDiagram.lemma_11_2_gΩDisk`: the disk presentation of `G_Ω(S)` presents `G(S)`.
-/

namespace BurnsideDehn

open SMachineEmulation

universe u v w

namespace SDiagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : RecSMachine Q Y R}

/-- If every `ω ∈ Ω` is trivial in `G(S)`, then adding `Ω` to the relators of `G(S)` does not
change their normal closure. -/
theorem normalClosure_gΩ_eq {Ω : Set (FreeGroup Y)}
    (h : ∀ ω ∈ Ω, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom ω) = 1) :
    Subgroup.normalClosure (S.rels ∪ {S.hub}) =
      Subgroup.normalClosure (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) := by
  apply le_antisymm
  · refine Subgroup.normalClosure_mono ?_
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  · refine Subgroup.normalClosure_le_normal ?_
    rintro x ((hx | ⟨ω, hω, rfl⟩) | hx)
    · exact Subgroup.subset_normalClosure (Or.inl hx)
    · exact PresentedGroup.mk_eq_one_iff.mp (h ω hω)
    · exact Subgroup.subset_normalClosure (Or.inr hx)

/-- **W20 Lemma 11.2, W25 Lemma 12.2 (general step)**: if every `ω ∈ Ω` is trivial in `G(S)`,
then the identity on the generators induces an isomorphism `G(S) ≃* G_Ω(S)`. -/
def gΩGroupEquiv {Ω : Set (FreeGroup Y)}
    (h : ∀ ω ∈ Ω, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom ω) = 1) :
    S.GGroup ≃* S.GGroupΩ Ω :=
  presentedGroupEquivOfEq (normalClosure_gΩ_eq h)

@[simp] lemma gΩGroupEquiv_mk {Ω : Set (FreeGroup Y)}
    (h : ∀ ω ∈ Ω, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom ω) = 1) (x : FreeGroup S.Gen) :
    gΩGroupEquiv h (PresentedGroup.mk _ x) = PresentedGroup.mk (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) x :=
  rfl

/-- Von Dyck's step: if the elements of `rels₁ ⊆ F(Y)` are trivial in `G(S)`, so is every element
of their normal closure. -/
theorem aHom_eq_one_of_mem_normalClosure {rels₁ : Set (FreeGroup Y)}
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1) {ω : FreeGroup Y}
    (hω : ω ∈ Subgroup.normalClosure rels₁) :
    PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom ω) = 1 := by
  have hle : Subgroup.normalClosure rels₁ ≤
      ((PresentedGroup.mk (S.rels ∪ {S.hub})).comp S.aHom).ker :=
    Subgroup.normalClosure_le_normal fun r hr => MonoidHom.mem_ker.mpr (h₁ r hr)
  exact MonoidHom.mem_ker.mp (hle hω)

/-- **W20 Lemma 11.2, W25 Lemma 12.2 (general step)**: let `rels₁ ⊆ F(Y)` be a set of elements
that are trivial in `G(S)` (W20 Lemma 11.1, W25 Lemma 12.1 for the machines built there), and let
every `ω ∈ Ω` be a consequence of `rels₁` (`Ω` consists of relations of the group `⟨Y | rels₁⟩`).
Then the identity on the generators induces an isomorphism `G(S) ≃* G_Ω(S)`. -/
def lemma_11_2 {Ω rels₁ : Set (FreeGroup Y)}
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1)
    (hΩ : Ω ⊆ Subgroup.normalClosure rels₁) : S.GGroup ≃* S.GGroupΩ Ω :=
  gΩGroupEquiv fun _ hω => aHom_eq_one_of_mem_normalClosure h₁ (hΩ hω)

@[simp] lemma lemma_11_2_mk {Ω rels₁ : Set (FreeGroup Y)}
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1)
    (hΩ : Ω ⊆ Subgroup.normalClosure rels₁) (x : FreeGroup S.Gen) :
    lemma_11_2 h₁ hΩ (PresentedGroup.mk _ x) =
      PresentedGroup.mk (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) x := rfl

variable [DecidableEq Y]

/-- **W20 Lemma 11.2, W25 Lemma 12.2 (general step), canonical presentations**: under the
hypotheses of `lemma_11_2`, the presentations `gPres S` and `gΩPres S Ω` present isomorphic groups,
by the identity on the generators. -/
def lemma_11_2_gPres {Ω rels₁ : Set (FreeGroup Y)}
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1)
    (hΩ : Ω ⊆ Subgroup.normalClosure rels₁) : (gPres S).Group ≃* (gΩPres S Ω).Group :=
  ((gEquiv S).trans (lemma_11_2 h₁ hΩ)).trans (gΩEquiv S Ω).symm

@[simp] lemma lemma_11_2_gPres_mk {Ω rels₁ : Set (FreeGroup Y)}
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1)
    (hΩ : Ω ⊆ Subgroup.normalClosure rels₁) (x : FreeGroup S.Gen) :
    lemma_11_2_gPres h₁ hΩ (PresentedGroup.mk _ x) = PresentedGroup.mk _ x := rfl

/-- **W20 Lemma 11.2, W25 Lemma 12.2 (general step), disk presentation** (as used in W25 §12):
if `Y_{s+1} = ∅`, every word of `Dw` is accepted, and the hypotheses of `lemma_11_2` hold, then the
disk presentation of `G_Ω(S)` presents `G(S)`, by the identity on the generators. -/
def lemma_11_2_gΩDisk {Ω rels₁ : Set (FreeGroup Y)} (hY : S.Ys 0 = ∅)
    {Dw : Set (SMachineEmulation.Word Q Y)} (hDw : ∀ W ∈ Dw, S.Accepts W)
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1)
    (hΩ : Ω ⊆ Subgroup.normalClosure rels₁) : (gΩDiskPres S Ω Dw).Group ≃* S.GGroup :=
  (gΩDiskEquiv Ω hY hDw).trans (lemma_11_2 h₁ hΩ).symm

@[simp] lemma lemma_11_2_gΩDisk_mk {Ω rels₁ : Set (FreeGroup Y)} (hY : S.Ys 0 = ∅)
    {Dw : Set (SMachineEmulation.Word Q Y)} (hDw : ∀ W ∈ Dw, S.Accepts W)
    (h₁ : ∀ r ∈ rels₁, PresentedGroup.mk (S.rels ∪ {S.hub}) (S.aHom r) = 1)
    (hΩ : Ω ⊆ Subgroup.normalClosure rels₁) (x : FreeGroup S.Gen) :
    lemma_11_2_gΩDisk hY hDw h₁ hΩ (PresentedGroup.mk _ x) =
      PresentedGroup.mk (S.rels ∪ {S.hub}) x := rfl

end SDiagram

end BurnsideDehn
