/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliOmegaCross
import BurnsideDehn.SDiagram.TrapeziumBuild
import BurnsideDehn.SDiagram.TrapeziumConstrPrep
import BurnsideDehn.SDiagram.TrapeziumConstrRedBand

/-!
# Disk relations and the disk presentations of `G(S)` and `G_Ω(S)`

W25 (Wagner, arXiv:2509.17841) §8.2 and W20 (Wagner, arXiv:2010.05381) §7.2, after Ol'shanskii
(Polynomially-bounded Dehn functions of groups, J. Comb. Algebra 2 (2018)) and Ol'shanskii–Sapir.

## Disk relations

The disk relations are `W = 1` for accepted configurations `W`: all of them in W20 §7.2, those with
`ℓ(W) ≤ 1` in W25 §8.2, where `ℓ` is a function on the configurations of the specific machine of
W25 §6 (the least number of maximal one-machine subcomputations of an accepting computation). Here
the disk presentations are defined for any set `Dw` of S-machine words (`gDiskPres S Dw`,
`gΩDiskPres S Ω Dw`; the configurations in `Dw` give the disk relators), and `diskConfigs S ℓ` is
the set of W25 for a given function `ℓ`. Disk presentations are in general infinite.

## Lemma 8.2 by the trapezium and the hub

W25 Lemma 8.2 (W20 Lemma 7.2): if `Y_{s+1} = ∅` (here `S.Ys 0 = ∅`), every accepted configuration
`W` is trivial in `G(S)` and `G_Ω(S)`. The proof follows the papers' sketch: every rule locks the
`Q_N Q_0`-sector, so in the trapezium of a computation of configurations (Lemma 7.3) no trimming is
needed and both sides are labelled by the copy of the history in the letters `θ_0^{±1}`
(`cEq_comp_config`, `exists_diagram_of_comp_config`); so `W` and `W_ac` are conjugate in `M(S)`, and
one hub cell finishes the diagram (`exists_diagram_of_accepts`, with at most `t · K + 1` cells for
an accepting computation of length `t` through words of length at most `K`). As a consequence the
disk presentations present `G(S)` and `G_Ω(S)` (`gDiskEquiv`, `gΩDiskEquiv`).

## Lemmas 8.3 and 8.4

Configurations have no θ-letters and only positive q-letters, so the disk presentations satisfy
`IsSPres` (`isSPres_gDiskPres`, `isSPres_gΩDiskPres`) and the results of `AnnuliOmega` and
`AnnuliOmegaCross` apply. The machine properties used are only these two properties of the disk
relators (W20's proof of its Lemma 8.1 uses that disks and a-cells have no θ-edges); `Y_{s+1} = ∅`
is not needed.

## Differences from the papers

* `ℓ` is a parameter (see above).
* Lemma 8.3(a),(b): `(θ, q)`-crossings are excluded for q-bands running from the contour to the
  contour, `(θ, a)`-crossings for θ-bands running from the contour to the contour; the papers state
  "no `(θ, q)`-, `(θ, a)`-annuli" with a condition on the corner cells (see `AnnuliOmegaCross`).
* Lemma 8.4 is proved for a-bands of positive length.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram Presentation

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### Configurations written out -/

section Config

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- The q-letters of a configuration are positive. -/
lemma gSpell_q_pos {W : SMachineEmulation.Word Q Y} (hW : S.IsConfig W) :
    ∀ p ∈ gSpell S W, isQ S p.1 = true → p.2 = true := by
  obtain ⟨q, v, rfl⟩ := hW.exists_eq_config
  intro p hp hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  simp only [SMachineEmulation.Word.spell, Hardware.config, List.mem_cons, List.mem_flatten,
    List.mem_ofFn] at hx
  rcases hx with rfl | ⟨L, ⟨j, rfl⟩, hx⟩
  · rfl
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    simp [gLetter, isQ] at hq
  · rw [List.mem_singleton.mp hx]
    rfl

/-- The written-out form of an S-machine word has no θ-letters. -/
lemma gSpell_noneOf_t (W : SMachineEmulation.Word Q Y) : NoneOf (isT S) (gSpell S W) :=
  isT_gSpell W

/-- The written-out form of a configuration is cyclically reduced. -/
lemma isCyclicallyReduced_gSpell {W : SMachineEmulation.Word Q Y} (hW : S.IsConfig W) :
    FreeGroup.IsCyclicallyReduced (gSpell S W) := by
  refine ⟨isReduced_gSpell hW.1, ?_⟩
  intro a ha b hb hab
  have hb' := List.mem_of_mem_head? hb
  have hbq : isQ S b.1 = true := by
    simp only [gSpell, SMachineEmulation.Word.spell, List.map_cons, List.head?_cons,
      Option.mem_def, Option.some.injEq] at hb
    subst hb
    rfl
  have hpos := gSpell_q_pos S hW
  rw [hpos a (List.mem_of_getLast? ha) (by rw [hab]; exact hbq), hpos b hb' hbq]

/-- The written-out form of an S-machine word spells it in the free group. -/
lemma mk_gSpell (W : SMachineEmulation.Word Q Y) :
    FreeGroup.mk (gSpell S W) = S.wHom W.toFreeGroup := by
  rw [gSpell_eq_map, ← SMachineEmulation.Word.mk_spell]
  rfl

/-- The copy `H_0` of a history `H` in the letters `θ_0^{±1}`: both side labels of the trapezium of
a computation of configurations when every rule locks the `Q_N Q_0`-sector (W20, proof of
Lemma 7.2). -/
def thetaZeroWord (h : List (R × Bool)) : Word S.Gen := h.map fun θ => tLetter S θ.1 0 θ.2

end Config

/-! ### The trapezium of a computation of configurations -/

section Trapezium

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}

/-- The θ-band of a positive rule locking the `Q_N Q_0`-sector applied to a configuration: both of
its ends are `θ_0`-edges and nothing is trimmed. -/
theorem cEq_step_config (hrels : mRels S ⊆ P.rels) {r : R} (h0 : (S.rule r).Locks 0)
    {V : SMachineEmulation.Word Q Y} (hV : S.IsConfig V) (h : (S.rule r).Admits V) :
    CEq P V.len ((tG S r 0)⁻¹ * FreeGroup.mk (gSpell S V) * tG S r 0)
      (FreeGroup.mk (gSpell S ((S.rule r).apply V))) := by
  have hst := cEq_step hrels (P := P) r V h
  obtain ⟨q, v, rfl⟩ := hV.exists_eq_config
  have hq := ((S.isConfig_config_iff q v).1 hV).1
  have hs : startIdx S ((S.config q v).l 0) = 0 := by
    simp only [startIdx, Hardware.config, ite_true]
    exact hq _
  have he : endIdx S ((S.config q v).l (Fin.last (S.config q v).s)) = 0 := by
    simp [endIdx, Hardware.config, hq]
  have hb : (S.rule r).before ((S.config q v).l 0) = 1 := by
    simp only [Rule.before, Hardware.config]
    exact (congrArg (S.rule r).ω (hq _)).trans h0.ω_eq_one
  have ha : (S.rule r).after ((S.config q v).l (Fin.last (S.config q v).s)) = 1 := by
    simp [Rule.after, Hardware.config, hq, h0.α_eq_one]
  rw [hs, he, hb, ha] at hst
  refine hst.cast (length_gSpell S _) rfl ?_
  simp [mk_aWord]

/-- One step `V → V · θ` of a computation of configurations, all rules locking the
`Q_N Q_0`-sector: `V · θ = t⁻¹ V t` modulo at most `max(‖V‖, ‖V · θ‖)` relators of `M(S)`, where
`t = θ_0^{±1}`. -/
theorem cEq_rl_config (hrels : mRels S ⊆ P.rels) {θ : R × Bool} (h0 : (S.rule θ.1).Locks 0)
    {V : SMachineEmulation.Word Q Y} (hV : S.IsConfig V) (h : (S.rl θ).Admits V) :
    ∃ k ≤ max V.len ((S.rl θ).apply V).len,
      CEq P k (FreeGroup.mk (gSpell S ((S.rl θ).apply V)))
        ((FreeGroup.mk [tLetter S θ.1 0 θ.2])⁻¹ * FreeGroup.mk (gSpell S V) *
          FreeGroup.mk [tLetter S θ.1 0 θ.2]) := by
  obtain ⟨r, _ | _⟩ := θ
  · -- a negative rule: `V' = V · θ` satisfies `V' · θ⁻¹ = V`
    simp only [SMachine.rl_false] at h ⊢
    have hV' : (S.rule r).Admits ((S.rule r)⁻¹.apply V) := by simpa using h.apply
    have hVV : (S.rule r).apply ((S.rule r)⁻¹.apply V) = V := by simpa using h.inv_apply_apply
    have hVc : S.IsConfig ((S.rule r)⁻¹.apply V) :=
      ⟨h.admissible_apply, (Rule.base_apply _ _).trans hV.2⟩
    have hst := cEq_step_config hrels (P := P) h0 hVc hV'
    rw [hVV] at hst
    refine ⟨_, le_max_right _ _, (hst.conj_mul (tG S r 0) (tG S r 0)⁻¹).cast rfl ?_ ?_⟩
    · group
    · simp only [tLetter, mk_false, tG, inv_inv]
  · simp only [SMachine.rl_true] at h ⊢
    exact ⟨_, le_max_left _ _, (cEq_step_config hrels h0 hV h).symm.cast rfl rfl
      (by simp only [tLetter, mk_true, tG])⟩

/-- **The trapezium of a computation of configurations** (W25 Lemma 7.3 and the proof of
Lemma 8.2, W20 Lemmas 6.5 and 7.2). If every rule locks the `Q_N Q_0`-sector, then along a
computation `W → ⋯ → W'` of configurations with history `H` of length `t` through words of length
at most `K`, `W' = H_0⁻¹ W H_0` modulo at most `t · K` relators of `M(S)`, where `H_0` is the copy
of `H` in the letters `θ_0^{±1}`: no trimming is needed and both sides of the trapezium are
labelled by `H_0`. -/
theorem cEq_comp_config (hrels : mRels S ⊆ P.rels) (h0 : ∀ r, (S.rule r).Locks 0)
    {W W' : SMachineEmulation.Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W')
    (hW : S.IsConfig W) {K : ℕ} (hK : ∀ i ≤ h.length, (S.run W (h.take i)).len ≤ K) :
    ∃ k ≤ h.length * K, CEq P k (FreeGroup.mk (gSpell S W'))
      ((FreeGroup.mk (thetaZeroWord S h))⁻¹ * FreeGroup.mk (gSpell S W) *
        FreeGroup.mk (thetaZeroWord S h)) := by
  induction c with
  | nil _ =>
    exact ⟨0, Nat.zero_le _,
      (CEq.refl _).cast rfl rfl (by simp [thetaZeroWord, ← FreeGroup.one_eq_mk])⟩
  | @cons θ W W' h hθ hc ih =>
    have hc1 : S.IsConfig ((S.rl θ).apply W) :=
      ⟨hθ.admissible_apply, (Rule.base_apply _ _).trans hW.2⟩
    obtain ⟨k₂, hk₂, h₂⟩ := ih hc1 (fun i hi => by
      have := hK (i + 1) (by simp only [List.length_cons]; omega)
      simpa [SMachine.run] using this)
    obtain ⟨k₁, hk₁, h₁⟩ := cEq_rl_config hrels (P := P) (h0 θ.1) hW hθ
    have hK0 : W.len ≤ K := by simpa using hK 0 (Nat.zero_le _)
    have hK1 : ((S.rl θ).apply W).len ≤ K := by
      simpa [SMachine.run] using hK 1 (by simp)
    refine ⟨k₂ + k₁, ?_, (h₂.trans (h₁.conj_mul (FreeGroup.mk (thetaZeroWord S h))⁻¹
      (FreeGroup.mk (thetaZeroWord S h)))).cast rfl rfl ?_⟩
    · have := hk₁.trans (max_le hK0 hK1)
      rw [List.length_cons, add_one_mul]
      omega
    · simp only [thetaZeroWord, List.map_cons]
      rw [mk_cons' _ (List.map _ h)]
      group

/-- **Lemma 7.3 of W25 for computations of configurations** (W20, proof of Lemma 7.2): if every
rule locks the `Q_N Q_0`-sector, a computation `W → ⋯ → W'` of configurations with history `H`
of length `t` through words of length at most `K` gives a diagram over any presentation containing
the relators of `M(S)` with contour label `H_0⁻¹ W H_0 W'⁻¹` and at most `t · K` cells. -/
theorem exists_diagram_of_comp_config (hrels : mRels S ⊆ P.rels) (h0 : ∀ r, (S.rule r).Locks 0)
    {W W' : SMachineEmulation.Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W')
    (hW : S.IsConfig W) {K : ℕ} (hK : ∀ i ≤ h.length, (S.run W (h.take i)).len ≤ K) :
    ∃ D : Diagram P (FreeGroup.invRev (thetaZeroWord S h) ++ gSpell S W ++ thetaZeroWord S h ++
        FreeGroup.invRev (gSpell S W')), D.area ≤ h.length * K := by
  obtain ⟨k, hk, hc⟩ := cEq_comp_config hrels h0 c hW hK
  have hw : P.IsConjProduct (FreeGroup.mk (FreeGroup.invRev (thetaZeroWord S h) ++ gSpell S W ++
      thetaZeroWord S h ++ FreeGroup.invRev (gSpell S W'))) k := by
    refine (IsConjProduct.inv hc).of_eq ?_
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  obtain ⟨D, hD⟩ := Diagram.exists_of_isConjProduct hw
  exact ⟨D, hD.trans hk⟩

end Trapezium

/-! ### Lemma 8.2 -/

section Hub

variable (S : RecSMachine Q Y R) [DecidableEq Y]

/-- The accept configuration, written out, is the hub. -/
lemma gSpell_accConfig : gSpell S.toSMachine S.accConfig = hubWord S := by
  rw [hubWord, List.ofFn_succ]
  simp [gSpell, SMachineEmulation.Word.spell, RecSMachine.accConfig, Hardware.config,
    SMachineEmulation.Word.tapeLetters, gLetter, SMachineEmulation.Word.stLetter, qLetter]
  exact ⟨rfl, flatten_ofFn_singleton
    (fun j : Fin S.N => ((Sum.inl (S.stop j.succ), true) : S.Gen × Bool))⟩

variable {S} {P : Presentation S.Gen}

/-- **Lemma 8.2 of W25** (Lemma 7.2 of W20), as a diagram. If the `Q_N Q_0`-sector has empty
tape alphabet (the papers' `Y_{s+1} = ∅`) and `W` is a configuration with an accepting computation
of length `t` through words of length at most `K`, then over any presentation containing the
relators of `M(S)` and the hub there is a diagram with contour label `W` and at most `t · K + 1`
cells: the trapezium of the computation, whose sides are labelled identically, glued to one hub. -/
theorem exists_diagram_of_accepts (hrels : mRels S.toSMachine ⊆ P.rels)
    (hhub : hubWord S ∈ P.rels) (hY : S.Ys 0 = ∅) {W : SMachineEmulation.Word Q Y}
    (hW : S.IsConfig W) {h : List (R × Bool)} (c : S.Comp W h S.accConfig) {K : ℕ}
    (hK : ∀ i ≤ h.length, (S.run W (h.take i)).len ≤ K) :
    ∃ D : Diagram P (gSpell S.toSMachine W), D.area ≤ h.length * K + 1 := by
  have h0 : ∀ r, (S.rule r).Locks 0 := fun r => by simp [SMachineEmulation.Rule.Locks, hY]
  obtain ⟨k, hk, hc⟩ := cEq_comp_config hrels h0 c hW hK
  rw [gSpell_accConfig] at hc
  set g := FreeGroup.mk (thetaZeroWord S.toSMachine h)
  have hhubc : CEq P 1 (g * FreeGroup.mk (hubWord S) * g⁻¹) 1 :=
    (isConjProduct_single hhub g false).of_eq (by simp [signedWord])
  have hw : P.IsConjProduct (FreeGroup.mk (gSpell S.toSMachine W)) (k + 1) :=
    ((hc.symm.conj_mul g g⁻¹).trans hhubc).of_eq (by group)
  obtain ⟨D, hD⟩ := Diagram.exists_of_isConjProduct hw
  exact ⟨D, hD.trans (by omega)⟩

/-- **Lemma 8.2 of W25** (Lemma 7.2 of W20): if `Y_{s+1} = ∅`, every accepted configuration is
trivial in every group presented by the relators of `M(S)`, the hub and possibly more. -/
theorem isNull_of_accepts (hrels : mRels S.toSMachine ⊆ P.rels) (hhub : hubWord S ∈ P.rels)
    (hY : S.Ys 0 = ∅) {W : SMachineEmulation.Word Q Y} (hW : S.IsConfig W) (hacc : S.Accepts W) :
    P.IsNull (gSpell S.toSMachine W) := by
  obtain ⟨h, c⟩ := hacc
  obtain ⟨D, -⟩ := exists_diagram_of_accepts hrels hhub hY hW c
    (K := (Finset.range (h.length + 1)).sup fun i => (S.run W (h.take i)).len)
    (fun i hi => Finset.le_sup (f := fun i => (S.run W (h.take i)).len)
      (Finset.mem_range.mpr (by omega)))
  exact Diagram.nonempty_iff_isNull.mp ⟨D⟩

/-- Lemma 8.2 of W25 over the canonical presentation of `G(S)`. -/
theorem lemma_8_2_gPres (hY : S.Ys 0 = ∅) {W : SMachineEmulation.Word Q Y} (hW : S.IsConfig W)
    (hacc : S.Accepts W) : (gPres S).IsNull (gSpell S.toSMachine W) :=
  isNull_of_accepts (fun _ hr => Or.inl hr) (Or.inr rfl) hY hW hacc

/-- Lemma 8.2 of W25 over the canonical presentation of `G_Ω(S)`. -/
theorem lemma_8_2_gΩPres (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅)
    {W : SMachineEmulation.Word Q Y} (hW : S.IsConfig W) (hacc : S.Accepts W) :
    (gΩPres S Ω).IsNull (gSpell S.toSMachine W) :=
  isNull_of_accepts (fun _ hr => Or.inl (Or.inl hr)) (Or.inr rfl) hY hW hacc

/-- Lemma 8.2 of W25 in the group `G(S)` of `SMachineEmulation`, proved by the trapezium and the
hub (compare `SMachineEmulation.RecSMachine.lemma_8_2`). -/
theorem lemma_8_2_of_trapezium (hY : S.Ys 0 = ∅) {W : SMachineEmulation.Word Q Y}
    (hW : S.IsConfig W) (hacc : S.Accepts W) :
    PresentedGroup.mk (S.rels ∪ {S.hub}) (S.wHom W.toFreeGroup) = 1 := by
  have h := lemma_8_2_gPres hY hW hacc
  unfold Presentation.IsNull at h
  have := congrArg (gEquiv S) h
  rwa [map_one, gEquiv_mk, mk_gSpell] at this

/-- Lemma 8.2 of W25 in the group `G_Ω(S)` of `SMachineEmulation`, proved by the trapezium and the
hub (compare `SMachineEmulation.RecSMachine.lemma_8_2_Ω`). -/
theorem lemma_8_2_Ω_of_trapezium (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅)
    {W : SMachineEmulation.Word Q Y} (hW : S.IsConfig W) (hacc : S.Accepts W) :
    PresentedGroup.mk (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) (S.wHom W.toFreeGroup) = 1 := by
  have h := lemma_8_2_gΩPres Ω hY hW hacc
  unfold Presentation.IsNull at h
  have := congrArg (gΩEquiv S Ω) h
  rwa [map_one, gΩEquiv_mk, mk_gSpell] at this

end Hub

/-! ### The disk presentations -/

section DiskRels

variable (S : SMachine Q Y R) [DecidableEq Y]

/-- The disk relators of a set `Dw` of S-machine words: its configurations, written out. -/
def diskRels (Dw : Set (SMachineEmulation.Word Q Y)) : Set (Word S.Gen) :=
  gSpell S '' {W | W ∈ Dw ∧ S.IsConfig W}

variable {S}

lemma isCyclicallyReduced_of_mem_diskRels {Dw : Set (SMachineEmulation.Word Q Y)}
    {r : Word S.Gen} (hr : r ∈ diskRels S Dw) : FreeGroup.IsCyclicallyReduced r := by
  obtain ⟨W, ⟨-, hW⟩, rfl⟩ := hr
  exact isCyclicallyReduced_gSpell S hW

/-- A disk relator has no θ-letters and only positive q-letters. -/
lemma diskRels_spec {Dw : Set (SMachineEmulation.Word Q Y)} {r : Word S.Gen}
    (hr : r ∈ diskRels S Dw) : NoneOf (isT S) r ∧ ∀ p ∈ r, isQ S p.1 = true → p.2 = true := by
  obtain ⟨W, ⟨-, hW⟩, rfl⟩ := hr
  exact ⟨gSpell_noneOf_t S W, gSpell_q_pos S hW⟩

end DiskRels

section DiskPres

variable (S : RecSMachine Q Y R) [DecidableEq Y]

/-- The configurations of the disk relations of W25 §8.2: the accepted configurations `W` with
`ℓ(W) ≤ 1`, for the machine-specific function `ℓ` (W25 §6), here a parameter. W20 §7.2 takes all
accepted configurations (`ℓ = 0`). -/
def diskConfigs (ℓ : SMachineEmulation.Word Q Y → ℕ) : Set (SMachineEmulation.Word Q Y) :=
  {W | S.IsConfig W ∧ S.Accepts W ∧ ℓ W ≤ 1}

omit [DecidableEq Y] in
lemma accepts_of_mem_diskConfigs {ℓ : SMachineEmulation.Word Q Y → ℕ}
    {W : SMachineEmulation.Word Q Y} (hW : W ∈ diskConfigs S ℓ) : S.Accepts W :=
  hW.2.1

/-- The relators of the disk presentation of `G(S)`: those of `G(S)` and the disk relators. -/
def gDiskRels (Dw : Set (SMachineEmulation.Word Q Y)) : Set (Word S.Gen) :=
  gRels S ∪ diskRels S.toSMachine Dw

/-- The disk presentation of `G(S)` (W25 §8.2, W20 §7.2). -/
def gDiskPres (Dw : Set (SMachineEmulation.Word Q Y)) : Presentation S.Gen where
  rels := gDiskRels S Dw
  cyclicallyReduced := by
    rintro x (hx | hx)
    · exact (gPres S).cyclicallyReduced x hx
    · exact isCyclicallyReduced_of_mem_diskRels hx

/-- The relators of the disk presentation of `G_Ω(S)`: those of `G_Ω(S)` and the disk relators. -/
def gΩDiskRels (Ω : Set (FreeGroup Y)) (Dw : Set (SMachineEmulation.Word Q Y)) :
    Set (Word S.Gen) :=
  gΩRels S Ω ∪ diskRels S.toSMachine Dw

/-- The disk presentation of `G_Ω(S)` (W25 §8.2, W20 §7.2). -/
def gΩDiskPres (Ω : Set (FreeGroup Y)) (Dw : Set (SMachineEmulation.Word Q Y)) :
    Presentation S.Gen where
  rels := gΩDiskRels S Ω Dw
  cyclicallyReduced := by
    rintro x (hx | hx)
    · exact (gΩPres S Ω).cyclicallyReduced x hx
    · exact isCyclicallyReduced_of_mem_diskRels hx

lemma isSPres_gDiskPres (Dw : Set (SMachineEmulation.Word Q Y)) :
    IsSPres S.toSMachine (gDiskPres S Dw) := by
  rintro r (hr | hr)
  · exact isSPres_gPres S r hr
  · exact Or.inr (diskRels_spec hr)

lemma isSPres_gΩDiskPres (Ω : Set (FreeGroup Y)) (Dw : Set (SMachineEmulation.Word Q Y)) :
    IsSPres S.toSMachine (gΩDiskPres S Ω Dw) := by
  rintro r (hr | hr)
  · exact isSPres_gΩPres S Ω r hr
  · exact Or.inr (diskRels_spec hr)

variable {S}

theorem normalClosure_gDiskRels (hY : S.Ys 0 = ∅) {Dw : Set (SMachineEmulation.Word Q Y)}
    (hDw : ∀ W ∈ Dw, S.Accepts W) :
    Subgroup.normalClosure (FreeGroup.mk '' gDiskRels S Dw) =
      Subgroup.normalClosure (FreeGroup.mk '' gRels S) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, hr | ⟨W, ⟨hWD, hW⟩, rfl⟩, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
    · exact PresentedGroup.mk_eq_one_iff.mp (lemma_8_2_gPres hY hW (hDw W hWD))
  · exact Subgroup.normalClosure_mono (Set.image_mono Set.subset_union_left)

theorem normalClosure_gΩDiskRels (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅)
    {Dw : Set (SMachineEmulation.Word Q Y)} (hDw : ∀ W ∈ Dw, S.Accepts W) :
    Subgroup.normalClosure (FreeGroup.mk '' gΩDiskRels S Ω Dw) =
      Subgroup.normalClosure (FreeGroup.mk '' gΩRels S Ω) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, hr | ⟨W, ⟨hWD, hW⟩, rfl⟩, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
    · exact PresentedGroup.mk_eq_one_iff.mp (lemma_8_2_gΩPres Ω hY hW (hDw W hWD))
  · exact Subgroup.normalClosure_mono (Set.image_mono Set.subset_union_left)

/-- **The disk presentation of `G(S)` presents `G(S)`** (W25 §8.2, W20 §7.2): if `Y_{s+1} = ∅`
and every word of `Dw` is accepted. -/
def gDiskEquiv (hY : S.Ys 0 = ∅) {Dw : Set (SMachineEmulation.Word Q Y)}
    (hDw : ∀ W ∈ Dw, S.Accepts W) : (gDiskPres S Dw).Group ≃* S.GGroup :=
  (presentedGroupEquivOfEq (normalClosure_gDiskRels hY hDw)).trans (gEquiv S)

@[simp] lemma gDiskEquiv_mk (hY : S.Ys 0 = ∅) {Dw : Set (SMachineEmulation.Word Q Y)}
    (hDw : ∀ W ∈ Dw, S.Accepts W) (x : FreeGroup S.Gen) :
    gDiskEquiv hY hDw (PresentedGroup.mk _ x) = PresentedGroup.mk (S.rels ∪ {S.hub}) x := rfl

/-- **The disk presentation of `G_Ω(S)` presents `G_Ω(S)`** (W25 §8.2, W20 §7.2): if
`Y_{s+1} = ∅` and every word of `Dw` is accepted. -/
def gΩDiskEquiv (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅) {Dw : Set (SMachineEmulation.Word Q Y)}
    (hDw : ∀ W ∈ Dw, S.Accepts W) : (gΩDiskPres S Ω Dw).Group ≃* S.GGroupΩ Ω :=
  (presentedGroupEquivOfEq (normalClosure_gΩDiskRels Ω hY hDw)).trans (gΩEquiv S Ω)

@[simp] lemma gΩDiskEquiv_mk (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅)
    {Dw : Set (SMachineEmulation.Word Q Y)} (hDw : ∀ W ∈ Dw, S.Accepts W) (x : FreeGroup S.Gen) :
    gΩDiskEquiv Ω hY hDw (PresentedGroup.mk _ x) =
      PresentedGroup.mk (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) x := rfl

/-- The disk presentations of W25 §8.2 present `G(S)`. -/
def gDiskEquiv_diskConfigs (hY : S.Ys 0 = ∅) (ℓ : SMachineEmulation.Word Q Y → ℕ) :
    (gDiskPres S (diskConfigs S ℓ)).Group ≃* S.GGroup :=
  gDiskEquiv hY fun _ hW => accepts_of_mem_diskConfigs S hW

/-- The disk presentations of W25 §8.2 present `G_Ω(S)`. -/
def gΩDiskEquiv_diskConfigs (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅)
    (ℓ : SMachineEmulation.Word Q Y → ℕ) :
    (gΩDiskPres S Ω (diskConfigs S ℓ)).Group ≃* S.GGroupΩ Ω :=
  gΩDiskEquiv Ω hY fun _ hW => accepts_of_mem_diskConfigs S hW

end DiskPres

/-! ### Lemmas 8.3 and 8.4 over the disk presentation of `G_Ω(S)` -/

section Lemma83

variable {S : RecSMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)}
  {Dw : Set (SMachineEmulation.Word Q Y)} {w : Word S.Gen} {D : Diagram (gΩDiskPres S Ω Dw) w}

/-- **Lemma 8.3(d) of W25** (W20 Lemma 8.1(4)): a dipole-free diagram over the disk presentation
of `G_Ω(S)` has no q-annuli. -/
theorem no_qAnnulus_gΩDisk (hD : D.DipoleFree) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsQAnnulus D m cell y :=
  (isSPres_gΩDiskPres S Ω Dw).no_qAnnulus hD m cell y

/-- **Lemma 8.3(c) of W25** (W20 Lemma 8.1(3)): a dipole-free diagram over the disk presentation
of `G_Ω(S)` has no a-annuli. -/
theorem no_aAnnulus_gΩDisk (hD : D.DipoleFree) (a : Y) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsAAnnulus D a m cell y :=
  (isSPres_gΩDiskPres S Ω Dw).no_aAnnulus hD a m cell y

/-- **Lemma 8.3(a) of W25** (W20 Lemma 8.1(1)), for q-bands running from the contour to the
contour: in a dipole-free diagram over the disk presentation of `G_Ω(S)`, such a q-band and a
θ-band have at most one common cell. -/
theorem tBand_qBand_cross_at_most_once_gΩDisk (hD : D.DipoleFree)
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart} (hB₁ : IsTBand D m₁ cell₁ y₁)
    {M : ℕ} {cQ : Fin M → D.Cell} {yQ : Fin (M + 1) → D.Dart} (hQ : IsQBand D M cQ yQ)
    (hQ0 : yQ 0 ∈ D.outside) (hQl : D.pairing.edge (yQ (Fin.last M)) ∈ D.outside)
    {i i' : Fin m₁} {j j' : Fin M} (h : cell₁ i = cQ j) (h' : cell₁ i' = cQ j') : i = i' :=
  (isSPres_gΩDiskPres S Ω Dw).tBand_qBand_cross_at_most_once hD hB₁ hQ hQ0 hQl h h'

/-- **Lemma 8.3(b) of W25** (W20 Lemma 8.1(2)), for θ-bands running from the contour to the
contour: in a dipole-free diagram over the disk presentation of `G_Ω(S)`, such a θ-band and an
a-band have at most one common cell. -/
theorem tBand_aBand_cross_at_most_once_gΩDisk (hD : D.DipoleFree) {a : Y}
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gΩDiskPres S Ω Dw).tBand_aBand_cross_at_most_once hD hT hT0 hTl hB₂ h h'

/-- **Lemma 8.4 of W25** (W20 Lemma 8.2), for a-bands of positive length: in a dipole-free diagram
over the disk presentation of `G_Ω(S)`, no a-band has two ends on an a-cell. -/
theorem no_aBand_two_ends_gΩDisk (hD : D.DipoleFree) {π : D.Cell} (hπ : IsACell (Ω := Ω) D π)
    {a : Y} {n : ℕ} {cB : Fin n → D.Cell} {yB : Fin (n + 1) → D.Dart} (hB : IsABand D a n cB yB)
    (hn : 0 < n) (h0 : yB 0 ∈ D.cellDarts π)
    (hl : D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π) : False :=
  (isSPres_gΩDiskPres S Ω Dw).no_aBand_two_ends_aCell hD hπ hB hn h0 hl

end Lemma83

end SDiagram

end

end BurnsideDehn
