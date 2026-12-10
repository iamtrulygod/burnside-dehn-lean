/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliCycle

/-!
# No q-annuli in minimal diagrams over `M(S)`

The second part of W25 Lemma 7.1 (Wagner, arXiv:2509.17841) and W20 Lemma 6.1 (Wagner,
arXiv:2010.05381): a minimal diagram over `M(S)` has no q-annulus.

## The argument

Take a q-annulus with no q-edge inside it (`Diagram.exists_innermost`); the cells inside are
`(θ, a)`-cells. The inner side of each cell `cell i` of the annulus carries exactly one θ-edge
`d i` (`IsQAnnulus.oneOf_t`). The θ-band starting at `d a` runs through cells inside the annulus
and, as there are no θ-annuli (`no_tAnnulus_of_isMinimal`), it comes back to the annulus at the
inner θ-edge `d b` of another cell (`exists_chord`): a *chord* from `a` to `b`.

* A chord keeps the rule of its θ-edges and reverses their sign (`IsChord.rule`, `IsChord.sign`).
* Chords do not cross (`IsChord.inside`): if a chord goes from `a` to `a + L`, the chord starting
  at a cell `a + i`, `0 < i < L`, ends at a cell `a + j`, `0 < j < L`. This is the Jordan curve
  theorem for the cycle of cells made of the segment `a, …, a + L` of the annulus and the chord
  (`Diagram.bigon_isCellCycle`).
* Hence a chord of least length joins two neighbouring cells of the annulus. Two neighbouring
  cells joined by a chord have the same relator; if they have the same orientation, their inner
  sides carry the same word and their inner θ-edges the same letter, against the sign rule of the
  chord; otherwise they form a dipole (`not_isChord_adjacent`).

## Main results

* `BurnsideDehn.SDiagram.no_qAnnulus_of_dipoleFree`: in a dipole-free diagram over `M(S)` without
  θ-annuli, no q-annulus has an inside free of q-edges.
* `BurnsideDehn.SDiagram.no_qAnnulus_of_isMinimal`: **no q-annuli** in a minimal diagram over
  `M(S)`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen}

omit [DecidableEq Y] in
lemma not_isZDart_q_t {P : Presentation S.Gen} {D : Diagram P w} {x : D.Dart}
    (hq : D.IsZDart (qLetters S) x) : ¬ D.IsZDart (tLetters S) x := by
  change isQ S (D.label x).1 = true at hq
  change ¬ isT S (D.label x).1 = true
  generalize (D.label x).1 = g at hq ⊢
  rcases g with q | a | t <;> simp_all [isQ, isT]

lemma oneOf_t_split_thetaQWord₁ (r : R) (k : Fin (S.N + 1)) :
    OneOf (isT S) (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹) := by
  refine ⟨tLetter S r (k + 1) true, ?_⟩
  simp only [List.filter_cons, (noneOf_aWord_t S _).filter_eq_nil]
  simp [tLetter, isT]

lemma oneOf_t_split_thetaQWord₂ (r : R) (k : Fin (S.N + 1)) :
    OneOf (isT S) (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
  refine ⟨tLetter S r k false, ?_⟩
  simp only [List.filter_append, (noneOf_aWord_t S _).filter_eq_nil]
  simp [tLetter, isT]

variable {D : Diagram (mPres S) w} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- Each side of a cell of a q-annulus over `M(S)` carries exactly one θ-letter. -/
lemma IsQAnnulus.oneOf_t (hA : IsQAnnulus D m cell y) (s : Bool) (i : Fin m) :
    OneOf (isT S) ((sideArc D cell y s i).map D.label) := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hA' : D.IsAnnulus {x | isQ S x = true} m cell y := hA
  obtain ⟨r, k, hrk⟩ := isTQCell_of_isZDart_q hP (hA.1.step i).mem' (hA.1.isZ _)
  have hsplit : Split (isQ S) (D.relator (cell i)) (qLetter S ((S.rule r).src k) true)
      (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹)
      (qLetter S ((S.rule r).tgt k) false)
      (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
    rw [hrk]
    exact split_thetaQWord_q S r k
  exact hA'.1.oneOf_sideArc i hsplit (oneOf_t_split_thetaQWord₁ r k)
    (oneOf_t_split_thetaQWord₂ r k) s

/-- A chord of a q-annulus: a θ-band from the inner θ-edge `d a` of `cell a` to the inner θ-edge
`d b` of `cell b`, through cells inside the annulus. -/
def IsChord (hA : D.IsAnnulus (qLetters S) m cell y) (s : Bool) (d : Fin m → D.Dart)
    (a b : Fin m) : Prop :=
  ∃ (n : ℕ) (cT : Fin (n + 2) → D.Cell) (yT : Fin (n + 3) → D.Dart),
    IsTBand D (n + 2) cT yT ∧ cT 0 = cell a ∧ cT (Fin.last _) = cell b ∧
      yT ⟨1, by omega⟩ = d a ∧ D.pairing.edge (yT ⟨n + 1, by omega⟩) = d b ∧
        ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → CellInside hA s (cT ⟨p, hp⟩)

section Chord

variable {hA : D.IsAnnulus (qLetters S) m cell y} {s : Bool} {d : Fin m → D.Dart} {a b : Fin m}

lemma IsChord.ne (h : IsChord hA s d a b) : a ≠ b := by
  rintro rfl
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  exact hT.edge_ne _ _ (h2.trans h1.symm)

/-- A chord keeps the rule of its θ-edges. -/
lemma IsChord.rule (h : IsChord hA s d a b) :
    ruleOf S (D.label (d a)).1 = ruleOf S (D.label (d b)).1 := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  rw [← h1, ← h2, D.paired]
  exact (IsTBand.rule_eq hP hT _).trans (IsTBand.rule_eq hP hT _).symm

/-- A chord reverses the sign of its θ-edges. -/
lemma IsChord.sign (h : IsChord hA s d a b) : (D.label (d a)).2 ≠ (D.label (d b)).2 := by
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  rw [← h1, ← h2, sign_edge, hT.sign_eq ⟨1, by omega⟩, hT.sign_eq ⟨n + 1, by omega⟩]
  cases (D.label (yT 0)).2 <;> simp

end Chord

/-- **Chords exist.** Without θ-annuli, the θ-band through the inner θ-edge of a cell of a q-annulus
with no q-edges inside comes back to the annulus at the inner θ-edge of a cell. -/
theorem exists_chord (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y) (hA : IsQAnnulus D m cell y)
    {s : Bool} (hs : InnerSide hA s)
    (hfree : ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart (qLetters S) x)
    {d : Fin m → D.Dart} (hd : ∀ i, d i ∈ sideArc D cell y s i ∧ isT S (D.label (d i)).1 = true)
    (a : Fin m) : ∃ b, IsChord hA s d a b := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hdt : D.IsZDart (tLetters S) (d a) := (hd a).2
  obtain ⟨M, cM, yM, i₀, hM, hyi, hy0, hyl⟩ := exists_maximal (forall_isBandCell_t hP) hnoT hdt
  have hdm := (hA.1.mem_sideArc (hd a).1).1
  have hi₀ : i₀.val ≠ 0 := by
    intro h0
    have h0' : i₀ = 0 := Fin.ext h0
    rw [h0'] at hyi
    exact D.not_mem_outside _ _ hdm (hyi ▸ hy0)
  obtain ⟨q, hq⟩ : ∃ q, i₀.val = q + 1 := ⟨i₀.val - 1, by omega⟩
  have hqM : q < M := by have := i₀.isLt; omega
  have yM_congr : ∀ p p' (hp : p < M + 1) (hp' : p' < M + 1), p = p' →
      yM ⟨p, hp⟩ = yM ⟨p', hp'⟩ := by
    intro p p' hp hp' h
    subst h
    rfl
  have cM_congr : ∀ p p' (hp : p < M) (hp' : p' < M), p = p' → cM ⟨p, hp⟩ = cM ⟨p', hp'⟩ := by
    intro p p' hp hp' h
    subst h
    rfl
  have hda : yM ⟨q + 1, by omega⟩ = d a := by
    rw [← hyi]
    exact yM_congr _ _ _ _ hq.symm
  -- the first cell of the band beyond `cell a` which is not inside the annulus
  let Pj : ℕ → Prop := fun j => ∃ (hj : q + 1 + j < M + 1), ∃ c, CellInside hA s c ∧
    D.pairing.edge (yM ⟨q + 1 + j, hj⟩) ∈ D.cellDarts c
  have hnot : ¬ Pj (M - q - 1) := by
    rintro ⟨hj, c, -, hc⟩
    have he : yM ⟨q + 1 + (M - q - 1), hj⟩ = yM (Fin.last M) :=
      yM_congr _ _ _ _ (by omega)
    rw [he] at hc
    exact D.not_mem_outside c _ hc hyl
  have hex : ∃ j, ¬ Pj j := ⟨_, hnot⟩
  classical
  obtain ⟨J, hJ, hJmin⟩ : ∃ J, ¬ Pj J ∧ ∀ j < J, Pj j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_not.mp (Nat.find_min hex hj)⟩
  have hJM : q + 1 + J ≤ M := by
    by_contra hlt
    exact hnot (hJmin _ (by omega))
  set z := yM ⟨q + 1 + J, by omega⟩ with hz
  have hzm : z ∈ D.cellDarts (cM ⟨q + J, by omega⟩) := by
    have := (hM.1.step ⟨q + J, by omega⟩).mem'
    rwa [hz, yM_congr _ (q + J + 1) _ (by omega) (by omega)]
  -- the dart `z` is on the inner side, off the annulus, and not a q-edge
  have hzprop : Side hA.dualPath s (Sum.inl z) ∧ ((∀ j : Fin m, y j.succ ≠ z) ∧
      ∀ j : Fin m, D.pairing.edge (y j.succ) ≠ z) ∧ ¬ D.IsZDart (qLetters S) z := by
    rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
    · have hza : z = d a := by
        rw [hz, ← hda]
        exact yM_congr _ _ _ _ (by omega)
      rw [hza]
      obtain ⟨h1, h2, h3⟩ := hA.1.mem_sideArc (hd a).1
      exact ⟨hA.side_sideArc s a (hd a).1, hA.not_path h1 h2 h3,
        hA.1.not_isZDart_of_mem_sideArc (hd a).1⟩
    · obtain ⟨hj, c, hc, hcm⟩ := hJmin (J - 1) (by omega)
      have hcm' : D.pairing.edge (yM ⟨q + J, by omega⟩) ∈ D.cellDarts c := by
        rwa [yM_congr _ (q + 1 + (J - 1)) _ hj (by omega)]
      have hc' : cM ⟨q + J, by omega⟩ = c := by
        have := (hM.1.step ⟨q + J, by omega⟩).mem
        exact D.cell_eq_of_mem _ _ _ this hcm'
      rw [hc'] at hzm
      exact ⟨hc z hzm, hA.not_path_of_cellInside hc hzm, hfree c hc z hzm⟩
  obtain ⟨hzs, ⟨hzg, hze⟩, hzq⟩ := hzprop
  rcases hA.edge_mem_cases hs hzs hzg hze hzq with ⟨c, hc, hcm⟩ | ⟨b, hb⟩
  · exact absurd ⟨by omega, c, hc, hcm⟩ hJ
  have hzt : isT S (D.label (D.pairing.edge z)).1 = true := isZDart_edge.mpr (hM.1.isZ _)
  have hzb : D.pairing.edge z = d b :=
    OneOf.eq_of_mem (IsQAnnulus.oneOf_t hA s b) hb (hd b).1 hzt (hd b).2
  have hbm := (hA.1.mem_sideArc hb).1
  have hJM' : q + 1 + J < M := by
    rcases Nat.lt_or_ge (q + 1 + J) M with h | h
    · exact h
    · exfalso
      have he : z = yM (Fin.last M) := yM_congr _ _ _ _ (by omega)
      rw [he] at hbm
      exact D.not_mem_outside _ _ hbm hyl
  refine ⟨b, J, fun p => cM ⟨q + p.val, by have := p.isLt; omega⟩,
    fun p => yM ⟨q + p.val, by have := p.isLt; omega⟩, hM.1.segment q (J + 1) (by omega),
    ?_, ?_, ?_, ?_, ?_⟩
  · have := (hM.1.step ⟨q, hqM⟩).mem'
    have h2 : yM (Fin.succ ⟨q, hqM⟩) = d a := by rw [← hda]; rfl
    rw [h2] at this
    exact D.cell_eq_of_mem _ _ _ this hdm
  · have := (hM.1.step ⟨q + 1 + J, hJM'⟩).mem
    have h2 : D.pairing.edge (yM (Fin.castSucc ⟨q + 1 + J, hJM'⟩)) = d b := by
      rw [← hzb, hz]
      rfl
    rw [h2] at this
    have h3 := D.cell_eq_of_mem _ _ _ this (hA.1.mem_sideArc (hd b).1).1
    simp only [Fin.val_last]
    rw [cM_congr _ (q + 1 + J) _ hJM' (by omega)]
    exact h3
  · simp only
    exact hda
  · simp only
    rw [← hzb, hz, yM_congr _ (q + 1 + J) _ (by omega) (by omega)]
  · intro p hp hp0 hp1
    obtain ⟨hj, c, hc, hcm⟩ := hJmin (p - 1) (by omega)
    have hcm' : D.pairing.edge (yM ⟨q + p, by omega⟩) ∈ D.cellDarts c := by
      rwa [yM_congr _ (q + 1 + (p - 1)) _ hj (by omega)]
    have := (hM.1.step ⟨q + p, by omega⟩).mem
    have hc' : cM ⟨q + p, by omega⟩ = c := D.cell_eq_of_mem _ _ _ this hcm'
    simp only
    rw [hc']
    exact hc

/-- **Neighbouring cells are not joined by a chord.** -/
theorem not_isChord_adjacent (hD : D.DipoleFree) (hA : IsQAnnulus D m cell y) {s : Bool}
    {d : Fin m → D.Dart} (hd : ∀ i, d i ∈ sideArc D cell y s i ∧ isT S (D.label (d i)).1 = true)
    {a b : Fin m} (hab : a ≠ b) (hb : b = finRotate m a)
    (hrule : ruleOf S (D.label (d a)).1 = ruleOf S (D.label (d b)).1)
    (hsign : (D.label (d a)).2 ≠ (D.label (d b)).2) : False := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hA' : D.IsAnnulus {x | isQ S x = true} m cell y := hA
  set x := y a.succ with hx
  have hxa : x ∈ D.cellDarts (cell a) := (hA.1.step a).mem'
  have hxb : D.pairing.edge x ∈ D.cellDarts (cell b) := by
    rw [hx, hA.y_succ_eq, ← hb]
    exact (hA.1.step b).mem
  have hxq : D.IsZDart (qLetters S) x := hA.1.isZ _
  obtain ⟨r, k, hrk⟩ := isTQCell_of_isZDart_q hP hxa hxq
  obtain ⟨r', k', hrk'⟩ := isTQCell_of_isZDart_q hP hxb (isZDart_edge.mpr hxq)
  have hkk : k = k' := by
    have h1 := partOf_of_relator_eq_thetaQWord hrk hxa hxq
    have h2 := partOf_of_relator_eq_thetaQWord hrk' hxb (isZDart_edge.mpr hxq)
    rw [D.paired] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have hrr : r = r' := by
    have h1 := ruleOf_of_relator_eq_thetaQWord hrk (hA.1.mem_sideArc (hd a).1).1 (hd a).2
    have h2 := ruleOf_of_relator_eq_thetaQWord hrk' (hA.1.mem_sideArc (hd b).1).1 (hd b).2
    rw [h1, h2] at hrule
    exact Option.some.inj hrule
  subst hkk hrr
  have hrel : D.relator (cell a) = D.relator (cell b) := hrk.trans hrk'.symm
  have hsplit : Split (isQ S) (D.relator (cell a)) (qLetter S ((S.rule r).src k) true)
      (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹)
      (qLetter S ((S.rule r).tgt k) false)
      (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
    rw [hrk]
    exact split_thetaQWord_q S r k
  by_cases hinv : D.inverted (cell a) = D.inverted (cell b)
  · obtain ⟨z₁, P₁, z₂, P₂, hs, hz⟩ := hsplit.signedWord (by simp [qLetter]) (!D.inverted (cell a))
    have heq := hA'.1.sideArc_label_eq hs hz hrel hinv s
    have h1 : D.label (d a) ∈ (sideArc D cell y s a).map D.label := List.mem_map_of_mem (hd a).1
    have h2 : D.label (d b) ∈ (sideArc D cell y s a).map D.label := by
      rw [heq]
      exact List.mem_map_of_mem (hd b).1
    exact hsign (congrArg Prod.snd ((IsQAnnulus.oneOf_t hA s a).eq h1 h2 (hd a).2 (hd b).2))
  · have htwo : TwoOf (isQ S) (signedWord (D.relator (cell a)) (!D.inverted (cell a))) := by
      rw [hrk]
      exact (thetaQWord_twoOf_q S r k).signedWord _
    exact hD (cell a) (cell b) x (isDipole_of_relator_eq (fun h => hab (hA.1.injective h)) hxa hxb
      hrel hinv (fun z hz hl => eq_of_label_eq_of_twoOf htwo hxa hz hxq hl))

/-- **Chords do not cross.** If a chord joins `a` and `a + L`, the chord starting at `a + i`,
`0 < i < L`, ends at some `a + j` with `0 < j < L`. -/
theorem IsChord.inside (hA : IsQAnnulus D m cell y) {s : Bool} (hs : InnerSide hA s)
    {d : Fin m → D.Dart} (hd : ∀ i, d i ∈ sideArc D cell y s i ∧ isT S (D.label (d i)).1 = true)
    {a : Fin m} {L : ℕ} (hLm : L < m) (hab : IsChord hA s d a ((finRotate m ^ L) a))
    {i : ℕ} (hi : 0 < i) (hiL : i < L) {e : Fin m}
    (hce : IsChord hA s d ((finRotate m ^ i) a) e) :
    ∃ j, 0 < j ∧ j < L ∧ e = (finRotate m ^ j) a := by
  obtain ⟨n, cT, yT, hT, hT0, hTl, hT1, hTn, hTmid⟩ := hab
  obtain ⟨n', cT', yT', hT', -, -, hT'1, hT'n, hT'mid⟩ := hce
  have hZ : ∀ x, D.IsZDart (qLetters S) x → ¬ D.IsZDart (tLetters S) x := fun x hx =>
    not_isZDart_q_t hx
  have hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, cT ⟨p, hp⟩ ≠ cell j :=
    fun p hp h1 h2 j he => hA.not_cellInside_cell s j (he ▸ hTmid p hp h1 h2)
  have hC := bigon_isCellCycle hA a (L := L) (by omega) hLm hT hT0 hTl hmid hZ
  set gC := bigonDart D y a L yT with hgC
  set cellC := bigonCell D cell a L cT with hcellC
  -- the cells of the cycle at index `L` and beyond
  have hcellL : cellC ⟨L, by omega⟩ = cell ((finRotate m ^ L) a) := by
    rw [hcellC, bigonCell_of_ge _ (by simp), show L + n + 1 - L = n + 1 by omega,
      bandCellN_eq _ (by omega)]
    exact hTl
  have hgL : gC ⟨L, by omega⟩ = d ((finRotate m ^ L) a) := by
    rw [hgC, bigonDart_of_ge _ (by simp), show L + n + 1 - L = n + 1 by omega,
      bandDartN_eq _ (by omega)]
    exact hTn
  have hgLast : D.pairing.edge (gC ⟨L + n, by omega⟩) = d a := by
    rw [hgC, bigonDart_of_ge _ (by simp), show L + n + 1 - (L + n) = 1 by omega,
      bandDartN_eq _ (by omega), D.pairing.edge_edge]
    exact hT1
  have hinL : inDart D gC ⟨L, by omega⟩ = D.pairing.edge (y ((finRotate m ^ L) a).castSucc) :=
    bigon_inDart hA a _ (by simp; omega) (by simp)
  -- the cells of the cycle are cells of the annulus or middle cells of the chord
  have hcell_cases : ∀ t : Fin (L + n + 1), (∃ j, cellC t = cell j) ∨
      ∃ q : ℕ, ∃ hq : q < n + 2, 0 < q ∧ q < n + 1 ∧ cellC t = cT ⟨q, hq⟩ ∧
        t.val = L + n + 1 - q := by
    intro t
    by_cases ht : t.val < L
    · exact Or.inl ⟨_, bigonCell_of_lt t ht⟩
    · by_cases ht' : t.val = L
      · left
        refine ⟨(finRotate m ^ L) a, ?_⟩
        rw [← hcellL]
        exact congrArg cellC (Fin.ext ht')
      · right
        refine ⟨L + n + 1 - t.val, by omega, by omega, by omega, ?_, by omega⟩
        rw [hcellC, bigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
  -- **Step A**: the inner θ-edge of `cell (a + i)` is on side `s` of the cycle
  set c := (finRotate m ^ i) a with hc
  have hdC : d c ∈ cycleArc D cellC gC s ⟨i, by omega⟩ := by
    rw [hcellC, hgC, bigon_cycleArc hA a _ hi hiL s]
    exact (hd c).1
  -- **Step B**: the cells of the annulus beyond `a + L` lie on side `!s`
  have hoffA : ∀ j, L < j → j < m → ∀ t, cellC t ≠ cell ((finRotate m ^ j) a) := by
    intro j hj hjm t ht
    rcases hcell_cases t with ⟨j', hj'⟩ | ⟨q, hq, hq0, hq1, hq', -⟩
    · by_cases htL : t.val < L
      · rw [hcellC, bigonCell_of_lt t htL] at ht
        have := finRotate_pow_injOn a (by omega) hjm (hA.1.injective ht)
        omega
      · by_cases htL' : t.val = L
        · have h1 : cellC t = cellC ⟨L, by omega⟩ := congrArg cellC (Fin.ext htL')
          rw [h1, hcellL] at ht
          have := finRotate_pow_injOn a hLm hjm (hA.1.injective ht)
          omega
        · rw [hcellC, bigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)] at ht
          exact hmid _ _ (by omega) (by omega) _ ht
    · rw [hq'] at ht
      exact hmid _ _ hq0 hq1 _ ht
  have hcorner : y ((finRotate m ^ L) a).succ ∈ cycleArc D cellC gC (!s) ⟨L, by omega⟩ := by
    set b := (finRotate m ^ L) a with hb
    have hst := hA.1.step b
    have hn := (D.cellDarts_isBoundary (cell b)).nodup
    have hdb := (hd b).1
    cases s
    · have h := (arc_cyclic hn hst.mem hst.mem' hst.ne hdb).1
      simp only [Bool.not_false, cycleArc_true]
      rw [hcellL, hgL, hinL]
      exact h
    · have h := (arc_cyclic hn hst.mem' hst.mem hst.ne.symm hdb).2
      simp only [Bool.not_true, cycleArc_false]
      rw [hcellL, hgL, hinL]
      exact h
  have hbeyond : ∀ t j, j = L + 1 + t → j < m →
      ∀ x ∈ D.cellDarts (cell ((finRotate m ^ j) a)), Side hC.dualPath (!s) (Sum.inl x) := by
    intro t
    induction t with
    | zero =>
      intro j hj hjm x hx
      subst hj
      obtain ⟨h1, h2, h3⟩ := hC.mem_cycleArc hcorner
      obtain ⟨hg, he⟩ := hC.not_path h1 h2 h3
      have hs1 := hC.side_cycleArc (!s) _ hcorner
      have hs2 := (side_iff_of_components _ (hC.components_edge hg he)).mp hs1
      have hm := hA.edge_mem_pow a L
      exact (side_iff_of_components _
        (hC.components_of_not_mem (hoffA _ (by omega) hjm) hm hx)).mp hs2
    | succ t ih =>
      intro j hj hjm x hx
      subst hj
      have hm' := (hA.1.step ((finRotate m ^ (L + 1 + t)) a)).mem'
      have hs1 := ih _ rfl (by omega) _ hm'
      obtain ⟨hg, he⟩ := hC.not_path_of_not_mem (hoffA _ (by omega) (by omega)) hm'
      have hs2 := (side_iff_of_components _ (hC.components_edge hg he)).mp hs1
      have hm := hA.edge_mem_pow a (L + 1 + t)
      rw [show L + 1 + t + 1 = L + 1 + (t + 1) by omega] at hm
      exact (side_iff_of_components _
        (hC.components_of_not_mem (hoffA _ (by omega) hjm) hm hx)).mp hs2
  -- **Step C**: the chord from `a + i` stays on side `s`
  have hwalk : ∀ p, 1 ≤ p → ∀ hp : p ≤ n' + 1,
      Side hC.dualPath s (Sum.inl (yT' ⟨p, by omega⟩)) ∧
        (∀ j, gC j ≠ yT' ⟨p, by omega⟩) ∧ ∀ j, D.pairing.edge (gC j) ≠ yT' ⟨p, by omega⟩ := by
    intro p hp1
    induction p with
    | zero => omega
    | succ p ih =>
      intro hp
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        have h1 : yT' ⟨0 + 1, by omega⟩ = d c := hT'1
        rw [h1]
        obtain ⟨h2, h3, h4⟩ := hC.mem_cycleArc hdC
        exact ⟨hC.side_cycleArc s _ hdC, hC.not_path h2 h3 h4⟩
      · obtain ⟨hs1, hg, he⟩ := ih hp0 (by omega)
        have hs2 := (side_iff_of_components _ (hC.components_edge hg he)).mp hs1
        have hst := hT'.step ⟨p, by omega⟩
        have hin := hT'mid p (by omega) hp0 (by omega)
        have hem : D.pairing.edge (yT' ⟨p, by omega⟩) ∈ D.cellDarts (cT' ⟨p, by omega⟩) := hst.mem
        have hoff : ∀ t, cellC t ≠ cT' ⟨p, by omega⟩ := by
          intro t ht
          rcases hcell_cases t with ⟨j', hj'⟩ | ⟨q, hq, hq0, hq1, hq', htq⟩
          · rw [hj'] at ht
            exact hA.not_cellInside_cell s j' (ht ▸ hin)
          · rw [hq'] at ht
            have hstq := hT.step ⟨q, hq⟩
            rw [ht] at hstq
            rcases hstq.only _ hem (isZDart_edge.mpr (hT'.isZ _)) with h | h
            · -- `yT' p = yT q`, the reverse of a dart of the cycle
              apply he t
              have h' : gC t = D.pairing.edge (yT ⟨q, by omega⟩) := by
                rw [hgC, bigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
                exact congrArg (fun z => D.pairing.edge (yT z)) (Fin.ext (by
                  show L + n + 1 - t.val = q
                  omega))
              have hy := congrArg D.pairing.edge h
              rw [D.pairing.edge_edge, D.pairing.edge_edge] at hy
              rw [h', D.pairing.edge_edge, hy]
              rfl
            · -- `yT' p = edge (yT (q + 1))`, a dart of the cycle
              set t₂ : Fin (L + n + 1) := ⟨L + n - q, by omega⟩ with ht₂
              have ht₂v : t₂.val = L + n - q := rfl
              apply hg t₂
              have h' : gC t₂ = D.pairing.edge (yT ⟨q + 1, by omega⟩) := by
                rw [hgC, bigonDart_of_ge t₂ (by omega), bandDartN_eq _ (by omega)]
                exact congrArg (fun z => D.pairing.edge (yT z)) (Fin.ext (by
                  show L + n + 1 - t₂.val = q + 1
                  omega))
              have hy := congrArg D.pairing.edge h
              rw [D.pairing.edge_edge] at hy
              rw [h', hy]
              rfl
        have hnext : yT' ⟨p + 1, by omega⟩ ∈ D.cellDarts (cT' ⟨p, by omega⟩) := hst.mem'
        refine ⟨(side_iff_of_components _ (hC.components_of_not_mem hoff hem hnext)).mp hs2,
          hC.not_path_of_not_mem hoff hnext⟩
  -- **Step D**: where the chord from `a + i` ends
  obtain ⟨hs1, hg, he⟩ := hwalk (n' + 1) (by omega) le_rfl
  have hs2 := (side_iff_of_components _ (hC.components_edge hg he)).mp hs1
  rw [hT'n] at hs2
  obtain ⟨j, hjm, rfl⟩ := exists_finRotate_pow_eq a e
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    exfalso
    apply hg ⟨L + n, by omega⟩
    rw [← D.pairing.edge_edge (yT' _), hT'n, pow_zero, Perm.one_apply, ← hgLast,
      D.pairing.edge_edge]
  by_cases hjL : j < L
  · exact ⟨j, hj0, hjL, rfl⟩
  by_cases hjL' : j = L
  · subst hjL'
    exfalso
    apply he ⟨j, by omega⟩
    rw [hgL, ← hT'n, D.pairing.edge_edge]
  · exfalso
    have hdm := (hA.1.mem_sideArc (hd ((finRotate m ^ j) a)).1).1
    have h3 := hbeyond (j - L - 1) j (by omega) hjm _ hdm
    cases s
    · exact not_side_both hC.dualPath dual_genusZero' hs2 h3
    · exact not_side_both hC.dualPath dual_genusZero' hs2 h3

/-- **No q-annuli with no q-edges inside** over `M(S)`: in a dipole-free diagram over `M(S)` without
θ-annuli, no q-annulus has an inner side whose cells have no q-edges. -/
theorem no_qAnnulus_of_dipoleFree (hD : D.DipoleFree) (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y)
    (hA : IsQAnnulus D m cell y) {s : Bool} (hs : InnerSide hA s)
    (hfree : ∀ c, CellInside hA s c → ∀ x ∈ D.cellDarts c, ¬ D.IsZDart (qLetters S) x) :
    False := by
  have hex : ∀ i, ∃ z, z ∈ sideArc D cell y s i ∧ isT S (D.label z).1 = true := fun i =>
    OneOf.exists_mem (IsQAnnulus.oneOf_t hA s i)
  choose d hd using hex
  have hd' : ∀ i, d i ∈ sideArc D cell y s i ∧ isT S (D.label (d i)).1 = true := hd
  have hchord := exists_chord hnoT hA hs hfree hd'
  let G : ℕ → Prop := fun L => ∃ a, L < m ∧ IsChord hA s d a ((finRotate m ^ L) a)
  have hG : ∃ L, G L := by
    obtain ⟨b, hb⟩ := hchord ⟨0, hA.2.1⟩
    obtain ⟨j, hj, hjb⟩ := exists_finRotate_pow_eq ⟨0, hA.2.1⟩ b
    exact ⟨j, ⟨0, hA.2.1⟩, hj, hjb ▸ hb⟩
  classical
  obtain ⟨L, ⟨a, hLm, hab⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL | hL
  · interval_cases L
    · exact hab.ne (by simp)
    · exact not_isChord_adjacent hD hA hd' hab.ne (by simp) hab.rule hab.sign
  · obtain ⟨e, hce⟩ := hchord ((finRotate m ^ 1) a)
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChord.inside hA hs hd' hLm hab one_pos (by omega) hce
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact hce.ne rfl
    have hGj : G (j - 1) := by
      refine ⟨(finRotate m ^ 1) a, by omega, ?_⟩
      have he : (finRotate m ^ (j - 1)) ((finRotate m ^ 1) a) = (finRotate m ^ j) a := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **No q-annuli** (W25 Lemma 7.1, W20 Lemma 6.1): a minimal diagram over `M(S)` has no
q-annulus. -/
theorem no_qAnnulus_of_isMinimal (hD : D.IsMinimal) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsQAnnulus D m cell y := by
  intro hA0
  by_cases ho : D.outside = []
  · have hw := Diagram.eq_nil_of_outside_eq_nil D ho
    subst hw
    have h0 := hD (Diagram.empty _)
    rw [Diagram.area_empty] at h0
    have h1 : Fintype.card D.Cell = 0 := Nat.le_zero.mp h0
    exact (Fintype.card_eq_zero_iff.mp h1).false (cell ⟨0, hA0.2.1⟩)
  · obtain ⟨m, cell, y, hA, s, hs, hfree⟩ := exists_innermost (hD.components ho) ho
      (forall_isBandCell_q (mRels_subset ∅)) ⟨m, cell, y, hA0⟩
    exact no_qAnnulus_of_dipoleFree hD.dipoleFree (no_tAnnulus_of_isMinimal hD) hA hs hfree

end SDiagram

end

end BurnsideDehn
