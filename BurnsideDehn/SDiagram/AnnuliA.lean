/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliCross

/-!
# a-annuli and `(θ, a)`-annuli in minimal diagrams over `M(S)`

The remaining parts of W25 Lemma 7.1 (Wagner, arXiv:2509.17841) and W20 Lemma 6.1 (Wagner,
arXiv:2010.05381): a minimal diagram over `M(S)` has no a-annuli and no `(θ, a)`-annuli, and so a
θ-band and an a-band have at most one common cell. As in the papers, an a-band consists of
`(θ, a)`-cells (`IsABand`).

## The argument

* **a-annuli.** Each side of a cell `θ_i a θ_i⁻¹ a⁻¹` of an a-band carries exactly one θ-edge
  (`IsABand.oneOf_t`). An a-annulus is a cycle of cells (`Diagram.IsAnnulus.isCellCycle`); the
  θ-band through the inner θ-edge of one of its cells comes back to the inner θ-edge of another
  (`exists_chordC`, no θ-annuli), chords do not cross (`IsChordC.inside`), and a chord of least
  length joins two neighbouring cells. That is impossible in a dipole-free diagram
  (`not_adjacent_a`): the letter `a` fixes the index of the θ-letters of a `(θ, a)`-cell, so two
  neighbouring cells with θ-edges of the same rule have the same relator.
* **`(θ, a)`-annuli.** Let a θ-band and an a-band cross twice. Extend the θ-band to a θ-band `T`
  from the contour to the contour and take two crossings that are consecutive along the a-band `A`:
  cells `A j₀ = T q₀` and `A (j₀ + k) = T q₁`. The segment of `A` and the segment of `T` between
  them form a cycle of cells. At a corner, if the dart of `T` leaving the cycle lies on the inner
  side, `T` walked from there meets the cycle again (`IsCellCycle.exists_hit`) at a cell of `T`
  outside the segment, which is impossible. So the inner side of each corner lies in a side of `T`,
  which at a `(θ, a)`-cell is the single dart of `A`: the corners have nothing on their inner
  sides, and the darts of `T` at the corners lie on the inner side of `A`. The rest is the chord
  argument of the `(θ, q)` case, with `not_adjacent_a`.

The corner condition of the papers is not needed here either.

## Main results

* `BurnsideDehn.SDiagram.no_aAnnulus_of_isMinimal`: **no a-annuli** in a minimal diagram over
  `M(S)`.
* `BurnsideDehn.SDiagram.tBand_aBand_cross_at_most_once_of_isMinimal`: in a minimal diagram over
  `M(S)` a θ-band and an a-band have at most one common cell.
* `BurnsideDehn.SDiagram.no_crossAnnulusA_of_isMinimal`: **no `(θ, a)`-annuli** in a minimal
  diagram over `M(S)`.
* `BurnsideDehn.SDiagram.exists_maximal_tBand_of_isMinimal`,
  `BurnsideDehn.SDiagram.exists_maximal_qBand_of_isMinimal`: in a minimal diagram over `M(S)`,
  maximal θ-bands and q-bands start and end on the contour.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

namespace Diagram

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}
  {Z : Set X} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- An annulus is a cycle of cells. -/
theorem IsAnnulus.isCellCycle (hA : D.IsAnnulus Z m cell y) :
    D.IsCellCycle m cell (fun i => y i.succ) where
  pos := hA.2.1
  mem i := (hA.1.step i).mem'
  mem_edge i := by
    rw [hA.y_succ_eq]
    exact (hA.1.step _).mem
  injective := hA.1.injective
  edge_ne _ _ := hA.1.edge_ne _ _

/-- The sides of the cells of an annulus, seen as a cycle of cells, are the sides of the band. -/
lemma IsAnnulus.cycleArc_eq (hA : D.IsAnnulus Z m cell y) (s : Bool) (i : Fin m) :
    cycleArc D cell (fun i => y i.succ) s i = sideArc D cell y s i := by
  have h : inDart D (fun i => y i.succ) i = D.pairing.edge (y i.castSucc) :=
    (hA.edge_castSucc_eq i).symm
  cases s <;> simp only [cycleArc_false, cycleArc_true, sideArc_false, sideArc_true, h]

/-- The darts of a list labelled by a one-letter word are all equal. -/
lemma eq_of_length_map_label {A : List D.Dart} (h : (A.map D.label).length = 1) {x x' : D.Dart}
    (hx : x ∈ A) (hx' : x' ∈ A) : x = x' := by
  rw [List.length_map] at h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h
  rw [List.mem_singleton] at hx hx'
  rw [hx, hx']

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

lemma not_isZDart_a_t {P : Presentation S.Gen} {D : Diagram P w} {a : Y} {x : D.Dart}
    (ha : D.IsZDart (aLetters S a) x) : ¬ D.IsZDart (tLetters S) x := by
  change isLetter S a (D.label x).1 = true at ha
  change ¬ isT S (D.label x).1 = true
  generalize (D.label x).1 = g at ha ⊢
  rcases g with q | b | t <;> simp_all [isLetter, isT]

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- The cells of an a-band of the letter `a` are `(θ, a)`-cells of the letter `a`. -/
lemma IsABand.relator_eq {a : Y} (hB : IsABand D a m cell y) (i : Fin m) :
    ∃ r k, a ∈ (S.rule r).dom ∩ S.Ys k ∧ D.relator (cell i) = thetaAWord S r k a := by
  obtain ⟨r, k, a', ha', hrk⟩ := hB.2 i
  have hxa : (D.label (y i.succ)).1 = aGen S a := (mem_aLetters S).mp (hB.1.isZ _)
  have h1 := gen_of_relator_eq_thetaAWord hrk (hB.1.step i).mem' (not_isZDart_a_t (hB.1.isZ _))
  rw [hxa] at h1
  obtain rfl := aGen_injective S h1
  exact ⟨r, k, ha', hrk⟩

/-- Each side of a cell of an a-band over `M(S)` carries exactly one θ-letter. -/
lemma IsABand.oneOf_t {a : Y} (hB : IsABand D a m cell y) (s : Bool) (i : Fin m) :
    OneOf (isT S) ((sideArc D cell y s i).map D.label) := by
  have hB' : D.IsBand {x | isLetter S a x = true} m cell y := hB.1
  obtain ⟨r, k, -, hrk⟩ := hB.relator_eq i
  have hsplit : Split (isLetter S a) (D.relator (cell i)) (aLetter S a true)
      [tLetter S r k false] (aLetter S a false) [tLetter S r k true] := by
    rw [hrk]
    exact split_thetaAWord_a S r k a
  exact hB'.oneOf_sideArc i hsplit ⟨tLetter S r k false, by simp [tLetter, isT]⟩
    ⟨tLetter S r k true, by simp [tLetter, isT]⟩ s

/-- **Neighbouring cells of an a-band** cannot carry, on the same side, θ-edges of the same rule
and of opposite signs, in a dipole-free diagram over `M(S)`. Here the band enters `cell j` from
`cell i`. -/
theorem not_adjacent_a (hD : D.DipoleFree) {a : Y} (hB : IsABand D a m cell y) {s : Bool}
    {i j : Fin m} (hij : i ≠ j) (hx : D.pairing.edge (y i.succ) ∈ D.cellDarts (cell j))
    {d₀ d₁ : D.Dart} (h₀ : d₀ ∈ sideArc D cell y s i) (ht₀ : isT S (D.label d₀).1 = true)
    (h₁ : d₁ ∈ sideArc D cell y s j) (ht₁ : isT S (D.label d₁).1 = true)
    (hrule : ruleOf S (D.label d₀).1 = ruleOf S (D.label d₁).1)
    (hsign : (D.label d₀).2 ≠ (D.label d₁).2) : False := by
  have hB' : D.IsBand {x | isLetter S a x = true} m cell y := hB.1
  have hab : cell i ≠ cell j := fun h => hij (hB.1.injective h)
  have hxa : y i.succ ∈ D.cellDarts (cell i) := (hB.1.step i).mem'
  have hxq : D.IsZDart (aLetters S a) (y i.succ) := hB.1.isZ _
  obtain ⟨r, k, hak, hrk⟩ := hB.relator_eq i
  obtain ⟨r', k', hak', hrk'⟩ := hB.relator_eq j
  have hkk : k = k' := by
    have h1 : S.sec a = k := hak.2
    have h2 : S.sec a = k' := hak'.2
    exact h1.symm.trans h2
  have hrr : r = r' := by
    have h1 := ruleOf_of_relator_eq_thetaAWord hrk (hB.1.mem_sideArc h₀).1 ht₀
    have h2 := ruleOf_of_relator_eq_thetaAWord hrk' (hB.1.mem_sideArc h₁).1 ht₁
    rw [h1, h2] at hrule
    exact Option.some.inj hrule
  subst hkk hrr
  have hrel : D.relator (cell i) = D.relator (cell j) := hrk.trans hrk'.symm
  have hsplit : Split (isLetter S a) (D.relator (cell i)) (aLetter S a true)
      [tLetter S r k false] (aLetter S a false) [tLetter S r k true] := by
    rw [hrk]
    exact split_thetaAWord_a S r k a
  by_cases hinv : D.inverted (cell i) = D.inverted (cell j)
  · obtain ⟨z₁, P₁, z₂, P₂, hs, hz⟩ :=
      hsplit.signedWord (by simp [aLetter]) (!D.inverted (cell i))
    have heq := hB'.sideArc_label_eq hs hz hrel hinv s
    have h1 : D.label d₀ ∈ (sideArc D cell y s i).map D.label := List.mem_map_of_mem h₀
    have h2 : D.label d₁ ∈ (sideArc D cell y s i).map D.label := by
      rw [heq]
      exact List.mem_map_of_mem h₁
    exact hsign (congrArg Prod.snd ((IsABand.oneOf_t hB s i).eq h1 h2 ht₀ ht₁))
  · have htwo : TwoOf (isLetter S a)
        (signedWord (D.relator (cell i)) (!D.inverted (cell i))) := by
      rw [hrk]
      exact (thetaAWord_twoOf_a S r k a).signedWord _
    exact hD (cell i) (cell j) (y i.succ) (isDipole_of_relator_eq hab hxa hx hrel hinv
      (fun z hz hl => eq_of_label_eq_of_twoOf htwo hxa hz hxq hl))

/-! ### No a-annuli -/

/-- **No a-annuli** in a connected dipole-free diagram over `M(S)` with nonempty contour and without
θ-annuli. -/
theorem no_aAnnulus_of_dipoleFree (hD : D.DipoleFree) (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ []) {a : Y}
    (hA : IsAAnnulus D a m cell y) : False := by
  have hB : IsABand D a m cell y := ⟨hA.1.1, hA.2⟩
  have hC := hA.1.isCellCycle
  obtain ⟨s, hs⟩ := hC.exists_innerSide hconn ho
  have hex : ∀ i : Fin m, ∃ z, z ∈ sideArc D cell y s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (IsABand.oneOf_t hB s i)
  choose d hd using hex
  have hcyc := hA.1.cycleArc_eq s
  have hdc : ∀ i, d i ∈ cycleArc D cell (fun i => y i.succ) s i := fun i => by
    rw [hcyc]
    exact (hd i).1
  have hdall : ∀ i, d i ∈ D.cellDarts (cell i) := fun i => (hB.1.mem_sideArc (hd i).1).1
  have hbad : ∀ i, ∀ x ∈ cycleArc D cell (fun i => y i.succ) s i, isT S (D.label x).1 = true →
      True ∧ x = d i := by
    intro i x hx hxt
    rw [hcyc] at hx
    exact ⟨trivial, OneOf.eq_of_mem (IsABand.oneOf_t hB s i) hx (hd i).1 hxt (hd i).2⟩
  -- a chord of least length
  let G : ℕ → Prop := fun L => L < m ∧ ∃ b : Fin m, IsChordC hC s d b ((finRotate m ^ L) b)
  have hG : ∃ L, G L := by
    obtain ⟨e, -, he⟩ := exists_chordC hnoT hC hs hbad (hdc ⟨0, hA.1.2.1⟩) (hd _).2
    obtain ⟨L, hL, hLe⟩ := exists_finRotate_pow_eq (⟨0, hA.1.2.1⟩ : Fin m) e
    refine ⟨L, hL, ⟨0, hA.1.2.1⟩, ?_⟩
    rw [hLe]
    exact he
  classical
  obtain ⟨L, ⟨hLm, b, hch⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · interval_cases L
    · exact hch.ne (by rw [pow_zero, Perm.one_apply])
    · -- two neighbouring cells joined by a chord
      have he : (finRotate m ^ 1) b = finRotate m b := by rw [pow_one]
      have hrule := hch.rule
      have hsign := hch.sign
      have hne := hch.ne
      rw [he] at hrule hsign hne
      have hx : D.pairing.edge (y b.succ) ∈ D.cellDarts (cell (finRotate m b)) := by
        rw [hA.1.y_succ_eq]
        exact (hA.1.1.step _).mem
      exact not_adjacent_a hD hB hne hx (hd b).1 (hd b).2 (hd _).1 (hd _).2 hrule hsign
  · obtain ⟨e, -, hce⟩ := exists_chordC hnoT hC hs hbad (hdc ((finRotate m ^ 1) b)) (hd _).2
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordC.inside hC hdall (by omega : 1 ≤ L) hLm
      (fun i _ => not_isZDart_a_t (hB.1.isZ _)) hch (hdc _) (i := 1) one_pos (by omega)
      (hdc _) hce
    have hGj : G (j - 1) := by
      refine ⟨by omega, (finRotate m ^ 1) b, ?_⟩
      have he : (finRotate m ^ (j - 1)) ((finRotate m ^ 1) b) = (finRotate m ^ j) b := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **No a-annuli** (W25 Lemma 7.1, W20 Lemma 6.1): a minimal diagram over `M(S)` has no
a-annulus. -/
theorem no_aAnnulus_of_isMinimal (hD : D.IsMinimal) (a : Y) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsAAnnulus D a m cell y := by
  intro hA
  by_cases ho : D.outside = []
  · have hw := Diagram.eq_nil_of_outside_eq_nil D ho
    subst hw
    have h0 := hD (Diagram.empty _)
    rw [Diagram.area_empty] at h0
    have h1 : Fintype.card D.Cell = 0 := Nat.le_zero.mp h0
    exact (Fintype.card_eq_zero_iff.mp h1).false (cell ⟨0, hA.1.2.1⟩)
  · exact no_aAnnulus_of_dipoleFree hD.dipoleFree (no_tAnnulus_of_isMinimal hD)
      (hD.components ho) ho hA

/-! ### `(θ, a)`-annuli -/

/-- Each side of a θ-band at a `(θ, a)`-cell is a single dart. -/
lemma IsTBand.eq_of_mem_sideArc {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hT : IsTBand D M cT yT) {i : Fin M} (hi : IsTACell D (cT i)) {s : Bool} {x x' : D.Dart}
    (hx : x ∈ sideArc D cT yT s i) (hx' : x' ∈ sideArc D cT yT s i) : x = x' := by
  have hT' : D.IsBand {x | isT S x = true} M cT yT := hT
  obtain ⟨r, k, a, -, hrk⟩ := hi
  have hsplit : Split (isT S) (D.relator (cT i)) (tLetter S r k true) [aLetter S a true]
      (tLetter S r k false) [aLetter S a false] := by
    rw [hrk]
    exact split_thetaAWord_t S r k a
  have hlen : ((arc (D.cellDarts (cT i)) (D.pairing.edge (yT i.castSucc)) (yT i.succ)).map
      D.label).length = 1 ∧
      ((arc (D.cellDarts (cT i)) (yT i.succ) (D.pairing.edge (yT i.castSucc))).map
        D.label).length = 1 := by
    rcases (hT'.step i).arcs_cases hsplit with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [e1, e2] <;> exact ⟨rfl, rfl⟩
  cases s
  · exact eq_of_length_map_label hlen.1 hx hx'
  · exact eq_of_length_map_label hlen.2 hx hx'

/-- **No `(θ, a)`-bigons.** In a dipole-free diagram over `M(S)` without θ-annuli, let `T` be a
θ-band running from the contour to the contour and `A` an a-band whose cells `A j₀` and
`A (j₀ + k)`, `k ≥ 1`, are the cells `T q₀` and `T (q₀ + n + 1)`, no cell `A (j₀ + i)`, `0 < i < k`,
being a cell of `T`. This is impossible. -/
theorem no_crossBigonA (hD : D.DipoleFree) (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ [])
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {q₀ n : ℕ} (hqM : q₀ + n + 1 < M)
    {a : Y} {MA : ℕ} {cA : Fin MA → D.Cell} {yA : Fin (MA + 1) → D.Dart}
    (hA : IsABand D a MA cA yA) {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < MA)
    (hA0 : cA ⟨j₀, by omega⟩ = cT ⟨q₀, by omega⟩) (hAl : cA ⟨j₀ + k, hjk⟩ = cT ⟨q₀ + n + 1, hqM⟩)
    (hmid : ∀ i (_ : 0 < i) (_ : i < k) q, cA ⟨j₀ + i, by omega⟩ ≠ cT q) : False := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hMA : 0 < MA := by omega
  have hAT : ∀ (i : Fin (MA + 1)) (x : D.Dart), D.IsZDart (tLetters S) x → x ≠ yA i :=
    fun i x hx he => not_isZDart_a_t (hA.1.isZ i) (he ▸ hx)
  have hAT' : ∀ (i : Fin (MA + 1)) (x : D.Dart), D.IsZDart (tLetters S) x →
      x ≠ D.pairing.edge (yA i) :=
    fun i x hx he => not_isZDart_a_t (isZDart_edge.mpr (hA.1.isZ i)) (he ▸ hx)
  -- the segment of `T`
  obtain ⟨cS, yS, hS, hcS, hyS⟩ : ∃ (cS : Fin (n + 2) → D.Cell) (yS : Fin (n + 3) → D.Dart),
      IsTBand D (n + 2) cS yS ∧ (∀ p (hp : p < n + 2), cS ⟨p, hp⟩ = cT ⟨q₀ + p, by omega⟩) ∧
        ∀ p (hp : p < n + 3), yS ⟨p, hp⟩ = yT ⟨q₀ + p, by omega⟩ :=
    ⟨_, _, hT.segment q₀ (n + 1) (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
  -- the path of cells `A j₀, …, A (j₀ + k)`
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom cA hMA j₀ i = cA ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom_eq cA hMA (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom yA j₀ i = yA ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom_eq yA (by omega)
  have hmem : ∀ i < k, bandDartFrom yA j₀ i ∈ D.cellDarts (bandCellFrom cA hMA j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hA.1.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom yA j₀ i) ∈ D.cellDarts (bandCellFrom cA hMA j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hA.1.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom cA hMA j₀ i = bandCellFrom cA hMA j₀ j →
      i = j := by
    intro i j hi hj h
    rw [hfv i hi, hfv j hj] at h
    have := congrArg Fin.val (hA.1.injective h)
    simp only at this
    omega
  have hne : ∀ i j, i < k → j < k →
      D.pairing.edge (bandDartFrom yA j₀ i) ≠ bandDartFrom yA j₀ j := by
    intro i j hi hj
    rw [hgfv i hi.le, hgfv j hj.le]
    exact hA.1.edge_ne _ _
  have hgZ : ∀ i < k, ¬ D.IsZDart (tLetters S) (bandDartFrom yA j₀ i) := by
    intro i hi
    rw [hgfv i hi.le]
    exact not_isZDart_a_t (hA.1.isZ _)
  have hS0 : cS 0 = bandCellFrom cA hMA j₀ 0 := by
    rw [hfv 0 (by omega), show (0 : Fin (n + 2)) = ⟨0, by omega⟩ from Fin.ext (by simp), hcS]
    exact hA0.symm
  have hSl : cS (Fin.last _) = bandCellFrom cA hMA j₀ k := by
    rw [hfv k le_rfl]
    have e : cT ⟨q₀ + (n + 1), by omega⟩ = cT ⟨q₀ + n + 1, hqM⟩ := rfl
    exact (hcS (n + 1) (by omega)).trans (e.trans hAl.symm)
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cS ⟨p, hp⟩ ≠ bandCellFrom cA hMA j₀ j := by
    intro p hp h1 h2 j hj
    rw [hfv j hj, hcS]
    intro h
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have := congrArg Fin.val (hT.injective (h.trans hA0))
      simp only at this
      omega
    · rcases Nat.lt_or_ge j k with hjk' | hjk'
      · exact hmid j hj0 hjk' _ h.symm
      · obtain rfl : j = k := by omega
        have := congrArg Fin.val (hT.injective (h.trans hAl))
        simp only at this
        omega
  have hC := pathBigon_isCellCycle (Z := tLetters S) hk hmem hmem' hinj hne hgZ hS hS0 hSl hmid'
  set cellC := pathBigonCell D (bandCellFrom cA hMA j₀) k cS with hcellC
  set gC := pathBigonDart D (bandDartFrom yA j₀) k yS with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide hconn ho
  -- the cells of the cycle that are cells of `T`
  have hCT : ∀ t (q : Fin M), cellC t = cT q → q₀ ≤ q.val ∧ q.val ≤ q₀ + n + 1 := by
    intro t q h
    have ht' := t.isLt
    by_cases ht : t.val < k
    · rw [hcellC, pathBigonCell_of_lt t ht, hfv _ ht.le] at h
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · have h' : cA ⟨j₀, by omega⟩ = cT q := (congrArg cA (Fin.ext (by simp [ht0]))).trans h
        have := congrArg Fin.val (hT.injective (hA0.symm.trans h'))
        simp only at this
        omega
      · exact absurd h (hmid t.val ht0 ht q)
    · rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega), hcS] at h
      have := congrArg Fin.val (hT.injective h)
      simp only at this
      omega
  have hK0 : 0 < k + n + 1 := by omega
  have hkK : k < k + n + 1 := by omega
  -- **the corner `A j₀ = T q₀`**
  have hcell0 : cellC ⟨0, hK0⟩ = cA ⟨j₀, by omega⟩ := by
    rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega)]
    exact hfv 0 (by omega)
  have hg0 : gC ⟨0, hK0⟩ = yA ⟨j₀ + 1, by omega⟩ := by
    rw [hgC, pathBigonDart_of_lt _ (show 0 < k by omega)]
    exact hgfv 0 (by omega)
  have hin0 : inDart D gC ⟨0, hK0⟩ = yT ⟨q₀ + 1, by omega⟩ :=
    (pathBigon_inDart_zero _ rfl).trans (hyS 1 (by omega))
  have hstA0 := hA.1.step ⟨j₀, by omega⟩
  have hstT0 := hT.step ⟨q₀, by omega⟩
  have haA0 : D.pairing.edge (yA ⟨j₀, by omega⟩) ∈ D.cellDarts (cA ⟨j₀, by omega⟩) := hstA0.mem
  have hbA0 : yA ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cA ⟨j₀, by omega⟩) := hstA0.mem'
  have haT0 : D.pairing.edge (yT ⟨q₀, by omega⟩) ∈ D.cellDarts (cT ⟨q₀, by omega⟩) := hstT0.mem
  have hbT0 : yT ⟨q₀ + 1, by omega⟩ ∈ D.cellDarts (cT ⟨q₀, by omega⟩) := hstT0.mem'
  have huA0 : yT ⟨q₀ + 1, by omega⟩ ∈ D.cellDarts (cA ⟨j₀, by omega⟩) := by
    rw [hA0]
    exact hbT0
  have huT0 : yA ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cT ⟨q₀, by omega⟩) := by
    rw [← hA0]
    exact hbA0
  have hTA0 : IsTACell D (cT ⟨q₀, by omega⟩) := hA0 ▸ hA.2 ⟨j₀, by omega⟩
  have hcycT0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨q₀, by omega⟩)) (yT ⟨q₀ + 1, by omega⟩)
        (yA ⟨j₀ + 1, by omega⟩)
      else arc (D.cellDarts (cT ⟨q₀, by omega⟩)) (yA ⟨j₀ + 1, by omega⟩)
        (yT ⟨q₀ + 1, by omega⟩)) := by
    have hc : cellC ⟨0, hK0⟩ = cT ⟨q₀, by omega⟩ := hcell0.trans hA0
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hg0, hin0, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycA0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif s then arc (D.cellDarts (cA ⟨j₀, by omega⟩)) (yA ⟨j₀ + 1, by omega⟩)
        (yT ⟨q₀ + 1, by omega⟩)
      else arc (D.cellDarts (cA ⟨j₀, by omega⟩)) (yT ⟨q₀ + 1, by omega⟩)
        (yA ⟨j₀ + 1, by omega⟩)) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcell0, hg0, hin0, Bool.cond_false,
      Bool.cond_true]
  have hempty0 : ∀ x, x ∉ cycleArc D cellC gC s ⟨0, hK0⟩ := by
    rcases corner_start (D.cellDarts_isBoundary _).nodup haT0 hbT0 huT0 hstT0.ne
        (hAT ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ ⟨q₀, by omega⟩))).symm
        (hAT ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨q₀ + 1, by omega⟩)).symm (!s) with ⟨h1, h2⟩ | h
    · -- the inner side of the corner lies in a side of `T`, which is the single dart of `A`
      intro x hx
      obtain ⟨-, -, m3⟩ := hC.mem_cycleArc hx
      rw [hcycT0] at hx
      exact m3 ((IsTBand.eq_of_mem_sideArc hT hTA0 (s := !s) (h2 hx) h1).trans hg0.symm)
    · -- the incoming dart of `T` lies inside: walk `T` backwards
      exfalso
      rw [← hcycT0] at h
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      have hRend : D.pairing.edge (D.pairing.edge (yT (Fin.last M).rev)) ∈ D.outside := by
        rw [D.pairing.edge_edge, Fin.rev_last]
        exact hT0
      have hRa : D.pairing.edge (yT (Fin.rev (⟨M - q₀, by omega⟩ : Fin (M + 1)))) =
          D.pairing.edge (yT ⟨q₀, by omega⟩) :=
        congrArg (fun z => D.pairing.edge (yT z))
          (Fin.ext (by show M + 1 - (M - q₀ + 1) = q₀; omega))
      obtain ⟨q, hq, hpq, ⟨t, ht⟩, -, -, -, -⟩ := hC.exists_hit hs hT.reverse hRend
        (p := M - q₀) (by omega) (by rw [hRa]; exact hside) (by rw [hRa]; exact hg')
        (by rw [hRa]; exact he')
      have h5 := hCT t _ ht
      have h6 : (Fin.rev (⟨q, hq⟩ : Fin M)).val = M - (q + 1) := rfl
      omega
  have hA0side : yT ⟨q₀ + 1, by omega⟩ ∈ sideArc D cA yA s ⟨j₀, by omega⟩ := by
    rcases corner_start (D.cellDarts_isBoundary _).nodup haA0 hbA0 huA0 hstA0.ne
        (hAT' ⟨j₀, by omega⟩ _ (hT.isZ ⟨q₀ + 1, by omega⟩))
        (hAT ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨q₀ + 1, by omega⟩)) s with ⟨h1, -⟩ | h
    · exact h1
    · rw [← hcycA0] at h
      exact absurd h (hempty0 _)
  -- **the corner `A (j₀ + k) = T (q₀ + n + 1)`**
  have hcellk : cellC ⟨k, hkK⟩ = cA ⟨j₀ + k, hjk⟩ := by
    rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandCellN_eq _ (by omega), hcS]
    exact hAl.symm
  have hgk : gC ⟨k, hkK⟩ = D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) := by
    rw [hgC, pathBigonDart_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandDartN_eq _ (by omega)]
    exact congrArg D.pairing.edge (hyS (n + 1) (by omega))
  have hink : inDart D gC ⟨k, hkK⟩ = D.pairing.edge (yA ⟨j₀ + k, by omega⟩) := by
    rw [hgC, pathBigon_inDart _ (show 0 < k by omega) (show k ≤ k from le_rfl),
      hgfv (k - 1) (by omega)]
    exact congrArg (fun z => D.pairing.edge (yA z))
      (Fin.ext (by show j₀ + (k - 1) + 1 = j₀ + k; omega))
  have hstAk := hA.1.step ⟨j₀ + k, hjk⟩
  have hstTk := hT.step ⟨q₀ + n + 1, hqM⟩
  have haAk : D.pairing.edge (yA ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cA ⟨j₀ + k, hjk⟩) :=
    hstAk.mem
  have hbAk : yA ⟨j₀ + k + 1, by omega⟩ ∈ D.cellDarts (cA ⟨j₀ + k, hjk⟩) := hstAk.mem'
  have haTk : D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩) := hstTk.mem
  have hbTk : yT ⟨q₀ + n + 2, by omega⟩ ∈ D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩) := hstTk.mem'
  have huAk : D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cA ⟨j₀ + k, hjk⟩) := by
    rw [hAl]
    exact haTk
  have huTk : D.pairing.edge (yA ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩) := by
    rw [← hAl]
    exact haAk
  have hTAk : IsTACell D (cT ⟨q₀ + n + 1, hqM⟩) := hAl ▸ hA.2 ⟨j₀ + k, hjk⟩
  have hcycTk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩)) (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))
      else arc (D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))) := by
    have hc : cellC ⟨k, hkK⟩ = cT ⟨q₀ + n + 1, hqM⟩ := hcellk.trans hAl
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hgk, hink, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycAk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif s then arc (D.cellDarts (cA ⟨j₀ + k, hjk⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))
      else arc (D.cellDarts (cA ⟨j₀ + k, hjk⟩)) (D.pairing.edge (yA ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcellk, hgk, hink, Bool.cond_false,
      Bool.cond_true]
  have hemptyk : ∀ x, x ∉ cycleArc D cellC gC s ⟨k, hkK⟩ := by
    rcases corner_end (D.cellDarts_isBoundary _).nodup haTk hbTk huTk hstTk.ne
        (hAT' ⟨j₀ + k, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))).symm
        (hAT' ⟨j₀ + k, by omega⟩ _ (hT.isZ ⟨q₀ + n + 2, by omega⟩)).symm (!s) with
      ⟨h1, h2⟩ | h
    · intro x hx
      obtain ⟨-, m2, -⟩ := hC.mem_cycleArc hx
      rw [hcycTk] at hx
      exact m2 ((IsTBand.eq_of_mem_sideArc hT hTAk (s := !s) (h2 hx) h1).trans hink.symm)
    · -- the outgoing dart of `T` lies inside: walk `T` forwards
      exfalso
      rw [← hcycTk] at h
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      obtain ⟨q, hq, hpq, ⟨t, ht⟩, -, -, -, -⟩ := hC.exists_hit hs hT hTl
        (p := q₀ + n + 2) (by omega) hside hg' he'
      have h5 := hCT t _ ht
      simp only at h5
      omega
  have hAkside : D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      sideArc D cA yA s ⟨j₀ + k, hjk⟩ := by
    rcases corner_end (D.cellDarts_isBoundary _).nodup haAk hbAk huAk hstAk.ne
        (hAT' ⟨j₀ + k, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _)))
        (hAT ⟨j₀ + k + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))) s with ⟨h1, -⟩ | h
    · exact h1
    · rw [← hcycAk] at h
      exact absurd h (hemptyk _)
  -- the rule and the signs of `T` at the two corners
  have hTrule : ruleOf S (D.label (yT ⟨q₀ + 1, by omega⟩)).1 =
      ruleOf S (D.label (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))).1 := by
    rw [D.paired]
    exact (IsTBand.rule_eq hP hT _).trans (IsTBand.rule_eq hP hT _).symm
  have hTsign : (D.label (yT ⟨q₀ + 1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨q₀ + 1, by omega⟩, hT.sign_eq ⟨q₀ + n + 1, _⟩]
    cases (D.label (yT 0)).2 <;> simp
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `A`
    obtain rfl : k = 1 := by omega
    exact not_adjacent_a hD hA (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩)
      (fun h => absurd (congrArg Fin.val h) (by show j₀ ≠ j₀ + 1; omega))
      (hA.1.step ⟨j₀ + 1, hjk⟩).mem hA0side (hT.isZ _) hAkside (isZDart_edge.mpr (hT.isZ _))
      hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin MA, ∃ z, z ∈ sideArc D cA yA s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (IsABand.oneOf_t hA s i)
  choose dA hdA using hex
  let d : Fin (k + n + 1) → D.Dart := fun t =>
    if h : 1 ≤ t.val ∧ t.val < k then dA ⟨j₀ + t.val, by omega⟩ else gC t
  have hd_good : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t = dA ⟨j₀ + t.val, by omega⟩ :=
    fun t h => dite_eq_left h
  have hcycA : ∀ t : Fin (k + n + 1), ∀ (h1 : 1 ≤ t.val) (h2 : t.val < k),
      cycleArc D cellC gC s t = sideArc D cA yA s ⟨j₀ + t.val, by omega⟩ := by
    intro t h1 h2
    rw [hcellC, hgC, pathBigon_cycleArc t h1 h2 s, hfv _ h2.le, hgfv _ h2.le,
      hgfv (t.val - 1) (by omega)]
    have e : (⟨j₀ + (t.val - 1) + 1, by omega⟩ : Fin (MA + 1)) =
        Fin.castSucc ⟨j₀ + t.val, by omega⟩ :=
      Fin.ext (by show j₀ + (t.val - 1) + 1 = j₀ + t.val; omega)
    rw [e]
    rfl
  have hd_mem : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t ∈ cycleArc D cellC gC s t := by
    intro t h
    rw [hcycA t h.1 h.2, hd_good t h]
    exact (hdA _).1
  have hd_t : ∀ t (h : 1 ≤ t.val ∧ t.val < k), isT S (D.label (d t)).1 = true := by
    intro t h
    rw [hd_good t h]
    exact (hdA _).2
  have hdall : ∀ t, d t ∈ D.cellDarts (cellC t) := by
    intro t
    by_cases h : 1 ≤ t.val ∧ t.val < k
    · exact (hC.mem_cycleArc (hd_mem t h)).1
    · rw [show d t = gC t from dite_eq_right h]
      exact hC.mem t
  have hbad : ∀ t, ∀ x ∈ cycleArc D cellC gC s t, isT S (D.label x).1 = true →
      (1 ≤ t.val ∧ t.val < k) ∧ x = d t := by
    intro t x hx hxt
    obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc hx
    by_cases ht : 1 ≤ t.val ∧ t.val < k
    · refine ⟨ht, ?_⟩
      rw [hcycA t ht.1 ht.2] at hx
      rw [hd_good t ht]
      exact OneOf.eq_of_mem (IsABand.oneOf_t hA s _) hx (hdA _).1 hxt (hdA _).2
    · exfalso
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · obtain rfl : t = ⟨0, hK0⟩ := Fin.ext ht0
        exact hempty0 x hx
      · by_cases htk : t.val = k
        · obtain rfl : t = ⟨k, hkK⟩ := Fin.ext htk
          exact hemptyk x hx
        · -- a cell of the segment of `T`
          have htk' : k < t.val := by omega
          have hcellt : cellC t = cS ⟨k + n + 1 - t.val, by omega⟩ := by
            rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
          have hgt : gC t = D.pairing.edge (yS ⟨k + n + 1 - t.val, by omega⟩) := by
            rw [hgC, pathBigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
          have hint : inDart D gC t = yS ⟨k + n + 1 - t.val + 1, by omega⟩ := by
            rw [hgC, pathBigon_inDart_band t htk', bandDartN_eq _ (by omega)]
            exact congrArg yS (Fin.ext (by show k + n + 2 - t.val = k + n + 1 - t.val + 1; omega))
          rw [hcellt] at m1
          rcases (hS.step ⟨k + n + 1 - t.val, by omega⟩).only x m1 hxt with h | h
          · exact m3 (h.trans hgt.symm)
          · exact m2 (h.trans hint.symm)
  -- a chord from the cell `1`
  have h1good : 1 ≤ (⟨1, by omega⟩ : Fin (k + n + 1)).val ∧
      (⟨1, by omega⟩ : Fin (k + n + 1)).val < k := ⟨le_rfl, by show 1 < k; omega⟩
  obtain ⟨b, hbg, hb⟩ := exists_chordC hnoT hC hs hbad (hd_mem _ h1good) (hd_t _ h1good)
  -- a chord of least length
  let G : ℕ → Prop := fun L => ∃ a : Fin (k + n + 1), 1 ≤ a.val ∧ a.val + L < k ∧
    IsChordC hC s d a ((finRotate (k + n + 1) ^ L) a)
  have hG : ∃ L, G L := by
    refine ⟨b.val - 1, ⟨1, by omega⟩, le_rfl,
      by show 1 + (b.val - 1) < k; have := hbg.1; have := hbg.2; omega, ?_⟩
    have e : (finRotate (k + n + 1) ^ (b.val - 1)) ⟨1, by omega⟩ = b := by
      apply Fin.ext
      have := hbg.1
      have := hbg.2
      rw [finRotate_pow_val_of_lt _ (by show 1 + (b.val - 1) < k + n + 1; omega)]
      show 1 + (b.val - 1) = b.val
      omega
    rw [e]
    exact hb
  classical
  obtain ⟨L, ⟨a, ha1, haL, hch⟩, hLmin⟩ : ∃ L, G L ∧ ∀ L', G L' → L ≤ L' :=
    ⟨Nat.find hG, Nat.find_spec hG, fun L' h => Nat.find_min' hG h⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · interval_cases L
    · exact hch.ne (by rw [pow_zero, Perm.one_apply])
    · -- two neighbouring cells of `A` joined by a chord
      have hv : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
        finRotate_pow_val_of_lt a (by omega)
      have hga : 1 ≤ a.val ∧ a.val < k := ⟨ha1, by omega⟩
      have hgb : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
          ((finRotate (k + n + 1) ^ 1) a).val < k := by
        rw [hv]
        omega
      have hrule := hch.rule
      have hsign := hch.sign
      rw [hd_good a hga, hd_good _ hgb] at hrule hsign
      have hx : D.pairing.edge (yA (Fin.succ ⟨j₀ + a.val, by omega⟩)) ∈
          D.cellDarts (cA ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩) := by
        have h := (hA.1.step ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩).mem
        have e : (Fin.castSucc ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩ :
            Fin (MA + 1)) = Fin.succ ⟨j₀ + a.val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        rwa [e] at h
      exact not_adjacent_a hD hA (fun h => absurd (congrArg Fin.val h)
        (by show j₀ + a.val ≠ j₀ + ((finRotate (k + n + 1) ^ 1) a).val; omega)) hx
        (hdA _).1 (hdA _).2 (hdA _).1 (hdA _).2 hrule hsign
  · have hv1 : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
      finRotate_pow_val_of_lt a (by omega)
    have hg1 : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
        ((finRotate (k + n + 1) ^ 1) a).val < k := by
      rw [hv1]
      omega
    obtain ⟨e, -, hce⟩ := exists_chordC hnoT hC hs hbad (hd_mem _ hg1) (hd_t _ hg1)
    have hvL : ((finRotate (k + n + 1) ^ L) a).val = a.val + L :=
      finRotate_pow_val_of_lt a (by omega)
    have hgL : 1 ≤ ((finRotate (k + n + 1) ^ L) a).val ∧
        ((finRotate (k + n + 1) ^ L) a).val < k := by
      rw [hvL]
      omega
    have hq : ∀ i < L, ¬ D.IsZDart (tLetters S) (gC ((finRotate (k + n + 1) ^ i) a)) := by
      intro i hi
      have hvi : ((finRotate (k + n + 1) ^ i) a).val = a.val + i :=
        finRotate_pow_val_of_lt a (by omega)
      rw [hgC, pathBigonDart_of_lt ((finRotate (k + n + 1) ^ i) a) (by omega),
        hgfv (((finRotate (k + n + 1) ^ i) a).val) (by omega)]
      exact not_isZDart_a_t (hA.1.isZ _)
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordC.inside hC hdall (by omega : 1 ≤ L) (by omega) hq hch
      (hd_mem _ hgL) (i := 1) one_pos (by omega) (hd_mem _ hg1) hce
    have hGj : G (j - 1) := by
      refine ⟨(finRotate (k + n + 1) ^ 1) a, hg1.1, by rw [hv1]; omega, ?_⟩
      have he : (finRotate (k + n + 1) ^ (j - 1)) ((finRotate (k + n + 1) ^ 1) a) =
          (finRotate (k + n + 1) ^ j) a := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **A θ-band and an a-band cross at most once** (W25 Lemma 7.1, W20 Lemma 6.1): in a minimal
diagram over `M(S)`, a θ-band and an a-band have at most one common cell. -/
theorem tBand_aBand_cross_at_most_once_of_isMinimal (hD : D.IsMinimal) {a : Y}
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : IsTBand D m₁ cell₁ y₁) (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  by_cases ho : D.outside = []
  · exfalso
    have hw := Diagram.eq_nil_of_outside_eq_nil D ho
    subst hw
    have h0 := hD (Diagram.empty _)
    rw [Diagram.area_empty] at h0
    have h1 : Fintype.card D.Cell = 0 := Nat.le_zero.mp h0
    exact (Fintype.card_eq_zero_iff.mp h1).false (cell₁ i)
  have hconn := hD.components ho
  have hnoT := no_tAnnulus_of_isMinimal hD
  obtain ⟨M, cT, yT, i₀, hle, hT, hT0, hTl, hcells⟩ :=
    hB₁.exists_extension (forall_isBandCell_t hP) hnoT
  by_contra hne
  have hjne : j ≠ j' := by
    rintro rfl
    exact hne (hB₁.injective (h.trans h'.symm))
  classical
  -- two crossings of the a-band with `T`, consecutive along the a-band
  let Sx : ℕ → Prop := fun n => ∃ b, ∃ (hb : b + n + 1 < m₂),
    (∃ q, cell₂ ⟨b, by omega⟩ = cT q) ∧ ∃ q, cell₂ ⟨b + n + 1, hb⟩ = cT q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · exact ⟨j'.val - j.val - 1, j.val, by omega, ⟨_, h.symm.trans (hcells i)⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j.val + (j'.val - j.val - 1) + 1 = j'.val; omega))).trans
          (h'.symm.trans (hcells i'))⟩⟩
    · exact ⟨j.val - j'.val - 1, j'.val, by omega, ⟨_, h'.symm.trans (hcells i')⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j'.val + (j.val - j'.val - 1) + 1 = j.val; omega))).trans
          (h.symm.trans (hcells i))⟩⟩
  obtain ⟨b, hb, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := Nat.find_spec hS
  set n := Nat.find hS with hn
  have hmin : ∀ t (_ : 0 < t) (_ : t < n + 1) q, cell₂ ⟨b + t, by omega⟩ ≠ cT q := by
    intro t ht0 htn q hq
    have : Sx (t - 1) := ⟨b, by omega, ⟨qa, hqa⟩, ⟨q, by convert hq using 3; omega⟩⟩
    have := Nat.find_min' hS this
    omega
  have hqne : qa ≠ qb := by
    intro hq
    rw [hq, ← hqb] at hqa
    have := congrArg Fin.val (hB₂.1.injective hqa)
    simp only at this
    omega
  have hqa' := qa.isLt
  have hqb' := qb.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqne) with hlt | hlt
  · exact no_crossBigonA hD.dipoleFree hnoT hconn ho hT hT0 hTl (q₀ := qa.val)
      (n := qb.val - qa.val - 1) (by omega) hB₂ (j₀ := b) (k := n + 1) (by omega) hb hqa
      (hqb.trans (congrArg cT
        (Fin.ext (by show qb.val = qa.val + (qb.val - qa.val - 1) + 1; omega))))
      hmin
  · have hR0 : (fun i : Fin (M + 1) => D.pairing.edge (yT i.rev)) 0 ∈ D.outside := by
      show D.pairing.edge (yT (Fin.rev 0)) ∈ D.outside
      rw [Fin.rev_zero]
      exact hTl
    have hRl : D.pairing.edge ((fun i : Fin (M + 1) => D.pairing.edge (yT i.rev)) (Fin.last M)) ∈
        D.outside := by
      show D.pairing.edge (D.pairing.edge (yT (Fin.rev (Fin.last M)))) ∈ D.outside
      rw [D.pairing.edge_edge, Fin.rev_last]
      exact hT0
    exact no_crossBigonA hD.dipoleFree hnoT hconn ho hT.reverse hR0 hRl
      (q₀ := M - (qa.val + 1)) (n := qa.val - qb.val - 1) (by omega) hB₂ (j₀ := b) (k := n + 1)
      (by omega) hb
      (hqa.trans (congrArg cT (Fin.ext (by show qa.val = M - (M - (qa.val + 1) + 1); omega))))
      (hqb.trans (congrArg cT (Fin.ext
        (by show qb.val = M - (M - (qa.val + 1) + (qa.val - qb.val - 1) + 1 + 1); omega))))
      (fun t h0 h1 q => hmin t h0 h1 q.rev)

/-- **No `(θ, a)`-annuli** (W25 Lemma 7.1, W20 Lemma 6.1): a minimal diagram over `M(S)` contains
no θ-band segment and a-band segment of `(θ, a)`-cells, each of at least two cells, having exactly
their first and last cells in common. No condition on the corner cells is needed. -/
theorem no_crossAnnulusA_of_isMinimal (hD : D.IsMinimal) (a : Y) (m₁ : ℕ)
    (cell₁ : Fin (m₁ + 2) → D.Cell) (y₁ : Fin (m₁ + 3) → D.Dart) (m₂ : ℕ)
    (cell₂ : Fin (m₂ + 2) → D.Cell) (y₂ : Fin (m₂ + 3) → D.Dart)
    (hA : ∀ i, IsTACell D (cell₂ i)) :
    ¬ D.IsCrossAnnulus (tLetters S) (aLetters S a) m₁ cell₁ y₁ m₂ cell₂ y₂ := by
  rintro ⟨hB₁, hB₂, hends, -⟩
  have hne : (0 : Fin (m₁ + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rcases hends with ⟨h0, hl⟩ | ⟨h0, hl⟩
  · exact hne (tBand_aBand_cross_at_most_once_of_isMinimal hD hB₁ ⟨hB₂, hA⟩ h0 hl)
  · exact hne (tBand_aBand_cross_at_most_once_of_isMinimal hD hB₁ ⟨hB₂, hA⟩ h0 hl)

/-! ### Maximal bands -/

/-- **Maximal θ-bands** (W25 Lemma 7.1, W20 Lemma 6.1): in a minimal diagram over `M(S)`, every
θ-edge lies on a maximal θ-band, which starts and ends on the contour. -/
theorem exists_maximal_tBand_of_isMinimal (hD : D.IsMinimal) {x : D.Dart}
    (hx : D.IsZDart (tLetters S) x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal (tLetters S) m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside :=
  exists_maximal_tBand (mRels_subset ∅) (no_tAnnulus_of_isMinimal hD) hx

/-- **Maximal q-bands** (W25 Lemma 7.1, W20 Lemma 6.1): in a minimal diagram over `M(S)`, every
q-edge lies on a maximal q-band, which starts and ends on the contour. -/
theorem exists_maximal_qBand_of_isMinimal (hD : D.IsMinimal) {x : D.Dart}
    (hx : D.IsZDart (qLetters S) x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal (qLetters S) m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside :=
  exists_maximal_qBand (mRels_subset ∅) (no_qAnnulus_of_isMinimal hD) hx

end SDiagram

end

end BurnsideDehn
