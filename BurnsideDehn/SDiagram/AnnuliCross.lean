/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliQ
import BurnsideDehn.SDiagram.AnnuliCross1

/-!
# θ-bands and q-bands cross at most once in minimal diagrams over `M(S)`

The third part of W25 Lemma 7.1 (Wagner, arXiv:2509.17841) and W20 Lemma 6.1 (Wagner,
arXiv:2010.05381): a minimal diagram over `M(S)` has no `(θ, q)`-annuli, and so a θ-band and a
q-band have at most one common cell.

## The argument

Let a θ-band `T` and a q-band cross twice. Extend the q-band to a q-band `Q` running from the
contour to the contour (`IsBand.exists_extension`, there are no q-annuli) and take two crossings of
`T` and `Q` that are consecutive along `T`: cells `Q j₀ = T 0` and `Q (j₀ + k) = T (n + 1)`, no
other cell of the segment of `T` being a cell of `Q`. The segment `Q j₀, …, Q (j₀ + k)` and the
segment of `T` form a cycle of cells `C` (`pathBigon_isCellCycle`); let `s` be its inner side.

* **Corners.** At the corner `Q j₀`, either the dart of `T` lies on the `s`-side of `Q` and the
  inner side of the corner is part of the `s`-side of `Q`, or the incoming dart of `Q` lies on the
  inner side of `C`. In the second case, `Q` walked backwards from `Q j₀` stays on the inner side
  until it meets a cell of `C` (`IsCellCycle.exists_hit`, `Q` ends on the contour), which must be a
  cell of the segment of `T` between the two crossings: impossible. The same holds at `Q (j₀ + k)`.
  So the inner sides of the corners carry no θ-edges, and those of the cells of `T` carry none
  either.
* **Chords.** The inner side of each cell `Q (j₀ + i)`, `0 < i < k`, carries exactly one θ-edge;
  the θ-band through it runs inside `C` and comes back to the inner θ-edge of another such cell
  (`exists_chordC`, no θ-annuli). Chords do not cross (`IsChordC.inside`), so a chord of least
  length joins two neighbouring cells of `Q`, which is impossible in a dipole-free diagram
  (`not_adjacent_q`). If `k = 1`, the band `T` itself joins two neighbouring cells of `Q`.

The corner condition of the papers is not needed: no θ-band segment and q-band segment of a minimal
diagram over `M(S)` have exactly their end cells in common (`no_crossAnnulus_of_isMinimal`).

## Main results

* `BurnsideDehn.SDiagram.tBand_qBand_cross_at_most_once_of_isMinimal`: in a minimal diagram over
  `M(S)` a θ-band and a q-band have at most one common cell.
* `BurnsideDehn.SDiagram.no_crossAnnulus_of_isMinimal`: a minimal diagram over `M(S)` has no
  `(θ, q)`-annulus in the sense of `Diagram.IsCrossAnnulus`.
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
  {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}

lemma inDart_pow (a : Fin K) {i : ℕ} (hi : 1 ≤ i) :
    inDart D g ((finRotate K ^ i) a) = D.pairing.edge (g ((finRotate K ^ (i - 1)) a)) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [inDart, finRotate_pow_succ_apply, Equiv.symm_apply_apply, Nat.add_sub_cancel]

lemma cycleArc_pow (a : Fin K) {i : ℕ} (hi : 1 ≤ i) (s : Bool) :
    cycleArc D cell g s ((finRotate K ^ i) a) =
      bif s then arc (D.cellDarts (cell ((finRotate K ^ i) a))) (g ((finRotate K ^ i) a))
        (D.pairing.edge (g ((finRotate K ^ (i - 1)) a)))
      else arc (D.cellDarts (cell ((finRotate K ^ i) a)))
        (D.pairing.edge (g ((finRotate K ^ (i - 1)) a))) (g ((finRotate K ^ i) a)) := by
  cases s <;>
    simp only [cycleArc_false, cycleArc_true, inDart_pow a hi, Bool.cond_false, Bool.cond_true]

lemma IsCellCycle.edge_mem_pow (hC : D.IsCellCycle K cell g) (a : Fin K) (j : ℕ) :
    D.pairing.edge (g ((finRotate K ^ j) a)) ∈ D.cellDarts (cell ((finRotate K ^ (j + 1)) a)) := by
  rw [finRotate_pow_succ_apply]
  exact hC.mem_edge _

lemma finRotate_pow_val_of_lt (a : Fin K) {L : ℕ} (h : a.val + L < K) :
    ((finRotate K ^ L) a).val = a.val + L := by
  rw [val_finRotate_pow, Nat.mod_eq_of_lt h]

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-- Each side of a cell of a q-band over `M(S)` carries exactly one θ-letter. -/
lemma IsQBand.oneOf_t {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : IsQBand D m cell y) (s : Bool) (i : Fin m) :
    OneOf (isT S) ((sideArc D cell y s i).map D.label) := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hB' : D.IsBand {x | isQ S x = true} m cell y := hB
  obtain ⟨r, k, hrk⟩ := isTQCell_of_isZDart_q hP (hB.step i).mem' (hB.isZ _)
  have hsplit : Split (isQ S) (D.relator (cell i)) (qLetter S ((S.rule r).src k) true)
      (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹)
      (qLetter S ((S.rule r).tgt k) false)
      (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
    rw [hrk]
    exact split_thetaQWord_q S r k
  exact hB'.oneOf_sideArc i hsplit (oneOf_t_split_thetaQWord₁ r k)
    (oneOf_t_split_thetaQWord₂ r k) s

/-- **Neighbouring cells of a q-band** cannot carry, on the same side, θ-edges of the same rule
and of opposite signs, in a dipole-free diagram over `M(S)`. -/
theorem not_adjacent_q (hD : D.DipoleFree) {m : ℕ} {cell : Fin m → D.Cell}
    {y : Fin (m + 1) → D.Dart} (hB : IsQBand D m cell y) {s : Bool} {i j : Fin m}
    (hij : j.val = i.val + 1) {d₀ d₁ : D.Dart}
    (h₀ : d₀ ∈ sideArc D cell y s i) (ht₀ : isT S (D.label d₀).1 = true)
    (h₁ : d₁ ∈ sideArc D cell y s j) (ht₁ : isT S (D.label d₁).1 = true)
    (hrule : ruleOf S (D.label d₀).1 = ruleOf S (D.label d₁).1)
    (hsign : (D.label d₀).2 ≠ (D.label d₁).2) : False := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hB' : D.IsBand {x | isQ S x = true} m cell y := hB
  have hab : cell i ≠ cell j := fun h => by
    have := congrArg Fin.val (hB.injective h)
    omega
  set x := y i.succ with hx
  have hxa : x ∈ D.cellDarts (cell i) := (hB.step i).mem'
  have hxb : D.pairing.edge x ∈ D.cellDarts (cell j) := by
    have h := (hB.step j).mem
    have e : j.castSucc = i.succ := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    rwa [e] at h
  have hxq : D.IsZDart (qLetters S) x := hB.isZ _
  obtain ⟨r, k, hrk⟩ := isTQCell_of_isZDart_q hP hxa hxq
  obtain ⟨r', k', hrk'⟩ := isTQCell_of_isZDart_q hP hxb (isZDart_edge.mpr hxq)
  have hkk : k = k' := by
    have h1 := partOf_of_relator_eq_thetaQWord hrk hxa hxq
    have h2 := partOf_of_relator_eq_thetaQWord hrk' hxb (isZDart_edge.mpr hxq)
    rw [D.paired] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have hrr : r = r' := by
    have h1 := ruleOf_of_relator_eq_thetaQWord hrk (hB.mem_sideArc h₀).1 ht₀
    have h2 := ruleOf_of_relator_eq_thetaQWord hrk' (hB.mem_sideArc h₁).1 ht₁
    rw [h1, h2] at hrule
    exact Option.some.inj hrule
  subst hkk hrr
  have hrel : D.relator (cell i) = D.relator (cell j) := hrk.trans hrk'.symm
  have hsplit : Split (isQ S) (D.relator (cell i)) (qLetter S ((S.rule r).src k) true)
      (tLetter S r (k + 1) true :: aWord S ((S.rule r).α (k + 1))⁻¹)
      (qLetter S ((S.rule r).tgt k) false)
      (aWord S ((S.rule r).ω k)⁻¹ ++ [tLetter S r k false]) := by
    rw [hrk]
    exact split_thetaQWord_q S r k
  by_cases hinv : D.inverted (cell i) = D.inverted (cell j)
  · obtain ⟨z₁, P₁, z₂, P₂, hs, hz⟩ := hsplit.signedWord (by simp [qLetter]) (!D.inverted (cell i))
    have heq := hB'.sideArc_label_eq hs hz hrel hinv s
    have h1 : D.label d₀ ∈ (sideArc D cell y s i).map D.label := List.mem_map_of_mem h₀
    have h2 : D.label d₁ ∈ (sideArc D cell y s i).map D.label := by
      rw [heq]
      exact List.mem_map_of_mem h₁
    exact hsign (congrArg Prod.snd ((IsQBand.oneOf_t hB s i).eq h1 h2 ht₀ ht₁))
  · have htwo : TwoOf (isQ S) (signedWord (D.relator (cell i)) (!D.inverted (cell i))) := by
      rw [hrk]
      exact (thetaQWord_twoOf_q S r k).signedWord _
    exact hD (cell i) (cell j) x (isDipole_of_relator_eq hab hxa hxb hrel hinv
      (fun z hz hl => eq_of_label_eq_of_twoOf htwo hxa hz hxq hl))

/-! ### Chords of a cycle of cells -/

variable {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}

/-- A chord of a cycle of cells: a θ-band from the θ-edge `d a` of `cell a` to the θ-edge `d b` of
`cell b`, through cells on side `s` of the cycle. -/
def IsChordC (hC : D.IsCellCycle K cell g) (s : Bool) (d : Fin K → D.Dart) (a b : Fin K) :
    Prop :=
  ∃ (n : ℕ) (cT : Fin (n + 2) → D.Cell) (yT : Fin (n + 3) → D.Dart),
    IsTBand D (n + 2) cT yT ∧ cT 0 = cell a ∧ cT (Fin.last _) = cell b ∧
      yT ⟨1, by omega⟩ = d a ∧ D.pairing.edge (yT ⟨n + 1, by omega⟩) = d b ∧
        ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → CellInsideC hC s (cT ⟨p, hp⟩)

section ChordC

variable {hC : D.IsCellCycle K cell g} {s : Bool} {d : Fin K → D.Dart} {a b : Fin K}

lemma IsChordC.ne (h : IsChordC hC s d a b) : a ≠ b := by
  rintro rfl
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  exact hT.edge_ne _ _ (h2.trans h1.symm)

lemma IsChordC.rule (h : IsChordC hC s d a b) :
    ruleOf S (D.label (d a)).1 = ruleOf S (D.label (d b)).1 := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  rw [← h1, ← h2, D.paired]
  exact (IsTBand.rule_eq hP hT _).trans (IsTBand.rule_eq hP hT _).symm

lemma IsChordC.sign (h : IsChordC hC s d a b) : (D.label (d a)).2 ≠ (D.label (d b)).2 := by
  obtain ⟨n, cT, yT, hT, -, -, h1, h2, -⟩ := h
  rw [← h1, ← h2, sign_edge, hT.sign_eq ⟨1, by omega⟩, hT.sign_eq ⟨n + 1, by omega⟩]
  cases (D.label (yT 0)).2 <;> simp

end ChordC

/-- **Chords exist.** Without θ-annuli, if the inner sides of the cells of a cycle carry no θ-edges
other than the darts `d i` of the cells `i` satisfying `good`, the θ-band through `d a` comes back
to the cycle at some `d b`. -/
theorem exists_chordC (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y)
    (hC : D.IsCellCycle K cell g) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hC.dualPath s (Sum.inl o)) {d : Fin K → D.Dart}
    {good : Fin K → Prop}
    (hbad : ∀ i, ∀ x ∈ cycleArc D cell g s i, isT S (D.label x).1 = true → good i ∧ x = d i)
    {a : Fin K} (hda : d a ∈ cycleArc D cell g s a) (hta : isT S (D.label (d a)).1 = true) :
    ∃ b, good b ∧ IsChordC hC s d a b := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hdt : D.IsZDart (tLetters S) (d a) := hta
  obtain ⟨M, cM, yM, i₀, hM, hyi, hy0, hyl⟩ := exists_maximal (forall_isBandCell_t hP) hnoT hdt
  obtain ⟨hdm, hdu, hdv⟩ := hC.mem_cycleArc hda
  obtain ⟨hdg, hde⟩ := hC.not_path hdm hdu hdv
  have hi₀ : i₀.val ≠ 0 := by
    intro h0
    have h0' : i₀ = 0 := Fin.ext h0
    rw [h0'] at hyi
    exact D.not_mem_outside _ _ hdm (hyi ▸ hy0)
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, i₀.val = q₀ + 1 := ⟨i₀.val - 1, by omega⟩
  have hq₀M : q₀ < M := by have := i₀.isLt; omega
  have hyp : yM ⟨q₀ + 1, by omega⟩ = d a := by
    rw [← hyi]
    exact congrArg yM (Fin.ext hq₀.symm)
  obtain ⟨q, hq, hpq, ⟨b, hb⟩, hins, hside, hg', he'⟩ := hC.exists_hit hs hM.1 hyl
    (p := q₀ + 1) (by omega) (by rw [hyp]; exact hC.side_cycleArc s a hda)
    (by rw [hyp]; exact hdg) (by rw [hyp]; exact hde)
  have hxm : D.pairing.edge (yM ⟨q, by omega⟩) ∈ D.cellDarts (cell b) := by
    rw [hb]
    exact (hM.1.step ⟨q, hq⟩).mem
  have hxt : isT S (D.label (D.pairing.edge (yM ⟨q, by omega⟩))).1 = true :=
    isZDart_edge.mpr (hM.1.isZ _)
  have hxu : D.pairing.edge (yM ⟨q, by omega⟩) ≠ inDart D g b := fun h => he' _ h.symm
  have hxv : D.pairing.edge (yM ⟨q, by omega⟩) ≠ g b := fun h => hg' _ h.symm
  obtain ⟨hgood, hxd⟩ := hbad b _ (hC.mem_cycleArc_of_side hxm hxu hxv hside) hxt
  refine ⟨b, hgood, q - q₀ - 1, fun p => cM ⟨q₀ + p.val, by have := p.isLt; omega⟩,
    fun p => yM ⟨q₀ + p.val, by have := p.isLt; omega⟩,
    hM.1.segment q₀ (q - q₀ - 1 + 1) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (hM.1.step ⟨q₀, hq₀M⟩).mem'
    have h2 : yM (Fin.succ ⟨q₀, hq₀M⟩) = d a := hyp
    rw [h2] at h1
    exact D.cell_eq_of_mem _ _ _ h1 hdm
  · show cM ⟨q₀ + (q - q₀ - 1 + 1), _⟩ = cell b
    rw [hb]
    exact congrArg cM (Fin.ext (by show q₀ + (q - q₀ - 1 + 1) = q; omega))
  · exact hyp
  · show D.pairing.edge (yM ⟨q₀ + (q - q₀ - 1 + 1), _⟩) = d b
    rw [← hxd]
    exact congrArg (fun z => D.pairing.edge (yM z))
      (Fin.ext (by show q₀ + (q - q₀ - 1 + 1) = q; omega))
  · intro p hp hp0 hp1
    exact hins (q₀ + p) (by omega) (by omega) (by omega)

/-- **Chords do not cross.** If a chord joins `a` and `a + L` along a path of the cycle without
θ-edges, the chord starting at `a + i`, `0 < i < L`, ends at some `a + j` with `0 < j < L`. -/
theorem IsChordC.inside (hC : D.IsCellCycle K cell g) {s : Bool} {d : Fin K → D.Dart}
    (hdall : ∀ j, d j ∈ D.cellDarts (cell j)) {a : Fin K} {L : ℕ} (hL : 1 ≤ L) (hLK : L < K)
    (hq : ∀ i < L, ¬ D.IsZDart (tLetters S) (g ((finRotate K ^ i) a)))
    (hab : IsChordC hC s d a ((finRotate K ^ L) a))
    (hdL : d ((finRotate K ^ L) a) ∈ cycleArc D cell g s ((finRotate K ^ L) a))
    {i : ℕ} (hi : 0 < i) (hiL : i < L)
    (hdi : d ((finRotate K ^ i) a) ∈ cycleArc D cell g s ((finRotate K ^ i) a))
    {e : Fin K} (hce : IsChordC hC s d ((finRotate K ^ i) a) e) :
    ∃ j, 0 < j ∧ j < L ∧ e = (finRotate K ^ j) a := by
  obtain ⟨n, cT, yT, hT, hT0, hTl, hT1, hTn, hTmid⟩ := hab
  obtain ⟨n', cT', yT', hT', -, -, hT'1, hT'n, hT'mid⟩ := hce
  have hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, cT ⟨p, hp⟩ ≠ cell j :=
    fun p hp h1 h2 j he => hC.not_cellInside_cell s j (he ▸ hTmid p hp h1 h2)
  have hB := pathBigon_isCellCycle (Z := tLetters S)
    (f := fun j => cell ((finRotate K ^ j) a)) (gf := fun j => g ((finRotate K ^ j) a)) hL
    (fun j _ => hC.mem _) (fun j _ => hC.edge_mem_pow a j)
    (fun i j hi hj h => finRotate_pow_injOn a (by omega) (by omega) (hC.injective h))
    (fun i j _ _ => hC.edge_ne _ _) hq hT
    (by rw [pow_zero, Perm.one_apply]; exact hT0) hTl
    (fun p hp h1 h2 j _ => hmid p hp h1 h2 _)
  set gB := pathBigonDart D (fun j => g ((finRotate K ^ j) a)) L yT with hgB
  set cellB := pathBigonCell D (fun j => cell ((finRotate K ^ j) a)) L cT with hcellB
  set b := (finRotate K ^ L) a with hb
  -- the cells of the cycle at index `L` and beyond
  have hcellL : cellB ⟨L, by omega⟩ = cell b := by
    rw [hcellB, pathBigonCell_of_ge _ (by simp), show L + n + 1 - L = n + 1 by omega,
      bandCellN_eq _ (by omega)]
    exact hTl
  have hgL : gB ⟨L, by omega⟩ = d b := by
    rw [hgB, pathBigonDart_of_ge _ (by simp), show L + n + 1 - L = n + 1 by omega,
      bandDartN_eq _ (by omega)]
    exact hTn
  have hgLast : D.pairing.edge (gB ⟨L + n, by omega⟩) = d a := by
    rw [hgB, pathBigonDart_of_ge _ (by simp), show L + n + 1 - (L + n) = 1 by omega,
      bandDartN_eq _ (by omega), D.pairing.edge_edge]
    exact hT1
  have hinL : inDart D gB ⟨L, by omega⟩ = inDart D g b := by
    have h1 : inDart D gB ⟨L, by omega⟩ = D.pairing.edge (g ((finRotate K ^ (L - 1)) a)) :=
      pathBigon_inDart _ (by simp only; omega) (by simp only; omega)
    rw [h1, hb, inDart_pow a hL]
  -- the cells of the cycle are cells of `C` or middle cells of the chord
  have hcell_cases : ∀ t : Fin (L + n + 1), (∃ j, cellB t = cell j) ∨
      ∃ q : ℕ, ∃ hq : q < n + 2, 0 < q ∧ q < n + 1 ∧ cellB t = cT ⟨q, hq⟩ ∧
        t.val = L + n + 1 - q := by
    intro t
    by_cases ht : t.val < L
    · exact Or.inl ⟨_, pathBigonCell_of_lt t ht⟩
    · by_cases ht' : t.val = L
      · left
        refine ⟨b, ?_⟩
        rw [← hcellL]
        exact congrArg cellB (Fin.ext ht')
      · right
        refine ⟨L + n + 1 - t.val, by omega, by omega, by omega, ?_, by omega⟩
        rw [hcellB, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
  -- **Step A**: the θ-edge `d (a + i)` is on side `s` of the cycle
  set c := (finRotate K ^ i) a with hc
  have hdC : d c ∈ cycleArc D cellB gB s ⟨i, by omega⟩ := by
    rw [hcellB, hgB, pathBigon_cycleArc _ hi hiL s]
    have h := hdi
    rw [cycleArc_pow a hi s] at h
    exact h
  -- **Step B**: the cells of `C` beyond `a + L` lie on side `!s`
  have hoffA : ∀ j, L < j → j < K → ∀ t, cellB t ≠ cell ((finRotate K ^ j) a) := by
    intro j hj hjm t ht
    rcases hcell_cases t with ⟨j', hj'⟩ | ⟨q, hq, hq0, hq1, hq', -⟩
    · by_cases htL : t.val < L
      · rw [hcellB, pathBigonCell_of_lt t htL] at ht
        have := finRotate_pow_injOn a (by omega) hjm (hC.injective ht)
        omega
      · by_cases htL' : t.val = L
        · have h1 : cellB t = cellB ⟨L, by omega⟩ := congrArg cellB (Fin.ext htL')
          rw [h1, hcellL, hb] at ht
          have := finRotate_pow_injOn a hLK hjm (hC.injective ht)
          omega
        · rw [hcellB, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)] at ht
          exact hmid _ _ (by omega) (by omega) _ ht
    · rw [hq'] at ht
      exact hmid _ _ hq0 hq1 _ ht
  have hcorner : g b ∈ cycleArc D cellB gB (!s) ⟨L, by omega⟩ := by
    have hn := (D.cellDarts_isBoundary (cell b)).nodup
    have hu := hC.mem_inDart b
    have hv := hC.mem b
    have huv : inDart D g b ≠ g b := hC.edge_ne _ _
    cases s
    · have hdL' : d b ∈ arc (D.cellDarts (cell b)) (inDart D g b) (g b) := hdL
      have h := (arc_cyclic hn hu hv huv hdL').1
      simp only [Bool.not_false, cycleArc_true]
      rw [hcellL, hgL, hinL]
      exact h
    · have hdL' : d b ∈ arc (D.cellDarts (cell b)) (g b) (inDart D g b) := hdL
      have h := (arc_cyclic hn hv hu huv.symm hdL').2
      simp only [Bool.not_true, cycleArc_false]
      rw [hcellL, hgL, hinL]
      exact h
  have hbeyond : ∀ t j, j = L + 1 + t → j < K →
      ∀ x ∈ D.cellDarts (cell ((finRotate K ^ j) a)), Side hB.dualPath (!s) (Sum.inl x) := by
    intro t
    induction t with
    | zero =>
      intro j hj hjm x hx
      subst hj
      obtain ⟨h1, h2, h3⟩ := hB.mem_cycleArc hcorner
      obtain ⟨hg, he⟩ := hB.not_path h1 h2 h3
      have hs1 := hB.side_cycleArc (!s) _ hcorner
      have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
      have hm := hC.edge_mem_pow a L
      exact (side_iff_of_components _
        (hB.components_of_not_mem (hoffA _ (by omega) hjm) hm hx)).mp hs2
    | succ t ih =>
      intro j hj hjm x hx
      subst hj
      have hm' := hC.mem ((finRotate K ^ (L + 1 + t)) a)
      have hs1 := ih _ rfl (by omega) _ hm'
      obtain ⟨hg, he⟩ := hB.not_path_of_not_mem (hoffA _ (by omega) (by omega)) hm'
      have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
      have hm := hC.edge_mem_pow a (L + 1 + t)
      rw [show L + 1 + t + 1 = L + 1 + (t + 1) by omega] at hm
      exact (side_iff_of_components _
        (hB.components_of_not_mem (hoffA _ (by omega) hjm) hm hx)).mp hs2
  -- **Step C**: the chord from `a + i` stays on side `s`
  have hwalk : ∀ p, 1 ≤ p → ∀ hp : p ≤ n' + 1,
      Side hB.dualPath s (Sum.inl (yT' ⟨p, by omega⟩)) ∧
        (∀ j, gB j ≠ yT' ⟨p, by omega⟩) ∧ ∀ j, D.pairing.edge (gB j) ≠ yT' ⟨p, by omega⟩ := by
    intro p hp1
    induction p with
    | zero => omega
    | succ p ih =>
      intro hp
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        have h1 : yT' ⟨0 + 1, by omega⟩ = d c := hT'1
        rw [h1]
        obtain ⟨h2, h3, h4⟩ := hB.mem_cycleArc hdC
        exact ⟨hB.side_cycleArc s _ hdC, hB.not_path h2 h3 h4⟩
      · obtain ⟨hs1, hg, he⟩ := ih hp0 (by omega)
        have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
        have hst := hT'.step ⟨p, by omega⟩
        have hin := hT'mid p (by omega) hp0 (by omega)
        have hem : D.pairing.edge (yT' ⟨p, by omega⟩) ∈ D.cellDarts (cT' ⟨p, by omega⟩) := hst.mem
        have hoff : ∀ t, cellB t ≠ cT' ⟨p, by omega⟩ := by
          intro t ht
          rcases hcell_cases t with ⟨j', hj'⟩ | ⟨q, hq, hq0, hq1, hq', htq⟩
          · rw [hj'] at ht
            exact hC.not_cellInside_cell s j' (ht ▸ hin)
          · rw [hq'] at ht
            have hstq := hT.step ⟨q, hq⟩
            rw [ht] at hstq
            rcases hstq.only _ hem (isZDart_edge.mpr (hT'.isZ _)) with h | h
            · -- `yT' p = yT q`, the reverse of a dart of the cycle
              apply he t
              have h' : gB t = D.pairing.edge (yT ⟨q, by omega⟩) := by
                rw [hgB, pathBigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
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
              have h' : gB t₂ = D.pairing.edge (yT ⟨q + 1, by omega⟩) := by
                rw [hgB, pathBigonDart_of_ge t₂ (by omega), bandDartN_eq _ (by omega)]
                exact congrArg (fun z => D.pairing.edge (yT z)) (Fin.ext (by
                  show L + n + 1 - t₂.val = q + 1
                  omega))
              have hy := congrArg D.pairing.edge h
              rw [D.pairing.edge_edge] at hy
              rw [h', hy]
              rfl
        have hnext : yT' ⟨p + 1, by omega⟩ ∈ D.cellDarts (cT' ⟨p, by omega⟩) := hst.mem'
        refine ⟨(side_iff_of_components _ (hB.components_of_not_mem hoff hem hnext)).mp hs2,
          hB.not_path_of_not_mem hoff hnext⟩
  -- **Step D**: where the chord from `a + i` ends
  obtain ⟨hs1, hg, he⟩ := hwalk (n' + 1) (by omega) le_rfl
  have hs2 := (side_iff_of_components _ (hB.components_edge hg he)).mp hs1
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
    have h3 := hbeyond (j - L - 1) j (by omega) hjm _ (hdall _)
    cases s
    · exact not_side_both hB.dualPath dual_genusZero' hs2 h3
    · exact not_side_both hB.dualPath dual_genusZero' hs2 h3

/-! ### A θ-band between two consecutive crossings with a q-band -/

/-- The cells of a band from position `j₀` on, indexed by natural numbers. -/
def bandCellFrom {M : ℕ} (cQ : Fin M → D.Cell) (hM : 0 < M) (j₀ i : ℕ) : D.Cell :=
  cQ ⟨min (j₀ + i) (M - 1), by omega⟩

/-- The darts of a band leaving the cells `bandCellFrom`. -/
def bandDartFrom {M : ℕ} (yQ : Fin (M + 1) → D.Dart) (j₀ i : ℕ) : D.Dart :=
  yQ ⟨min (j₀ + i + 1) M, by omega⟩

lemma bandCellFrom_eq {M : ℕ} (cQ : Fin M → D.Cell) (hM : 0 < M) {j₀ i : ℕ} (h : j₀ + i < M) :
    bandCellFrom cQ hM j₀ i = cQ ⟨j₀ + i, h⟩ :=
  congrArg cQ (Fin.ext (by show min (j₀ + i) (M - 1) = j₀ + i; omega))

lemma bandDartFrom_eq {M : ℕ} (yQ : Fin (M + 1) → D.Dart) {j₀ i : ℕ} (h : j₀ + i + 1 ≤ M) :
    bandDartFrom yQ j₀ i = yQ ⟨j₀ + i + 1, by omega⟩ :=
  congrArg yQ (Fin.ext (by show min (j₀ + i + 1) M = j₀ + i + 1; omega))

/-- **No `(θ, q)`-bigons.** In a dipole-free diagram over `M(S)` without θ-annuli, let `Q` be a
q-band running from the contour to the contour, and `T` a θ-band from the cell `Q j₀` to the cell
`Q (j₀ + k)`, `k ≥ 1`, none of whose other cells is a cell of `Q`. This is impossible. -/
theorem no_crossBigon (hD : D.DipoleFree) (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ [])
    {M : ℕ} {cQ : Fin M → D.Cell} {yQ : Fin (M + 1) → D.Dart} (hQ : IsQBand D M cQ yQ)
    (hQ0 : yQ 0 ∈ D.outside) (hQl : D.pairing.edge (yQ (Fin.last M)) ∈ D.outside)
    {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < M)
    {n : ℕ} {cT : Fin (n + 2) → D.Cell} {yT : Fin (n + 3) → D.Dart} (hT : IsTBand D (n + 2) cT yT)
    (hT0 : cT 0 = cQ ⟨j₀, by omega⟩) (hTl : cT (Fin.last _) = cQ ⟨j₀ + k, hjk⟩)
    (hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ q, cT ⟨p, hp⟩ ≠ cQ q) : False := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hM : 0 < M := by omega
  -- the path of cells `Q j₀, …, Q (j₀ + k)`
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom cQ hM j₀ i = cQ ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom_eq cQ hM (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom yQ j₀ i = yQ ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom_eq yQ (by omega)
  have hmem : ∀ i < k, bandDartFrom yQ j₀ i ∈ D.cellDarts (bandCellFrom cQ hM j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom yQ j₀ i) ∈ D.cellDarts (bandCellFrom cQ hM j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom cQ hM j₀ i = bandCellFrom cQ hM j₀ j →
      i = j := by
    intro i j hi hj h
    rw [hfv i hi, hfv j hj] at h
    have := congrArg Fin.val (hQ.injective h)
    simp only at this
    omega
  have hne : ∀ i j, i < k → j < k →
      D.pairing.edge (bandDartFrom yQ j₀ i) ≠ bandDartFrom yQ j₀ j := by
    intro i j hi hj
    rw [hgfv i hi.le, hgfv j hj.le]
    exact hQ.edge_ne _ _
  have hgZ : ∀ i < k, ¬ D.IsZDart (tLetters S) (bandDartFrom yQ j₀ i) := by
    intro i hi
    rw [hgfv i hi.le]
    exact not_isZDart_q_t (hQ.isZ _)
  have hT0' : cT 0 = bandCellFrom cQ hM j₀ 0 := by
    rw [hfv 0 (by omega)]
    exact hT0
  have hTl' : cT (Fin.last _) = bandCellFrom cQ hM j₀ k := by
    rw [hfv k le_rfl]
    exact hTl
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cT ⟨p, hp⟩ ≠ bandCellFrom cQ hM j₀ j := by
    intro p hp h1 h2 j hj
    rw [hfv j hj]
    exact hmid p hp h1 h2 _
  have hC := pathBigon_isCellCycle (Z := tLetters S) hk hmem hmem' hinj hne hgZ hT hT0' hTl' hmid'
  set cellC := pathBigonCell D (bandCellFrom cQ hM j₀) k cT with hcellC
  set gC := pathBigonDart D (bandDartFrom yQ j₀) k yT with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide hconn ho
  -- the cells of the cycle
  have hCcell : ∀ t : Fin (k + n + 1), (∃ i, ∃ hi : i ≤ k, cellC t = cQ ⟨j₀ + i, by omega⟩) ∨
      ∃ p, ∃ hp : p < n + 2, 0 < p ∧ p < n + 1 ∧ cellC t = cT ⟨p, hp⟩ := by
    intro t
    by_cases ht : t.val < k
    · left
      refine ⟨t.val, ht.le, ?_⟩
      rw [hcellC, pathBigonCell_of_lt t ht, hfv _ ht.le]
    · by_cases ht' : t.val = k
      · left
        refine ⟨k, le_rfl, ?_⟩
        rw [hcellC, pathBigonCell_of_ge t (by omega), ht', show k + n + 1 - k = n + 1 by omega,
          bandCellN_eq _ (by omega)]
        exact hTl
      · right
        refine ⟨k + n + 1 - t.val, by omega, by omega, by omega, ?_⟩
        rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
  have hCQ : ∀ t (q : Fin M), cellC t = cQ q → j₀ ≤ q.val ∧ q.val ≤ j₀ + k := by
    intro t q h
    rcases hCcell t with ⟨i, hi, hi'⟩ | ⟨p, hp, hp0, hp1, hp'⟩
    · rw [hi'] at h
      have := congrArg Fin.val (hQ.injective h)
      simp only at this
      omega
    · rw [hp'] at h
      exact absurd h (hmid p hp hp0 hp1 q)
  have hK0 : 0 < k + n + 1 := by omega
  have hkK : k < k + n + 1 := by omega
  -- **the corner `Q j₀`**
  have hcell0 : cellC ⟨0, hK0⟩ = cQ ⟨j₀, by omega⟩ := by
    rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega)]
    exact hfv 0 (by omega)
  have hg0 : gC ⟨0, hK0⟩ = yQ ⟨j₀ + 1, by omega⟩ := by
    rw [hgC, pathBigonDart_of_lt _ (show 0 < k by omega)]
    exact hgfv 0 (by omega)
  have hin0 : inDart D gC ⟨0, hK0⟩ = yT ⟨1, by omega⟩ := pathBigon_inDart_zero _ rfl
  have hst0 := hQ.step ⟨j₀, by omega⟩
  have ha0 : D.pairing.edge (yQ ⟨j₀, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := hst0.mem
  have hb0 : yQ ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := hst0.mem'
  have hu0 : yT ⟨1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := by
    rw [← hT0]
    exact (hT.step 0).mem'
  have hu0t : D.IsZDart (tLetters S) (yT ⟨1, by omega⟩) := hT.isZ _
  have hcorner0 : yT ⟨1, by omega⟩ ∈ sideArc D cQ yQ s ⟨j₀, by omega⟩ ∧
      cycleArc D cellC gC s ⟨0, hK0⟩ ⊆ sideArc D cQ yQ s ⟨j₀, by omega⟩ := by
    have hcyc : cycleArc D cellC gC s ⟨0, hK0⟩ =
        (bif s then arc (D.cellDarts (cQ ⟨j₀, by omega⟩)) (yQ ⟨j₀ + 1, by omega⟩)
          (yT ⟨1, by omega⟩)
        else arc (D.cellDarts (cQ ⟨j₀, by omega⟩)) (yT ⟨1, by omega⟩)
          (yQ ⟨j₀ + 1, by omega⟩)) := by
      cases s <;> simp only [cycleArc_false, cycleArc_true, hcell0, hg0, hin0, Bool.cond_false,
        Bool.cond_true]
    rcases corner_start (D.cellDarts_isBoundary _).nodup ha0 hb0 hu0 hst0.ne
        (fun h => not_isZDart_q_t (isZDart_edge.mpr (hQ.isZ _)) (h ▸ hu0t))
        (fun h => not_isZDart_q_t (hQ.isZ _) (h ▸ hu0t)) s with ⟨h1, h2⟩ | h
    · rw [hcyc]
      exact ⟨h1, h2⟩
    · exfalso
      rw [← hcyc] at h
      -- the incoming dart of `Q` lies inside: walk `Q` backwards
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      have hRend : D.pairing.edge (D.pairing.edge (yQ (Fin.last M).rev)) ∈ D.outside := by
        rw [D.pairing.edge_edge, Fin.rev_last]
        exact hQ0
      have hRa : D.pairing.edge (yQ (Fin.rev (⟨M - j₀, by omega⟩ : Fin (M + 1)))) =
          D.pairing.edge (yQ ⟨j₀, by omega⟩) :=
        congrArg (fun z => D.pairing.edge (yQ z))
          (Fin.ext (by show M + 1 - (M - j₀ + 1) = j₀; omega))
      obtain ⟨q, hq, hpq, ⟨t, ht⟩, -, -, -, -⟩ := hC.exists_hit hs hQ.reverse hRend
        (p := M - j₀) (by omega) (by rw [hRa]; exact hside) (by rw [hRa]; exact hg')
        (by rw [hRa]; exact he')
      have h5 := hCQ t _ ht
      have h6 : (Fin.rev (⟨q, hq⟩ : Fin M)).val = M - (q + 1) := rfl
      omega
  -- **the corner `Q (j₀ + k)`**
  have hcellk : cellC ⟨k, by omega⟩ = cQ ⟨j₀ + k, hjk⟩ := by
    rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandCellN_eq _ (by omega)]
    exact hTl
  have hgk : gC ⟨k, by omega⟩ = D.pairing.edge (yT ⟨n + 1, by omega⟩) := by
    rw [hgC, pathBigonDart_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandDartN_eq _ (by omega)]
  have hink : inDart D gC ⟨k, by omega⟩ = D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) := by
    rw [hgC, pathBigon_inDart _ (show 0 < k by omega) (show k ≤ k from le_rfl),
      hgfv (k - 1) (by omega)]
    exact congrArg (fun z => D.pairing.edge (yQ z))
      (Fin.ext (by show j₀ + (k - 1) + 1 = j₀ + k; omega))
  have hstk := hQ.step ⟨j₀ + k, hjk⟩
  have hak : D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := hstk.mem
  have hbk : yQ ⟨j₀ + k + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := hstk.mem'
  have huk : D.pairing.edge (yT ⟨n + 1, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := by
    rw [← hTl]
    exact (hT.step (Fin.last _)).mem
  have hukt : D.IsZDart (tLetters S) (D.pairing.edge (yT ⟨n + 1, by omega⟩)) :=
    isZDart_edge.mpr (hT.isZ _)
  have hcornerk : D.pairing.edge (yT ⟨n + 1, by omega⟩) ∈ sideArc D cQ yQ s ⟨j₀ + k, hjk⟩ ∧
      cycleArc D cellC gC s ⟨k, by omega⟩ ⊆ sideArc D cQ yQ s ⟨j₀ + k, hjk⟩ := by
    have hcyc : cycleArc D cellC gC s ⟨k, by omega⟩ =
        (bif s then arc (D.cellDarts (cQ ⟨j₀ + k, hjk⟩)) (D.pairing.edge (yT ⟨n + 1, by omega⟩))
          (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
        else arc (D.cellDarts (cQ ⟨j₀ + k, hjk⟩)) (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
          (D.pairing.edge (yT ⟨n + 1, by omega⟩))) := by
      cases s <;> simp only [cycleArc_false, cycleArc_true, hcellk, hgk, hink, Bool.cond_false,
        Bool.cond_true]
    rcases corner_end (D.cellDarts_isBoundary _).nodup hak hbk huk hstk.ne
        (fun h => not_isZDart_q_t (isZDart_edge.mpr (hQ.isZ _)) (h ▸ hukt))
        (fun h => not_isZDart_q_t (hQ.isZ _) (h ▸ hukt)) s with ⟨h1, h2⟩ | h
    · rw [hcyc]
      exact ⟨h1, h2⟩
    · exfalso
      rw [← hcyc] at h
      -- the outgoing dart of `Q` lies inside: walk `Q` forwards
      obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc h
      obtain ⟨hg', he'⟩ := hC.not_path m1 m2 m3
      have hside := hC.side_cycleArc s _ h
      obtain ⟨q, hq, hpq, ⟨t, ht⟩, -, -, -, -⟩ := hC.exists_hit hs hQ hQl
        (p := j₀ + k + 1) (by omega) hside hg' he'
      have h5 := hCQ t _ ht
      simp only at h5
      omega
  obtain ⟨hA0, hsub0⟩ := hcorner0
  obtain ⟨hAk, hsubk⟩ := hcornerk
  -- the rule and the signs of `T` at its two ends
  have hTrule : ruleOf S (D.label (yT ⟨1, by omega⟩)).1 =
      ruleOf S (D.label (D.pairing.edge (yT ⟨n + 1, by omega⟩))).1 := by
    rw [D.paired]
    exact (IsTBand.rule_eq hP hT _).trans (IsTBand.rule_eq hP hT _).symm
  have hTsign : (D.label (yT ⟨1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨n + 1, by omega⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨1, by omega⟩, hT.sign_eq ⟨n + 1, by omega⟩]
    cases (D.label (yT 0)).2 <;> simp
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `Q`
    obtain rfl : k = 1 := by omega
    exact not_adjacent_q hD hQ (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩) rfl hA0 hu0t hAk hukt
      hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin M, ∃ z, z ∈ sideArc D cQ yQ s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (IsQBand.oneOf_t hQ s i)
  choose dQ hdQ using hex
  let d : Fin (k + n + 1) → D.Dart := fun t =>
    if h : 1 ≤ t.val ∧ t.val < k then dQ ⟨j₀ + t.val, by omega⟩ else gC t
  have hd_good : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t = dQ ⟨j₀ + t.val, by omega⟩ :=
    fun t h => dite_eq_left h
  have hd_bad : ∀ t, ¬ (1 ≤ t.val ∧ t.val < k) → d t = gC t := fun t h => dite_eq_right h
  have hcycQ : ∀ t : Fin (k + n + 1), ∀ (h1 : 1 ≤ t.val) (h2 : t.val < k),
      cycleArc D cellC gC s t = sideArc D cQ yQ s ⟨j₀ + t.val, by omega⟩ := by
    intro t h1 h2
    rw [hcellC, hgC, pathBigon_cycleArc t h1 h2 s, hfv _ h2.le, hgfv _ h2.le,
      hgfv (t.val - 1) (by omega)]
    have e : (⟨j₀ + (t.val - 1) + 1, by omega⟩ : Fin (M + 1)) =
        Fin.castSucc ⟨j₀ + t.val, by omega⟩ :=
      Fin.ext (by show j₀ + (t.val - 1) + 1 = j₀ + t.val; omega)
    rw [e]
    rfl
  have hd_mem : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t ∈ cycleArc D cellC gC s t := by
    intro t h
    rw [hcycQ t h.1 h.2, hd_good t h]
    exact (hdQ _).1
  have hd_t : ∀ t (h : 1 ≤ t.val ∧ t.val < k), isT S (D.label (d t)).1 = true := by
    intro t h
    rw [hd_good t h]
    exact (hdQ _).2
  have hdall : ∀ t, d t ∈ D.cellDarts (cellC t) := by
    intro t
    by_cases h : 1 ≤ t.val ∧ t.val < k
    · exact (hC.mem_cycleArc (hd_mem t h)).1
    · rw [hd_bad t h]
      exact hC.mem t
  have hbad : ∀ t, ∀ x ∈ cycleArc D cellC gC s t, isT S (D.label x).1 = true →
      (1 ≤ t.val ∧ t.val < k) ∧ x = d t := by
    intro t x hx hxt
    obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc hx
    by_cases ht : 1 ≤ t.val ∧ t.val < k
    · refine ⟨ht, ?_⟩
      rw [hcycQ t ht.1 ht.2] at hx
      rw [hd_good t ht]
      exact OneOf.eq_of_mem (IsQBand.oneOf_t hQ s _) hx (hdQ _).1 hxt (hdQ _).2
    · exfalso
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · obtain rfl : t = ⟨0, hK0⟩ := Fin.ext ht0
        have hx' := hsub0 hx
        have := OneOf.eq_of_mem (IsQBand.oneOf_t hQ s _) hx' hA0 hxt hu0t
        exact m2 (this.trans hin0.symm)
      · by_cases htk : t.val = k
        · obtain rfl : t = ⟨k, hkK⟩ := Fin.ext htk
          have hx' := hsubk hx
          have := OneOf.eq_of_mem (IsQBand.oneOf_t hQ s _) hx' hAk hxt hukt
          exact m3 (this.trans hgk.symm)
        · -- a cell of `T`
          have htk' : k < t.val := by omega
          have hcellt : cellC t = cT ⟨k + n + 1 - t.val, by omega⟩ := by
            rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega)]
          have hgt : gC t = D.pairing.edge (yT ⟨k + n + 1 - t.val, by omega⟩) := by
            rw [hgC, pathBigonDart_of_ge t (by omega), bandDartN_eq _ (by omega)]
          have hint : inDart D gC t = yT ⟨k + n + 1 - t.val + 1, by omega⟩ := by
            rw [hgC, pathBigon_inDart_band t htk', bandDartN_eq _ (by omega)]
            exact congrArg yT (Fin.ext (by show k + n + 2 - t.val = k + n + 1 - t.val + 1; omega))
          rw [hcellt] at m1
          rcases (hT.step ⟨k + n + 1 - t.val, by omega⟩).only x m1 hxt with h | h
          · exact m3 (h.trans hgt.symm)
          · exact m2 (h.trans hint.symm)
  -- a chord from the cell `1`
  have h1good : 1 ≤ (⟨1, by omega⟩ : Fin (k + n + 1)).val ∧
      (⟨1, by omega⟩ : Fin (k + n + 1)).val < k := ⟨le_rfl, by show 1 < k; omega⟩
  obtain ⟨b, hbg, hb⟩ := exists_chordC hnoT hC hs hbad (hd_mem _ h1good) (hd_t _ h1good)
  have hb1 : b.val ≠ 1 := fun h => hb.ne (Fin.ext h.symm)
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
    · -- two neighbouring cells of `Q` joined by a chord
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
      exact not_adjacent_q hD hQ (i := ⟨j₀ + a.val, by omega⟩)
        (j := ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩)
        (by show j₀ + ((finRotate (k + n + 1) ^ 1) a).val = j₀ + a.val + 1; omega)
        (hdQ _).1 (hdQ _).2 (hdQ _).1 (hdQ _).2 hrule hsign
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
      exact not_isZDart_q_t (hQ.isZ _)
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordC.inside hC hdall (by omega : 1 ≤ L) (by omega) hq hch
      (hd_mem _ hgL) (i := 1) one_pos (by omega) (hd_mem _ hg1) hce
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact hce.ne rfl
    have hGj : G (j - 1) := by
      refine ⟨(finRotate (k + n + 1) ^ 1) a, hg1.1, by rw [hv1]; omega, ?_⟩
      have he : (finRotate (k + n + 1) ^ (j - 1)) ((finRotate (k + n + 1) ^ 1) a) =
          (finRotate (k + n + 1) ^ j) a := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- `no_crossBigon` with the two crossings given as cells of `Q`. -/
theorem no_crossBigon' (hD : D.DipoleFree) (hnoT : ∀ m cell y, ¬ IsTAnnulus D m cell y)
    (hconn : ∀ a b, D.pairing.components a b) (ho : D.outside ≠ [])
    {M : ℕ} {cQ : Fin M → D.Cell} {yQ : Fin (M + 1) → D.Dart} (hQ : IsQBand D M cQ yQ)
    (hQ0 : yQ 0 ∈ D.outside) (hQl : D.pairing.edge (yQ (Fin.last M)) ∈ D.outside)
    {q₀ q₁ : Fin M} (hlt : q₀.val < q₁.val)
    {n : ℕ} {cT : Fin (n + 2) → D.Cell} {yT : Fin (n + 3) → D.Dart} (hT : IsTBand D (n + 2) cT yT)
    (hT0 : cT 0 = cQ q₀) (hTl : cT (Fin.last _) = cQ q₁)
    (hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ q, cT ⟨p, hp⟩ ≠ cQ q) : False := by
  have h1 := q₁.isLt
  exact no_crossBigon hD hnoT hconn ho hQ hQ0 hQl (j₀ := q₀.val) (k := q₁.val - q₀.val)
    (by omega) (by omega) hT (hT0.trans (congrArg cQ (Fin.ext rfl)))
    (hTl.trans (congrArg cQ (Fin.ext (by show q₁.val = q₀.val + (q₁.val - q₀.val); omega)))) hmid

/-! ### Bands cross at most once -/

/-- **A θ-band and a q-band cross at most once** (W25 Lemma 7.1, W20 Lemma 6.1): in a minimal
diagram over `M(S)`, a θ-band and a q-band have at most one common cell. -/
theorem tBand_qBand_cross_at_most_once_of_isMinimal (hD : D.IsMinimal)
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : IsTBand D m₁ cell₁ y₁) (hB₂ : IsQBand D m₂ cell₂ y₂)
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
  have hnoQ := no_qAnnulus_of_isMinimal hD
  obtain ⟨M, cQ, yQ, i₀, hle, hQ, hQ0, hQl, hcells⟩ :=
    hB₂.exists_extension (forall_isBandCell_q hP) hnoQ
  classical
  by_contra hne
  -- two crossings of the θ-band with `Q`, consecutive along the θ-band
  let Sx : ℕ → Prop := fun n => ∃ a, ∃ (ha : a + n + 1 < m₁),
    (∃ q, cell₁ ⟨a, by omega⟩ = cQ q) ∧ ∃ q, cell₁ ⟨a + n + 1, ha⟩ = cQ q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i'.val - i.val - 1, i.val, by omega, ⟨_, h.trans (hcells j)⟩,
        ⟨_, (congrArg cell₁
          (Fin.ext (by show i.val + (i'.val - i.val - 1) + 1 = i'.val; omega))).trans
          (h'.trans (hcells j'))⟩⟩
    · exact ⟨i.val - i'.val - 1, i'.val, by omega, ⟨_, h'.trans (hcells j')⟩,
        ⟨_, (congrArg cell₁
          (Fin.ext (by show i'.val + (i.val - i'.val - 1) + 1 = i.val; omega))).trans
          (h.trans (hcells j))⟩⟩
  obtain ⟨a, ha, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩ := Nat.find_spec hS
  set n := Nat.find hS with hn
  have hmin : ∀ t, 0 < t → t ≤ n → ∀ ht : a + t < m₁, ∀ q, cell₁ ⟨a + t, ht⟩ ≠ cQ q := by
    intro t ht0 htn ht q hq
    have : Sx (t - 1) := ⟨a, by omega, ⟨ja, hja⟩, ⟨q, by convert hq using 3; omega⟩⟩
    have := Nat.find_min' hS this
    omega
  have hjne : ja ≠ jb := by
    intro hj
    rw [hj, ← hjb] at hja
    have := congrArg Fin.val (hB₁.injective hja)
    simp only at this
    omega
  have hseg := hB₁.segment a (n + 1) (by omega)
  have hs0 : cell₁ ⟨a + ((0 : Fin (n + 1 + 1)) : ℕ), by omega⟩ = cell₁ ⟨a, by omega⟩ :=
    congrArg cell₁ (Fin.ext (by simp))
  have hsl : cell₁ ⟨a + ((Fin.last (n + 1) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
      cell₁ ⟨a + n + 1, ha⟩ :=
    congrArg cell₁ (Fin.ext (by show a + (n + 1) = a + n + 1; omega))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
  · exact no_crossBigon' hD.dipoleFree hnoT hconn ho hQ hQ0 hQl hlt hseg (hs0.trans hja)
      (hsl.trans hjb) (fun p hp h1 h2 q => hmin p h1 (by omega) (by omega) q)
  · have hT0 : cell₁ ⟨a + ((Fin.rev (0 : Fin (n + 1 + 1)) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
        cQ jb := by
      rw [← hjb]
      exact congrArg cell₁ (Fin.ext (by show a + (n + 1 + 1 - (0 + 1)) = a + n + 1; omega))
    have hTl : cell₁ ⟨a + ((Fin.rev (Fin.last (n + 1)) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
        cQ ja := by
      rw [← hja]
      exact congrArg cell₁ (Fin.ext (by show a + (n + 1 + 1 - (n + 1 + 1)) = a; omega))
    exact no_crossBigon' hD.dipoleFree hnoT hconn ho hQ hQ0 hQl hlt hseg.reverse hT0 hTl
      (fun p hp h1 h2 q hq => hmin (n + 1 - p) (by omega) (by omega) (by omega) q
        ((congrArg cell₁
          (Fin.ext (by show a + (n + 1 - p) = a + (n + 1 + 1 - (p + 1)); omega))).trans hq))

/-- **No `(θ, q)`-annuli** (W25 Lemma 7.1, W20 Lemma 6.1): a minimal diagram over `M(S)` contains
no θ-band segment and q-band segment, each of at least two cells, having exactly their first and
last cells in common. No condition on the corner cells is needed. -/
theorem no_crossAnnulus_of_isMinimal (hD : D.IsMinimal) (m₁ : ℕ) (cell₁ : Fin (m₁ + 2) → D.Cell)
    (y₁ : Fin (m₁ + 3) → D.Dart) (m₂ : ℕ) (cell₂ : Fin (m₂ + 2) → D.Cell)
    (y₂ : Fin (m₂ + 3) → D.Dart) :
    ¬ D.IsCrossAnnulus (tLetters S) (qLetters S) m₁ cell₁ y₁ m₂ cell₂ y₂ := by
  rintro ⟨hB₁, hB₂, hends, -⟩
  have hne : (0 : Fin (m₁ + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rcases hends with ⟨h0, hl⟩ | ⟨h0, hl⟩
  · exact hne (tBand_qBand_cross_at_most_once_of_isMinimal hD hB₁ hB₂ h0 hl)
  · exact hne (tBand_qBand_cross_at_most_once_of_isMinimal hD hB₁ hB₂ h0 hl)

end SDiagram

end

end BurnsideDehn
