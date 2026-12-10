/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.DiskPres

/-!
# A θ-band and a q-band ending anywhere cross at most once

W25 (Wagner, arXiv:2509.17841) Lemma 8.3(a), W20 (Wagner, arXiv:2010.05381) Lemma 8.1(1), after
Ol'shanskii (On subgroup distortion in finitely presented groups, 1997, Lemma 6.1).

`IsSPres.tBand_qBand_cross_at_most_once` (in `AnnuliOmegaCross`) needs the q-band to run from the
contour to the contour; over `G(S)`, `G_Ω(S)` and the disk presentations a q-band may end on a hub
or a disk. Here the roles are exchanged: the θ-band runs from the contour to the contour and the
q-band is arbitrary. The bigon formed by the q-band and the θ-band between two consecutive
crossings is excluded as in `no_crossBigon` (chords from the inner sides of the q-band), and its
corners are controlled by walking along the θ-band, as in `no_crossBigonA`: at a corner, the
continuations of the two bands lie on the same arc of the corner cell, and the continuation of the
θ-band cannot enter the inside of the bigon, because the θ-band would have to leave it through a
cell of the bigon.

## Main results

* `IsSPres.no_crossBigonQ`: no bigon formed by a θ-band running from the contour to the contour and
  a segment of a q-band whose inner cells are not cells of the θ-band.
* `IsSPres.tBand_qBand_cross_at_most_once'`: in a dipole-free diagram over a presentation with
  `IsSPres S P`, a θ-band running from the contour to the contour and any q-band have at most one
  common cell.
* `tBand_qBand_cross_at_most_once_gΩDisk'`, `tBand_qBand_cross_at_most_once_gDisk'`: the same over
  the disk presentations of `G_Ω(S)` and `G(S)`.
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
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w}

/-- Each side of a `(θ, q)`-cell of a θ-band carries exactly one q-letter. -/
lemma IsTBand.oneOf_q_of_isTQCell {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : IsTBand D m cell y) {i : Fin m} (hi : IsTQCell D (cell i)) (s : Bool) :
    OneOf (isQ S) ((sideArc D cell y s i).map D.label) := by
  have hB' : D.IsBand {x | isT S x = true} m cell y := hB
  obtain ⟨r, k, hrk⟩ := hi
  have hsplit : Split (isT S) (D.relator (cell i)) (tLetter S r (k + 1) true)
      (aWord S ((S.rule r).α (k + 1))⁻¹ ++ qLetter S ((S.rule r).tgt k) false ::
        aWord S ((S.rule r).ω k)⁻¹) (tLetter S r k false) [qLetter S ((S.rule r).src k) true] := by
    rw [hrk]
    exact split_thetaQWord_t S r k
  exact hB'.oneOf_sideArc i hsplit (oneOf_q_split_thetaQWord₁ r k)
    (oneOf_q_split_thetaQWord₂ r k) s

/-- **No `(θ, q)`-bigons, θ-band from contour to contour.** In a dipole-free diagram over a
presentation with `IsSPres S P`, let `T` be a θ-band running from the contour to the contour and
`Q` a q-band whose cells `Q j₀` and `Q (j₀ + k)` (`k ≥ 1`) are the cells `T q₀` and
`T (q₀ + n + 1)`, and whose cells strictly between are not cells of `T`. This is impossible. -/
theorem IsSPres.no_crossBigonQ (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {q₀ n : ℕ} (hqM : q₀ + n + 1 < M)
    {MQ : ℕ} {cQ : Fin MQ → D.Cell} {yQ : Fin (MQ + 1) → D.Dart}
    (hQ : IsQBand D MQ cQ yQ) {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < MQ)
    (hQ0 : cQ ⟨j₀, by omega⟩ = cT ⟨q₀, by omega⟩) (hQl : cQ ⟨j₀ + k, hjk⟩ = cT ⟨q₀ + n + 1, hqM⟩)
    (hmid : ∀ i (_ : 0 < i) (_ : i < k) q, cQ ⟨j₀ + i, by omega⟩ ≠ cT q) : False := by
  have hMQ : 0 < MQ := by omega
  have hQT : ∀ (i : Fin (MQ + 1)) (x : D.Dart), D.IsZDart (tLetters S) x → x ≠ yQ i :=
    fun i x hx he => not_isZDart_q_t (hQ.isZ i) (he ▸ hx)
  have hQT' : ∀ (i : Fin (MQ + 1)) (x : D.Dart), D.IsZDart (tLetters S) x →
      x ≠ D.pairing.edge (yQ i) :=
    fun i x hx he => not_isZDart_q_t (isZDart_edge.mpr (hQ.isZ i)) (he ▸ hx)
  -- the segment of `T`
  obtain ⟨cS, yS, hS, hcS, hyS⟩ : ∃ (cS : Fin (n + 2) → D.Cell) (yS : Fin (n + 3) → D.Dart),
      IsTBand D (n + 2) cS yS ∧ (∀ p (hp : p < n + 2), cS ⟨p, hp⟩ = cT ⟨q₀ + p, by omega⟩) ∧
        ∀ p (hp : p < n + 3), yS ⟨p, hp⟩ = yT ⟨q₀ + p, by omega⟩ :=
    ⟨_, _, hT.segment q₀ (n + 1) (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
  -- the path of cells `Q j₀, …, Q (j₀ + k)`
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom' cQ hMQ j₀ i = cQ ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom'_eq cQ hMQ (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom' yQ j₀ i = yQ ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom'_eq yQ (by omega)
  have hmem : ∀ i < k, bandDartFrom' yQ j₀ i ∈ D.cellDarts (bandCellFrom' cQ hMQ j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom' yQ j₀ i) ∈ D.cellDarts (bandCellFrom' cQ hMQ j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom' cQ hMQ j₀ i = bandCellFrom' cQ hMQ j₀ j →
      i = j := by
    intro i j hi hj h
    rw [hfv i hi, hfv j hj] at h
    have := congrArg Fin.val (hQ.injective h)
    simp only at this
    omega
  have hne : ∀ i j, i < k → j < k →
      D.pairing.edge (bandDartFrom' yQ j₀ i) ≠ bandDartFrom' yQ j₀ j := by
    intro i j hi hj
    rw [hgfv i hi.le, hgfv j hj.le]
    exact hQ.edge_ne _ _
  have hgZ : ∀ i < k, ¬ D.IsZDart (tLetters S) (bandDartFrom' yQ j₀ i) := by
    intro i hi
    rw [hgfv i hi.le]
    exact not_isZDart_q_t (hQ.isZ _)
  have hS0 : cS 0 = bandCellFrom' cQ hMQ j₀ 0 := by
    rw [hfv 0 (by omega), show (0 : Fin (n + 2)) = ⟨0, by omega⟩ from Fin.ext (by simp), hcS]
    exact hQ0.symm
  have hSl : cS (Fin.last _) = bandCellFrom' cQ hMQ j₀ k := by
    rw [hfv k le_rfl]
    have e : cT ⟨q₀ + (n + 1), by omega⟩ = cT ⟨q₀ + n + 1, hqM⟩ := rfl
    exact (hcS (n + 1) (by omega)).trans (e.trans hQl.symm)
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cS ⟨p, hp⟩ ≠ bandCellFrom' cQ hMQ j₀ j := by
    intro p hp h1 h2 j hj
    rw [hfv j hj, hcS]
    intro h
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have := congrArg Fin.val (hT.injective (h.trans hQ0))
      simp only at this
      omega
    · rcases Nat.lt_or_ge j k with hjk' | hjk'
      · exact hmid j hj0 hjk' _ h.symm
      · obtain rfl : j = k := by omega
        have := congrArg Fin.val (hT.injective (h.trans hQl))
        simp only at this
        omega
  have hC := pathBigon_isCellCycle (Z := tLetters S) hk hmem hmem' hinj hne hgZ hS hS0 hSl hmid'
  set cellC := pathBigonCell D (bandCellFrom' cQ hMQ j₀) k cS with hcellC
  set gC := pathBigonDart D (bandDartFrom' yQ j₀) k yS with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
  -- the cells of the cycle that are cells of `T`
  have hCT : ∀ t (q : Fin M), cellC t = cT q → q₀ ≤ q.val ∧ q.val ≤ q₀ + n + 1 := by
    intro t q h
    have ht' := t.isLt
    by_cases ht : t.val < k
    · rw [hcellC, pathBigonCell_of_lt t ht, hfv _ ht.le] at h
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · have h' : cQ ⟨j₀, by omega⟩ = cT q := (congrArg cQ (Fin.ext (by simp [ht0]))).trans h
        have := congrArg Fin.val (hT.injective (hQ0.symm.trans h'))
        simp only at this
        omega
      · exact absurd h (hmid t.val ht0 ht q)
    · rw [hcellC, pathBigonCell_of_ge t (by omega), bandCellN_eq _ (by omega), hcS] at h
      have := congrArg Fin.val (hT.injective h)
      simp only at this
      omega
  have hK0 : 0 < k + n + 1 := by omega
  have hkK : k < k + n + 1 := by omega
  -- **the corner `Q j₀ = T q₀`**
  have hcell0 : cellC ⟨0, hK0⟩ = cQ ⟨j₀, by omega⟩ := by
    rw [hcellC, pathBigonCell_of_lt _ (show 0 < k by omega)]
    exact hfv 0 (by omega)
  have hg0 : gC ⟨0, hK0⟩ = yQ ⟨j₀ + 1, by omega⟩ := by
    rw [hgC, pathBigonDart_of_lt _ (show 0 < k by omega)]
    exact hgfv 0 (by omega)
  have hin0 : inDart D gC ⟨0, hK0⟩ = yT ⟨q₀ + 1, by omega⟩ :=
    (pathBigon_inDart_zero _ rfl).trans (hyS 1 (by omega))
  have hstQ0 := hQ.step ⟨j₀, by omega⟩
  have hstT0 := hT.step ⟨q₀, by omega⟩
  have haQ0 : D.pairing.edge (yQ ⟨j₀, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := hstQ0.mem
  have hbQ0 : yQ ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := hstQ0.mem'
  have haT0 : D.pairing.edge (yT ⟨q₀, by omega⟩) ∈ D.cellDarts (cT ⟨q₀, by omega⟩) := hstT0.mem
  have hbT0 : yT ⟨q₀ + 1, by omega⟩ ∈ D.cellDarts (cT ⟨q₀, by omega⟩) := hstT0.mem'
  have huQ0 : yT ⟨q₀ + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀, by omega⟩) := by
    rw [hQ0]
    exact hbT0
  have huT0 : yQ ⟨j₀ + 1, by omega⟩ ∈ D.cellDarts (cT ⟨q₀, by omega⟩) := by
    rw [← hQ0]
    exact hbQ0
  have hTQ0 : IsTQCell D (cT ⟨q₀, by omega⟩) :=
    hQ0 ▸ hP.isTQCell_of_isBandCell_q (hQ.step ⟨j₀, by omega⟩).isBandCell
  have hcycT0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨q₀, by omega⟩)) (yT ⟨q₀ + 1, by omega⟩)
        (yQ ⟨j₀ + 1, by omega⟩)
      else arc (D.cellDarts (cT ⟨q₀, by omega⟩)) (yQ ⟨j₀ + 1, by omega⟩)
        (yT ⟨q₀ + 1, by omega⟩)) := by
    have hc : cellC ⟨0, hK0⟩ = cT ⟨q₀, by omega⟩ := hcell0.trans hQ0
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hg0, hin0, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycQ0 : cycleArc D cellC gC s ⟨0, hK0⟩ =
      (bif s then arc (D.cellDarts (cQ ⟨j₀, by omega⟩)) (yQ ⟨j₀ + 1, by omega⟩)
        (yT ⟨q₀ + 1, by omega⟩)
      else arc (D.cellDarts (cQ ⟨j₀, by omega⟩)) (yT ⟨q₀ + 1, by omega⟩)
        (yQ ⟨j₀ + 1, by omega⟩)) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcell0, hg0, hin0, Bool.cond_false,
      Bool.cond_true]
  -- the inner side of the corner lies in a side of `T`
  have hTside0 : yQ ⟨j₀ + 1, by omega⟩ ∈ sideArc D cT yT (!s) ⟨q₀, by omega⟩ ∧
      cycleArc D cellC gC s ⟨0, hK0⟩ ⊆ sideArc D cT yT (!s) ⟨q₀, by omega⟩ := by
    rcases corner_start (D.cellDarts_isBoundary _).nodup haT0 hbT0 huT0 hstT0.ne
        (hQT ⟨j₀ + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ ⟨q₀, by omega⟩))).symm
        (hQT ⟨j₀ + 1, by omega⟩ _ (hT.isZ ⟨q₀ + 1, by omega⟩)).symm (!s) with ⟨h1, h2⟩ | h
    · refine ⟨h1, ?_⟩
      rw [hcycT0]
      exact h2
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
  -- hence the inner side of the corner lies in the inner side of `Q`
  have hcorner0 : yT ⟨q₀ + 1, by omega⟩ ∈ sideArc D cQ yQ s ⟨j₀, by omega⟩ ∧
      cycleArc D cellC gC s ⟨0, hK0⟩ ⊆ sideArc D cQ yQ s ⟨j₀, by omega⟩ := by
    rcases corner_start (D.cellDarts_isBoundary _).nodup haQ0 hbQ0 huQ0 hstQ0.ne
        (hQT' ⟨j₀, by omega⟩ _ (hT.isZ _)) (hQT ⟨j₀ + 1, by omega⟩ _ (hT.isZ _)) s with
      ⟨h1, h2⟩ | h
    · rw [hcycQ0]
      exact ⟨h1, h2⟩
    · -- the incoming dart of `Q` would lie inside, on the same side of `T` as the outgoing one
      exfalso
      rw [← hcycQ0] at h
      have h' := hTside0.2 h
      exact hstQ0.ne (OneOf.eq_of_mem (hT.oneOf_q_of_isTQCell hTQ0 (!s)) h' hTside0.1
        (isZDart_edge.mpr (hQ.isZ _)) (hQ.isZ _))
  -- **the corner `Q (j₀ + k) = T (q₀ + n + 1)`**
  have hcellk : cellC ⟨k, hkK⟩ = cQ ⟨j₀ + k, hjk⟩ := by
    rw [hcellC, pathBigonCell_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandCellN_eq _ (by omega), hcS]
    exact hQl.symm
  have hgk : gC ⟨k, hkK⟩ = D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) := by
    rw [hgC, pathBigonDart_of_ge _ (show k ≤ k from le_rfl),
      show k + n + 1 - k = n + 1 by omega, bandDartN_eq _ (by omega)]
    exact congrArg D.pairing.edge (hyS (n + 1) (by omega))
  have hink : inDart D gC ⟨k, hkK⟩ = D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) := by
    rw [hgC, pathBigon_inDart _ (show 0 < k by omega) (show k ≤ k from le_rfl),
      hgfv (k - 1) (by omega)]
    exact congrArg (fun z => D.pairing.edge (yQ z))
      (Fin.ext (by show j₀ + (k - 1) + 1 = j₀ + k; omega))
  have hstQk := hQ.step ⟨j₀ + k, hjk⟩
  have hstTk := hT.step ⟨q₀ + n + 1, hqM⟩
  have haQk : D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) :=
    hstQk.mem
  have hbQk : yQ ⟨j₀ + k + 1, by omega⟩ ∈ D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := hstQk.mem'
  have haTk : D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩) := hstTk.mem
  have hbTk : yT ⟨q₀ + n + 2, by omega⟩ ∈ D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩) := hstTk.mem'
  have huQk : D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
      D.cellDarts (cQ ⟨j₀ + k, hjk⟩) := by
    rw [hQl]
    exact haTk
  have huTk : D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) ∈ D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩) := by
    rw [← hQl]
    exact haQk
  have hTQk : IsTQCell D (cT ⟨q₀ + n + 1, hqM⟩) :=
    hQl ▸ hP.isTQCell_of_isBandCell_q (hQ.step ⟨j₀ + k, hjk⟩).isBandCell
  have hcycTk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif !s then arc (D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩)) (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))
      else arc (D.cellDarts (cT ⟨q₀ + n + 1, hqM⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))) := by
    have hc : cellC ⟨k, hkK⟩ = cT ⟨q₀ + n + 1, hqM⟩ := hcellk.trans hQl
    cases s <;> simp only [cycleArc_false, cycleArc_true, hc, hgk, hink, Bool.not_true,
      Bool.not_false, Bool.cond_false, Bool.cond_true]
  have hcycQk : cycleArc D cellC gC s ⟨k, hkK⟩ =
      (bif s then arc (D.cellDarts (cQ ⟨j₀ + k, hjk⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))
        (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
      else arc (D.cellDarts (cQ ⟨j₀ + k, hjk⟩)) (D.pairing.edge (yQ ⟨j₀ + k, by omega⟩))
        (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))) := by
    cases s <;> simp only [cycleArc_false, cycleArc_true, hcellk, hgk, hink, Bool.cond_false,
      Bool.cond_true]
  have hTsidek : D.pairing.edge (yQ ⟨j₀ + k, by omega⟩) ∈
        sideArc D cT yT (!s) ⟨q₀ + n + 1, hqM⟩ ∧
      cycleArc D cellC gC s ⟨k, hkK⟩ ⊆ sideArc D cT yT (!s) ⟨q₀ + n + 1, hqM⟩ := by
    rcases corner_end (D.cellDarts_isBoundary _).nodup haTk hbTk huTk hstTk.ne
        (hQT' ⟨j₀ + k, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))).symm
        (hQT' ⟨j₀ + k, by omega⟩ _ (hT.isZ ⟨q₀ + n + 2, by omega⟩)).symm (!s) with
      ⟨h1, h2⟩ | h
    · refine ⟨h1, ?_⟩
      rw [hcycTk]
      exact h2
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
  have hcornerk : D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩) ∈
        sideArc D cQ yQ s ⟨j₀ + k, hjk⟩ ∧
      cycleArc D cellC gC s ⟨k, hkK⟩ ⊆ sideArc D cQ yQ s ⟨j₀ + k, hjk⟩ := by
    rcases corner_end (D.cellDarts_isBoundary _).nodup haQk hbQk huQk hstQk.ne
        (hQT' ⟨j₀ + k, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _)))
        (hQT ⟨j₀ + k + 1, by omega⟩ _ (isZDart_edge.mpr (hT.isZ _))) s with ⟨h1, h2⟩ | h
    · rw [hcycQk]
      exact ⟨h1, h2⟩
    · exfalso
      rw [← hcycQk] at h
      have h' := hTsidek.2 h
      exact hstQk.ne (OneOf.eq_of_mem (hT.oneOf_q_of_isTQCell hTQk (!s)) hTsidek.1 h'
        (isZDart_edge.mpr (hQ.isZ _)) (hQ.isZ _))
  obtain ⟨hA0, hsub0⟩ := hcorner0
  obtain ⟨hAk, hsubk⟩ := hcornerk
  have hu0t : D.IsZDart (tLetters S) (yT ⟨q₀ + 1, by omega⟩) := hT.isZ _
  have hukt : D.IsZDart (tLetters S) (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩)) :=
    isZDart_edge.mpr (hT.isZ _)
  -- the rule and the signs of `T` at the two corners
  have hTrule : ruleOf S (D.label (yT ⟨q₀ + 1, by omega⟩)).1 =
      ruleOf S (D.label (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))).1 := by
    rw [D.paired]
    exact (hP.rule_eq hT _).trans (hP.rule_eq hT _).symm
  have hTsign : (D.label (yT ⟨q₀ + 1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨q₀ + 1, by omega⟩, hT.sign_eq ⟨q₀ + n + 1, _⟩]
    cases (D.label (yT 0)).2 <;> simp
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `Q`
    obtain rfl : k = 1 := by omega
    exact hP.not_adjacent_q_succ hD hQ (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩) rfl hA0 hu0t hAk
      hukt hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin MQ, ∃ z, z ∈ sideArc D cQ yQ s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (hP.qBand_oneOf_t hQ s i)
  choose dQ hdQ using hex
  let d : Fin (k + n + 1) → D.Dart := fun t =>
    if h : 1 ≤ t.val ∧ t.val < k then dQ ⟨j₀ + t.val, by omega⟩ else gC t
  have hd_good : ∀ t (h : 1 ≤ t.val ∧ t.val < k), d t = dQ ⟨j₀ + t.val, by omega⟩ :=
    fun t h => dite_eq_left h
  have hcycQ : ∀ t : Fin (k + n + 1), ∀ (h1 : 1 ≤ t.val) (h2 : t.val < k),
      cycleArc D cellC gC s t = sideArc D cQ yQ s ⟨j₀ + t.val, by omega⟩ := by
    intro t h1 h2
    rw [hcellC, hgC, pathBigon_cycleArc t h1 h2 s, hfv _ h2.le, hgfv _ h2.le,
      hgfv (t.val - 1) (by omega)]
    have e : (⟨j₀ + (t.val - 1) + 1, by omega⟩ : Fin (MQ + 1)) =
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
    · rw [show d t = gC t from dite_eq_right h]
      exact hC.mem t
  have hbad : ∀ t, ∀ x ∈ cycleArc D cellC gC s t, isT S (D.label x).1 = true →
      (1 ≤ t.val ∧ t.val < k) ∧ x = d t := by
    intro t x hx hxt
    obtain ⟨m1, m2, m3⟩ := hC.mem_cycleArc hx
    by_cases ht : 1 ≤ t.val ∧ t.val < k
    · refine ⟨ht, ?_⟩
      rw [hcycQ t ht.1 ht.2] at hx
      rw [hd_good t ht]
      exact OneOf.eq_of_mem (hP.qBand_oneOf_t hQ s _) hx (hdQ _).1 hxt (hdQ _).2
    · exfalso
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht0
      · obtain rfl : t = ⟨0, hK0⟩ := Fin.ext ht0
        have hx' := hsub0 hx
        have := OneOf.eq_of_mem (hP.qBand_oneOf_t hQ s _) hx' hA0 hxt hu0t
        exact m2 (this.trans hin0.symm)
      · by_cases htk : t.val = k
        · obtain rfl : t = ⟨k, hkK⟩ := Fin.ext htk
          have hx' := hsubk hx
          have := OneOf.eq_of_mem (hP.qBand_oneOf_t hQ s _) hx' hAk hxt hukt
          exact m3 (this.trans hgk.symm)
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
  obtain ⟨b, hbg, hb⟩ := exists_chordS hP hC hs hbad (hd_mem _ h1good) (hd_t _ h1good)
  -- a chord of least length
  let G : ℕ → Prop := fun L => ∃ a : Fin (k + n + 1), 1 ≤ a.val ∧ a.val + L < k ∧
    IsChordS hC s d a ((finRotate (k + n + 1) ^ L) a)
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
      have hrule := hch.rule hP
      have hsign := hch.sign
      rw [hd_good a hga, hd_good _ hgb] at hrule hsign
      exact hP.not_adjacent_q_succ hD hQ (i := ⟨j₀ + a.val, by omega⟩)
        (j := ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩)
        (by show j₀ + ((finRotate (k + n + 1) ^ 1) a).val = j₀ + a.val + 1; omega)
        (hdQ _).1 (hdQ _).2 (hdQ _).1 (hdQ _).2 hrule hsign
  · have hv1 : ((finRotate (k + n + 1) ^ 1) a).val = a.val + 1 :=
      finRotate_pow_val_of_lt a (by omega)
    have hg1 : 1 ≤ ((finRotate (k + n + 1) ^ 1) a).val ∧
        ((finRotate (k + n + 1) ^ 1) a).val < k := by
      rw [hv1]
      omega
    obtain ⟨e, -, hce⟩ := exists_chordS hP hC hs hbad (hd_mem _ hg1) (hd_t _ hg1)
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
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordS.inside hC hdall (by omega : 1 ≤ L) (by omega) hq hch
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

/-- **A θ-band and a q-band cross at most once** (W25 Lemma 8.3(a), W20 Lemma 8.1(1)): in a
dipole-free diagram over a presentation with `IsSPres S P`, a θ-band running from the contour to
the contour and any q-band (which may end on a hub or a disk) have at most one common cell. -/
theorem IsSPres.tBand_qBand_cross_at_most_once' (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' := by
  by_contra hne
  have hjne : j ≠ j' := by
    rintro rfl
    exact hne (hT.injective (h.trans h'.symm))
  classical
  -- two crossings of the q-band with `T`, consecutive along the q-band
  let Sx : ℕ → Prop := fun n => ∃ b, ∃ (hb : b + n + 1 < m₂),
    (∃ q, cell₂ ⟨b, by omega⟩ = cT q) ∧ ∃ q, cell₂ ⟨b + n + 1, hb⟩ = cT q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · exact ⟨j'.val - j.val - 1, j.val, by omega, ⟨_, h.symm⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j.val + (j'.val - j.val - 1) + 1 = j'.val; omega))).trans h'.symm⟩⟩
    · exact ⟨j.val - j'.val - 1, j'.val, by omega, ⟨_, h'.symm⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j'.val + (j.val - j'.val - 1) + 1 = j.val; omega))).trans h.symm⟩⟩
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
    have := congrArg Fin.val (hB₂.injective hqa)
    simp only at this
    omega
  have hqa' := qa.isLt
  have hqb' := qb.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqne) with hlt | hlt
  · exact hP.no_crossBigonQ hD hT hT0 hTl (q₀ := qa.val)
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
    exact hP.no_crossBigonQ hD hT.reverse hR0 hRl
      (q₀ := M - (qa.val + 1)) (n := qa.val - qb.val - 1) (by omega) hB₂ (j₀ := b) (k := n + 1)
      (by omega) hb
      (hqa.trans (congrArg cT (Fin.ext (by show qa.val = M - (M - (qa.val + 1) + 1); omega))))
      (hqb.trans (congrArg cT (Fin.ext
        (by show qb.val = M - (M - (qa.val + 1) + (qa.val - qb.val - 1) + 1 + 1); omega))))
      (fun t h0 h1 q => hmin t h0 h1 q.rev)

end SDiagram

section DiskPres

namespace SDiagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : RecSMachine Q Y R} [DecidableEq Y]
  {Ω : Set (FreeGroup Y)} {Dw : Set (SMachineEmulation.Word Q Y)} {w : Word S.Gen}

/-- **Lemma 8.3(a) of W25** (W20 Lemma 8.1(1)) over the disk presentation of `G_Ω(S)`, for θ-bands
running from the contour to the contour and arbitrary q-bands: such a θ-band and a q-band have at
most one common cell. -/
theorem tBand_qBand_cross_at_most_once_gΩDisk' {D : Diagram (gΩDiskPres S Ω Dw) w}
    (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gΩDiskPres S Ω Dw).tBand_qBand_cross_at_most_once' hD hT hT0 hTl hB₂ h h'

/-- **Lemma 8.3(a) of W25** (W20 Lemma 8.1(1)) over the disk presentation of `G(S)`, for θ-bands
running from the contour to the contour and arbitrary q-bands. -/
theorem tBand_qBand_cross_at_most_once_gDisk' {D : Diagram (gDiskPres S Dw) w}
    (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' :=
  (isSPres_gDiskPres S Dw).tBand_qBand_cross_at_most_once' hD hT hT0 hTl hB₂ h h'

end SDiagram

end DiskPres

end

end BurnsideDehn
