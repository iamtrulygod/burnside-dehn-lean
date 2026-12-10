/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliOmega

/-!
# Crossings of bands over `M_Ω(S)`, `G_Ω(S)` and the disk presentations

W25 (Wagner, arXiv:2509.17841) Lemma 8.3(a),(b) and Lemma 8.4, W20 (Wagner, arXiv:2010.05381)
Lemma 8.1(1),(2) and Lemma 8.2, after Ol'shanskii (On subgroup distortion in finitely presented
groups, 1997, Lemma 6.1): for dipole-free diagrams over a presentation with `IsSPres S P`.

The arguments are those of `AnnuliCross` and `AnnuliA` (consecutive crossings, a cycle of cells,
chords), with the chords found by `exists_chordS`, which needs no hypothesis on θ-annuli.

## Main results

* `IsSPres.tBand_qBand_cross_at_most_once`: a θ-band and a q-band running from the contour to the
  contour have at most one common cell.
* `tBand_qBand_cross_at_most_once_mΩ`, `no_crossAnnulus_mΩ`: over `M_Ω(S)` every q-band extends to
  one running from the contour to the contour, so a θ-band and a q-band have at most one common
  cell, and there are no `(θ, q)`-annuli (without the papers' condition on the corner cells).
* `IsSPres.tBand_aBand_cross_at_most_once`: a θ-band running from the contour to the contour and an
  a-band have at most one common cell; `tBand_aBand_cross_at_most_once_mΩ` over `M_Ω(S)`.
* `IsSPres.no_aBand_two_ends` (W25 Lemma 8.4, W20 Lemma 8.2): no a-band of positive length starts
  and ends on the same cell without θ-edges, e.g. an a-cell.

## Differences from the papers

Over `M_Ω(S)` there can be θ-annuli, so a θ-band need not extend to one running from the contour
to the contour. The `(θ, a)` statements are proved for θ-bands that do (the papers state no
`(θ, a)`-annuli with a condition on the corner cells, which is not formalized here), and the
`(θ, q)` statements over the disk presentations for q-bands running from the contour to the contour
(a q-band can end on a hub or a disk there).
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

/-- `IsSPres.not_adjacent_q` for consecutive cells of the band. -/
theorem IsSPres.not_adjacent_q_succ (hP : IsSPres S P) (hD : D.DipoleFree) {m : ℕ}
    {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart} (hB : IsQBand D m cell y) {s : Bool}
    {i j : Fin m} (hij : j.val = i.val + 1) {d₀ d₁ : D.Dart}
    (h₀ : d₀ ∈ sideArc D cell y s i) (ht₀ : isT S (D.label d₀).1 = true)
    (h₁ : d₁ ∈ sideArc D cell y s j) (ht₁ : isT S (D.label d₁).1 = true)
    (hrule : ruleOf S (D.label d₀).1 = ruleOf S (D.label d₁).1)
    (hsign : (D.label d₀).2 ≠ (D.label d₁).2) : False := by
  have hxb : D.pairing.edge (y i.succ) ∈ D.cellDarts (cell j) := by
    have h := (hB.step j).mem
    have e : j.castSucc = i.succ := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    rwa [e] at h
  exact hP.not_adjacent_q hD hB (fun h => by subst h; omega) hxb h₀ ht₀ h₁ ht₁ hrule hsign

/-- The cells of a band from position `j₀` on, indexed by natural numbers. -/
def bandCellFrom' {M : ℕ} (cQ : Fin M → D.Cell) (hM : 0 < M) (j₀ i : ℕ) : D.Cell :=
  cQ ⟨min (j₀ + i) (M - 1), by omega⟩

/-- The darts of a band leaving the cells `bandCellFrom'`. -/
def bandDartFrom' {M : ℕ} (yQ : Fin (M + 1) → D.Dart) (j₀ i : ℕ) : D.Dart :=
  yQ ⟨min (j₀ + i + 1) M, by omega⟩

omit [DecidableEq Y] in
lemma bandCellFrom'_eq {M : ℕ} (cQ : Fin M → D.Cell) (hM : 0 < M) {j₀ i : ℕ} (h : j₀ + i < M) :
    bandCellFrom' cQ hM j₀ i = cQ ⟨j₀ + i, h⟩ :=
  congrArg cQ (Fin.ext (by show min (j₀ + i) (M - 1) = j₀ + i; omega))

omit [DecidableEq Y] in
lemma bandDartFrom'_eq {M : ℕ} (yQ : Fin (M + 1) → D.Dart) {j₀ i : ℕ} (h : j₀ + i + 1 ≤ M) :
    bandDartFrom' yQ j₀ i = yQ ⟨j₀ + i + 1, by omega⟩ :=
  congrArg yQ (Fin.ext (by show min (j₀ + i + 1) M = j₀ + i + 1; omega))

/-- **No `(θ, q)`-bigons.** In a dipole-free diagram over a presentation with `IsSPres S P`, let
`Q` be a q-band running from the contour to the contour, and `T` a θ-band from the cell `Q j₀`
to the cell `Q (j₀ + k)`, `k ≥ 1`, none of whose other cells is a cell of `Q`. This is
impossible. -/
theorem IsSPres.no_crossBigon (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cQ : Fin M → D.Cell} {yQ : Fin (M + 1) → D.Dart} (hQ : IsQBand D M cQ yQ)
    (hQ0 : yQ 0 ∈ D.outside) (hQl : D.pairing.edge (yQ (Fin.last M)) ∈ D.outside)
    {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < M)
    {n : ℕ} {cT : Fin (n + 2) → D.Cell} {yT : Fin (n + 3) → D.Dart} (hT : IsTBand D (n + 2) cT yT)
    (hT0 : cT 0 = cQ ⟨j₀, by omega⟩) (hTl : cT (Fin.last _) = cQ ⟨j₀ + k, hjk⟩)
    (hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ q, cT ⟨p, hp⟩ ≠ cQ q) : False := by
  have hM : 0 < M := by omega
  -- the path of cells `Q j₀, …, Q (j₀ + k)`
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom' cQ hM j₀ i = cQ ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom'_eq cQ hM (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom' yQ j₀ i = yQ ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom'_eq yQ (by omega)
  have hmem : ∀ i < k, bandDartFrom' yQ j₀ i ∈ D.cellDarts (bandCellFrom' cQ hM j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom' yQ j₀ i) ∈ D.cellDarts (bandCellFrom' cQ hM j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hQ.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom' cQ hM j₀ i = bandCellFrom' cQ hM j₀ j →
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
  have hT0' : cT 0 = bandCellFrom' cQ hM j₀ 0 := by
    rw [hfv 0 (by omega)]
    exact hT0
  have hTl' : cT (Fin.last _) = bandCellFrom' cQ hM j₀ k := by
    rw [hfv k le_rfl]
    exact hTl
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cT ⟨p, hp⟩ ≠ bandCellFrom' cQ hM j₀ j := by
    intro p hp h1 h2 j hj
    rw [hfv j hj]
    exact hmid p hp h1 h2 _
  have hC := pathBigon_isCellCycle (Z := tLetters S) hk hmem hmem' hinj hne hgZ hT hT0' hTl' hmid'
  set cellC := pathBigonCell D (bandCellFrom' cQ hM j₀) k cT with hcellC
  set gC := pathBigonDart D (bandDartFrom' yQ j₀) k yT with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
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
    exact (hP.rule_eq hT _).trans (hP.rule_eq hT _).symm
  have hTsign : (D.label (yT ⟨1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨n + 1, by omega⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨1, by omega⟩, hT.sign_eq ⟨n + 1, by omega⟩]
    cases (D.label (yT 0)).2 <;> simp
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `Q`
    obtain rfl : k = 1 := by omega
    exact hP.not_adjacent_q_succ hD hQ (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩) rfl hA0 hu0t hAk
      hukt hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin M, ∃ z, z ∈ sideArc D cQ yQ s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (hP.qBand_oneOf_t hQ s i)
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
  obtain ⟨b, hbg, hb⟩ := exists_chordS hP hC hs hbad (hd_mem _ h1good) (hd_t _ h1good)
  have hb1 : b.val ≠ 1 := fun h => hb.ne (Fin.ext h.symm)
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
theorem IsSPres.no_crossBigon' (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cQ : Fin M → D.Cell} {yQ : Fin (M + 1) → D.Dart} (hQ : IsQBand D M cQ yQ)
    (hQ0 : yQ 0 ∈ D.outside) (hQl : D.pairing.edge (yQ (Fin.last M)) ∈ D.outside)
    {q₀ q₁ : Fin M} (hlt : q₀.val < q₁.val)
    {n : ℕ} {cT : Fin (n + 2) → D.Cell} {yT : Fin (n + 3) → D.Dart} (hT : IsTBand D (n + 2) cT yT)
    (hT0 : cT 0 = cQ q₀) (hTl : cT (Fin.last _) = cQ q₁)
    (hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ q, cT ⟨p, hp⟩ ≠ cQ q) : False := by
  have h1 := q₁.isLt
  exact hP.no_crossBigon hD hQ hQ0 hQl (j₀ := q₀.val) (k := q₁.val - q₀.val)
    (by omega) (by omega) hT (hT0.trans (congrArg cQ (Fin.ext rfl)))
    (hTl.trans (congrArg cQ (Fin.ext (by show q₁.val = q₀.val + (q₁.val - q₀.val); omega)))) hmid


omit [DecidableEq Y] in
/-- Each side of a θ-band at a `(θ, a)`-cell is a single dart. -/
lemma IsTBand.eq_of_mem_sideArc' {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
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

/-- **No `(θ, a)`-bigons.** In a dipole-free diagram over a presentation with `IsSPres S P`, let
`T` be a θ-band running from the contour to the contour and `A` an a-band whose cells `A j₀` and
`A (j₀ + k)`, `k ≥ 1`, are the cells `T q₀` and `T (q₀ + n + 1)`, no cell `A (j₀ + i)`, `0 < i < k`,
being a cell of `T`. This is impossible. -/
theorem IsSPres.no_crossBigonA (hP : IsSPres S P) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {q₀ n : ℕ} (hqM : q₀ + n + 1 < M)
    {a : Y} {MA : ℕ} {cA : Fin MA → D.Cell} {yA : Fin (MA + 1) → D.Dart}
    (hA : IsABand D a MA cA yA) {j₀ k : ℕ} (hk : 1 ≤ k) (hjk : j₀ + k < MA)
    (hA0 : cA ⟨j₀, by omega⟩ = cT ⟨q₀, by omega⟩) (hAl : cA ⟨j₀ + k, hjk⟩ = cT ⟨q₀ + n + 1, hqM⟩)
    (hmid : ∀ i (_ : 0 < i) (_ : i < k) q, cA ⟨j₀ + i, by omega⟩ ≠ cT q) : False := by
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
  have hfv : ∀ i (hi : i ≤ k), bandCellFrom' cA hMA j₀ i = cA ⟨j₀ + i, by omega⟩ :=
    fun i hi => bandCellFrom'_eq cA hMA (by omega)
  have hgfv : ∀ i (hi : i ≤ k), bandDartFrom' yA j₀ i = yA ⟨j₀ + i + 1, by omega⟩ :=
    fun i hi => bandDartFrom'_eq yA (by omega)
  have hmem : ∀ i < k, bandDartFrom' yA j₀ i ∈ D.cellDarts (bandCellFrom' cA hMA j₀ i) := by
    intro i hi
    rw [hfv i hi.le, hgfv i hi.le]
    exact (hA.1.step ⟨j₀ + i, by omega⟩).mem'
  have hmem' : ∀ i < k,
      D.pairing.edge (bandDartFrom' yA j₀ i) ∈ D.cellDarts (bandCellFrom' cA hMA j₀ (i + 1)) := by
    intro i hi
    rw [hfv (i + 1) hi, hgfv i hi.le]
    exact (hA.1.step ⟨j₀ + (i + 1), by omega⟩).mem
  have hinj : ∀ i j, i ≤ k → j ≤ k → bandCellFrom' cA hMA j₀ i = bandCellFrom' cA hMA j₀ j →
      i = j := by
    intro i j hi hj h
    rw [hfv i hi, hfv j hj] at h
    have := congrArg Fin.val (hA.1.injective h)
    simp only at this
    omega
  have hne : ∀ i j, i < k → j < k →
      D.pairing.edge (bandDartFrom' yA j₀ i) ≠ bandDartFrom' yA j₀ j := by
    intro i j hi hj
    rw [hgfv i hi.le, hgfv j hj.le]
    exact hA.1.edge_ne _ _
  have hgZ : ∀ i < k, ¬ D.IsZDart (tLetters S) (bandDartFrom' yA j₀ i) := by
    intro i hi
    rw [hgfv i hi.le]
    exact not_isZDart_a_t (hA.1.isZ _)
  have hS0 : cS 0 = bandCellFrom' cA hMA j₀ 0 := by
    rw [hfv 0 (by omega), show (0 : Fin (n + 2)) = ⟨0, by omega⟩ from Fin.ext (by simp), hcS]
    exact hA0.symm
  have hSl : cS (Fin.last _) = bandCellFrom' cA hMA j₀ k := by
    rw [hfv k le_rfl]
    have e : cT ⟨q₀ + (n + 1), by omega⟩ = cT ⟨q₀ + n + 1, hqM⟩ := rfl
    exact (hcS (n + 1) (by omega)).trans (e.trans hAl.symm)
  have hmid' : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, j ≤ k →
      cS ⟨p, hp⟩ ≠ bandCellFrom' cA hMA j₀ j := by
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
  set cellC := pathBigonCell D (bandCellFrom' cA hMA j₀) k cS with hcellC
  set gC := pathBigonDart D (bandDartFrom' yA j₀) k yS with hgC
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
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
      exact m3 ((IsTBand.eq_of_mem_sideArc' hT hTA0 (s := !s) (h2 hx) h1).trans hg0.symm)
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
      exact m2 ((IsTBand.eq_of_mem_sideArc' hT hTAk (s := !s) (h2 hx) h1).trans hink.symm)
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
    exact (hP.rule_eq hT _).trans (hP.rule_eq hT _).symm
  have hTsign : (D.label (yT ⟨q₀ + 1, by omega⟩)).2 ≠
      (D.label (D.pairing.edge (yT ⟨q₀ + n + 1, Nat.lt_succ_of_lt hqM⟩))).2 := by
    rw [sign_edge, hT.sign_eq ⟨q₀ + 1, by omega⟩, hT.sign_eq ⟨q₀ + n + 1, _⟩]
    cases (D.label (yT 0)).2 <;> simp
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the band `T` joins two neighbouring cells of `A`
    obtain rfl : k = 1 := by omega
    exact not_adjacent_a' hD hA (i := ⟨j₀, by omega⟩) (j := ⟨j₀ + 1, hjk⟩)
      (fun h => absurd (congrArg Fin.val h) (by show j₀ ≠ j₀ + 1; omega))
      (hA.1.step ⟨j₀ + 1, hjk⟩).mem hA0side (hT.isZ _) hAkside (isZDart_edge.mpr (hT.isZ _))
      hTrule hTsign
  -- `k ≥ 2`: chords
  have hex : ∀ i : Fin MA, ∃ z, z ∈ sideArc D cA yA s i ∧ isT S (D.label z).1 = true :=
    fun i => OneOf.exists_mem (IsABand.oneOf_t' hA s i)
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
      exact OneOf.eq_of_mem (IsABand.oneOf_t' hA s _) hx (hdA _).1 hxt (hdA _).2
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
    · -- two neighbouring cells of `A` joined by a chord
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
      have hx : D.pairing.edge (yA (Fin.succ ⟨j₀ + a.val, by omega⟩)) ∈
          D.cellDarts (cA ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩) := by
        have h := (hA.1.step ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩).mem
        have e : (Fin.castSucc ⟨j₀ + ((finRotate (k + n + 1) ^ 1) a).val, by omega⟩ :
            Fin (MA + 1)) = Fin.succ ⟨j₀ + a.val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        rwa [e] at h
      exact not_adjacent_a' hD hA (fun h => absurd (congrArg Fin.val h)
        (by show j₀ + a.val ≠ j₀ + ((finRotate (k + n + 1) ^ 1) a).val; omega)) hx
        (hdA _).1 (hdA _).2 (hdA _).1 (hdA _).2 hrule hsign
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
      exact not_isZDart_a_t (hA.1.isZ _)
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


/-! ### Bands cross at most once -/

/-- **A θ-band and a q-band cross at most once** (W25 Lemma 8.3(a), W20 Lemma 8.1(1)): in a
dipole-free diagram over a presentation with `IsSPres S P`, a θ-band and a q-band running from the
contour to the contour have at most one common cell. -/
theorem IsSPres.tBand_qBand_cross_at_most_once (hP : IsSPres S P) (hD : D.DipoleFree)
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart} (hB₁ : IsTBand D m₁ cell₁ y₁)
    {M : ℕ} {cQ : Fin M → D.Cell} {yQ : Fin (M + 1) → D.Dart} (hQ : IsQBand D M cQ yQ)
    (hQ0 : yQ 0 ∈ D.outside) (hQl : D.pairing.edge (yQ (Fin.last M)) ∈ D.outside)
    {i i' : Fin m₁} {j j' : Fin M} (h : cell₁ i = cQ j) (h' : cell₁ i' = cQ j') : i = i' := by
  classical
  by_contra hne
  -- two crossings of the θ-band with `Q`, consecutive along the θ-band
  let Sx : ℕ → Prop := fun n => ∃ a, ∃ (ha : a + n + 1 < m₁),
    (∃ q, cell₁ ⟨a, by omega⟩ = cQ q) ∧ ∃ q, cell₁ ⟨a + n + 1, ha⟩ = cQ q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i'.val - i.val - 1, i.val, by omega, ⟨_, h⟩,
        ⟨_, (congrArg cell₁
          (Fin.ext (by show i.val + (i'.val - i.val - 1) + 1 = i'.val; omega))).trans h'⟩⟩
    · exact ⟨i.val - i'.val - 1, i'.val, by omega, ⟨_, h'⟩,
        ⟨_, (congrArg cell₁
          (Fin.ext (by show i'.val + (i.val - i'.val - 1) + 1 = i.val; omega))).trans h⟩⟩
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
  · exact hP.no_crossBigon' hD hQ hQ0 hQl hlt hseg (hs0.trans hja)
      (hsl.trans hjb) (fun p hp h1 h2 q => hmin p h1 (by omega) (by omega) q)
  · have hT0 : cell₁ ⟨a + ((Fin.rev (0 : Fin (n + 1 + 1)) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
        cQ jb := by
      rw [← hjb]
      exact congrArg cell₁ (Fin.ext (by show a + (n + 1 + 1 - (0 + 1)) = a + n + 1; omega))
    have hTl : cell₁ ⟨a + ((Fin.rev (Fin.last (n + 1)) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
        cQ ja := by
      rw [← hja]
      exact congrArg cell₁ (Fin.ext (by show a + (n + 1 + 1 - (n + 1 + 1)) = a; omega))
    exact hP.no_crossBigon' hD hQ hQ0 hQl hlt hseg.reverse hT0 hTl
      (fun p hp h1 h2 q hq => hmin (n + 1 - p) (by omega) (by omega) (by omega) q
        ((congrArg cell₁
          (Fin.ext (by show a + (n + 1 - p) = a + (n + 1 + 1 - (p + 1)); omega))).trans hq))

/-- **A θ-band and a q-band cross at most once over `M_Ω(S)`** (W25 Lemma 7.1 and Lemma 8.3(a), W20
Lemma 6.1 and Lemma 8.1(1)): in a dipole-free diagram over `M_Ω(S)`, a θ-band and a q-band have at
most one common cell. -/
theorem tBand_qBand_cross_at_most_once_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w}
    (hD : D.DipoleFree) {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : IsTBand D m₁ cell₁ y₁) (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' := by
  obtain ⟨M, cQ, yQ, i₀, hle, hQ, hQ0, hQl, hcells⟩ :=
    hB₂.exists_extension (forall_isBandCell_q (mΩRels_subset Ω)) (no_qAnnulus_mΩ hD)
  exact (isSPres_mΩPres Ω).tBand_qBand_cross_at_most_once hD hB₁ hQ hQ0 hQl
    (h.trans (hcells j)) (h'.trans (hcells j'))

/-- **No `(θ, q)`-annuli over `M_Ω(S)`** (W25 Lemma 8.3(a), W20 Lemma 8.1(1)): a dipole-free diagram
over `M_Ω(S)` contains no θ-band segment and q-band segment, each of at least two cells, having
exactly their first and last cells in common. No condition on the corner cells is needed. -/
theorem no_crossAnnulus_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w}
    (hD : D.DipoleFree) (m₁ : ℕ) (cell₁ : Fin (m₁ + 2) → D.Cell)
    (y₁ : Fin (m₁ + 3) → D.Dart) (m₂ : ℕ) (cell₂ : Fin (m₂ + 2) → D.Cell)
    (y₂ : Fin (m₂ + 3) → D.Dart) :
    ¬ D.IsCrossAnnulus (tLetters S) (qLetters S) m₁ cell₁ y₁ m₂ cell₂ y₂ := by
  rintro ⟨hB₁, hB₂, hends, -⟩
  have hne : (0 : Fin (m₁ + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rcases hends with ⟨h0, hl⟩ | ⟨h0, hl⟩
  · exact hne (tBand_qBand_cross_at_most_once_mΩ hD hB₁ hB₂ h0 hl)
  · exact hne (tBand_qBand_cross_at_most_once_mΩ hD hB₁ hB₂ h0 hl)

/-- **A θ-band and an a-band cross at most once** (W25 Lemma 8.3(b), W20 Lemma 8.1(2)): in a
dipole-free diagram over a presentation with `IsSPres S P`, a θ-band running from the contour to the
contour and an a-band have at most one common cell. -/
theorem IsSPres.tBand_aBand_cross_at_most_once (hP : IsSPres S P) (hD : D.DipoleFree) {a : Y}
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin M} {j j' : Fin m₂} (h : cT i = cell₂ j) (h' : cT i' = cell₂ j') : i = i' := by
  by_contra hne
  have hjne : j ≠ j' := by
    rintro rfl
    exact hne (hT.injective (h.trans h'.symm))
  classical
  -- two crossings of the a-band with `T`, consecutive along the a-band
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
    have := congrArg Fin.val (hB₂.1.injective hqa)
    simp only at this
    omega
  have hqa' := qa.isLt
  have hqb' := qb.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqne) with hlt | hlt
  · exact hP.no_crossBigonA hD hT hT0 hTl (q₀ := qa.val)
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
    exact hP.no_crossBigonA hD hT.reverse hR0 hRl
      (q₀ := M - (qa.val + 1)) (n := qa.val - qb.val - 1) (by omega) hB₂ (j₀ := b) (k := n + 1)
      (by omega) hb
      (hqa.trans (congrArg cT (Fin.ext (by show qa.val = M - (M - (qa.val + 1) + 1); omega))))
      (hqb.trans (congrArg cT (Fin.ext
        (by show qb.val = M - (M - (qa.val + 1) + (qa.val - qb.val - 1) + 1 + 1); omega))))
      (fun t h0 h1 q => hmin t h0 h1 q.rev)

/-- **A θ-band and an a-band cross at most once over `M_Ω(S)`** (W25 Lemma 8.3(b), W20
Lemma 8.1(2)): in a dipole-free diagram over `M_Ω(S)`, a segment of a θ-band running from the
contour to the contour and an a-band have at most one common cell. -/
theorem tBand_aBand_cross_at_most_once_mΩ {Ω : Set (FreeGroup Y)} {D : Diagram (mΩPres S Ω) w}
    (hD : D.DipoleFree) {a : Y} {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell}
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart} (hT : IsTBand D M cT yT)
    (hT0 : yT 0 ∈ D.outside) (hTl : D.pairing.edge (yT (Fin.last M)) ∈ D.outside)
    {i₀ : ℕ} (hi₀ : i₀ + m₁ ≤ M) (hcells : ∀ p : Fin m₁, cell₁ p = cT ⟨i₀ + p, by omega⟩)
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart} (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' := by
  have := (isSPres_mΩPres Ω).tBand_aBand_cross_at_most_once hD hT hT0 hTl hB₂
    ((hcells i).symm.trans h) ((hcells i').symm.trans h')
  exact Fin.ext (by have := congrArg Fin.val this; simp only at this; omega)

/-! ### An a-band does not end twice on an a-cell -/

/-- **No a-band has two ends on an a-cell** (W25 Lemma 8.4, W20 Lemma 8.2): in a dipole-free diagram
over a presentation with `IsSPres S P`, no a-band of positive length starts and ends on the same
cell `π` without θ-edges (for instance an a-cell, `no_aBand_two_ends_aCell`). The cell `π` and the
band form a cycle of cells; the θ-bands from the inner sides of the cells of the band are chords
of it, and a chord of least length joins two neighbouring cells of the band. -/
theorem IsSPres.no_aBand_two_ends (hP : IsSPres S P) (hD : D.DipoleFree) {π : D.Cell}
    (hπ : NoneOf (isT S) (D.relator π)) {a : Y} {n : ℕ} {cB : Fin n → D.Cell}
    {yB : Fin (n + 1) → D.Dart} (hB : IsABand D a n cB yB) (hn : 0 < n)
    (h0 : yB 0 ∈ D.cellDarts π) (hl : D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π) :
    False := by
  -- the cycle of cells `π, B 0, …, B (n - 1)`
  obtain ⟨cellC, hc0, hcs⟩ : ∃ cellC : Fin (n + 1) → D.Cell, cellC 0 = π ∧
      ∀ j, cellC j.succ = cB j :=
    ⟨Fin.cons (α := fun _ => D.Cell) π cB, Fin.cons_zero _ _, Fin.cons_succ _ _⟩
  have hπB : ∀ j, cB j ≠ π := by
    intro j hj
    obtain ⟨z, hz, hzt⟩ := OneOf.exists_mem (IsABand.oneOf_t' hB false j)
    have hzm := (hB.1.mem_sideArc hz).1
    rw [hj] at hzm
    exact not_isZDart_of_noneOf hπ hzm hzt
  have hrot : ∀ j : Fin n, finRotate (n + 1) j.castSucc = j.succ := fun j => by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]
    simp
  have hinj : Function.Injective cellC := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [hc0, hcs] at hij
        exact absurd hij.symm (hπB j)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [hc0, hcs] at hij
        exact absurd hij (hπB i)
      | succ j =>
        rw [hcs, hcs] at hij
        rw [hB.1.injective hij]
  have hC : D.IsCellCycle (n + 1) cellC yB := by
    refine ⟨by omega, fun i => ?_, fun i => ?_, hinj, fun i j => hB.1.edge_ne i j⟩
    · induction i using Fin.cases with
      | zero => rw [hc0]; exact h0
      | succ j => rw [hcs]; exact (hB.1.step j).mem'
    · induction i using Fin.lastCases with
      | last => rw [finRotate_last, hc0]; exact hl
      | cast j => rw [hrot j, hcs]; exact (hB.1.step j).mem
  have hcyc : ∀ (j : Fin n) (s : Bool), cycleArc D cellC yB s j.succ = sideArc D cB yB s j := by
    intro j s
    have hsymm : (finRotate (n + 1)).symm j.succ = j.castSucc := by
      rw [Equiv.symm_apply_eq, hrot]
    have hin : inDart D yB j.succ = D.pairing.edge (yB j.castSucc) := by
      unfold inDart
      rw [hsymm]
    cases s <;> simp only [cycleArc_false, cycleArc_true, sideArc_false, sideArc_true, hin, hcs]
  obtain ⟨s, hs⟩ := hC.exists_innerSide'
  have hex : ∀ j : Fin n, ∃ z, z ∈ sideArc D cB yB s j ∧ isT S (D.label z).1 = true :=
    fun j => OneOf.exists_mem (IsABand.oneOf_t' hB s j)
  choose dB hdB using hex
  obtain ⟨d, hd0, hds⟩ : ∃ d : Fin (n + 1) → D.Dart, d 0 = yB 0 ∧ ∀ j, d j.succ = dB j :=
    ⟨Fin.cons (α := fun _ => D.Dart) (yB 0) dB, Fin.cons_zero _ _, Fin.cons_succ _ _⟩
  have hdall : ∀ t, d t ∈ D.cellDarts (cellC t) := by
    intro t
    induction t using Fin.cases with
    | zero => rw [hd0, hc0]; exact h0
    | succ j => rw [hds, hcs]; exact (hB.1.mem_sideArc (hdB j).1).1
  have hd_mem : ∀ t : Fin (n + 1), 1 ≤ t.val →
      d t ∈ cycleArc D cellC yB s t ∧ isT S (D.label (d t)).1 = true := by
    intro t
    induction t using Fin.cases with
    | zero => intro h; simp at h
    | succ j =>
      intro _
      rw [hds, hcyc]
      exact hdB j
  have hbad : ∀ t, ∀ x ∈ cycleArc D cellC yB s t, isT S (D.label x).1 = true →
      1 ≤ t.val ∧ x = d t := by
    intro t
    induction t using Fin.cases with
    | zero =>
      intro x hx hxt
      exfalso
      have hxm := (hC.mem_cycleArc hx).1
      rw [hc0] at hxm
      exact not_isZDart_of_noneOf hπ hxm hxt
    | succ j =>
      intro x hx hxt
      rw [hcyc] at hx
      refine ⟨by simp, ?_⟩
      rw [hds]
      exact OneOf.eq_of_mem (IsABand.oneOf_t' hB s j) hx (hdB j).1 hxt (hdB j).2
  -- a chord from the cell `1`
  have h1 : 1 < n + 1 := by omega
  obtain ⟨b, hbg, hb⟩ := exists_chordS hP hC hs hbad (hd_mem ⟨1, h1⟩ le_rfl).1
    (hd_mem ⟨1, h1⟩ le_rfl).2
  have hb1 : b.val ≠ 1 := fun h => hb.ne (Fin.ext h.symm)
  -- a chord of least length
  let G : ℕ → Prop := fun L => ∃ a : Fin (n + 1), 1 ≤ a.val ∧ a.val + L < n + 1 ∧
    IsChordS hC s d a ((finRotate (n + 1) ^ L) a)
  have hG : ∃ L, G L := by
    have hbl := b.isLt
    refine ⟨b.val - 1, ⟨1, h1⟩, le_rfl, by show 1 + (b.val - 1) < n + 1; omega, ?_⟩
    have e : (finRotate (n + 1) ^ (b.val - 1)) ⟨1, h1⟩ = b := by
      apply Fin.ext
      rw [finRotate_pow_val_of_lt _ (by show 1 + (b.val - 1) < n + 1; omega)]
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
    · -- two neighbouring cells of the band joined by a chord
      have hv : ((finRotate (n + 1) ^ 1) a).val = a.val + 1 := finRotate_pow_val_of_lt a (by omega)
      obtain ⟨i, rfl⟩ : ∃ i : Fin n, a = i.succ :=
        ⟨⟨a.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin n, (finRotate (n + 1) ^ 1) i.succ = j.succ :=
        ⟨⟨i.val + 1, by simp at haL; omega⟩, Fin.ext (by rw [hv]; simp)⟩
      have hjv : j.val = i.val + 1 := by
        have := congrArg Fin.val hj
        rw [hv] at this
        simp at this
        omega
      have hrule := hch.rule hP
      have hsign := hch.sign
      rw [hj, hds, hds] at hrule hsign
      have hx : D.pairing.edge (yB i.succ) ∈ D.cellDarts (cB j) := by
        have e : j.castSucc = i.succ := Fin.ext (by simp; omega)
        rw [← e]
        exact (hB.1.step j).mem
      exact not_adjacent_a' hD hB (fun h => by subst h; omega) hx (hdB i).1 (hdB i).2
        (hdB j).1 (hdB j).2 hrule hsign
  · have hv1 : ((finRotate (n + 1) ^ 1) a).val = a.val + 1 := finRotate_pow_val_of_lt a (by omega)
    have hg1 : 1 ≤ ((finRotate (n + 1) ^ 1) a).val := by rw [hv1]; omega
    obtain ⟨e, -, hce⟩ := exists_chordS hP hC hs hbad (hd_mem _ hg1).1 (hd_mem _ hg1).2
    have hvL : ((finRotate (n + 1) ^ L) a).val = a.val + L := finRotate_pow_val_of_lt a (by omega)
    have hgL : 1 ≤ ((finRotate (n + 1) ^ L) a).val := by rw [hvL]; omega
    have hq : ∀ i < L, ¬ D.IsZDart (tLetters S) (yB ((finRotate (n + 1) ^ i) a)) :=
      fun i _ => not_isZDart_a_t (hB.1.isZ _)
    obtain ⟨j, hj0, hjL, rfl⟩ := IsChordS.inside hC hdall (by omega : 1 ≤ L) (by omega) hq hch
      (hd_mem _ hgL).1 (i := 1) one_pos (by omega) (hd_mem _ hg1).1 hce
    have hGj : G (j - 1) := by
      refine ⟨(finRotate (n + 1) ^ 1) a, hg1, by rw [hv1]; omega, ?_⟩
      have he : (finRotate (n + 1) ^ (j - 1)) ((finRotate (n + 1) ^ 1) a) =
          (finRotate (n + 1) ^ j) a := by
        rw [← Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega]
      rw [he]
      exact hce
    have := hLmin _ hGj
    omega

/-- **No a-band has two ends on an a-cell** (W25 Lemma 8.4, W20 Lemma 8.2), for an a-cell `π`. -/
theorem IsSPres.no_aBand_two_ends_aCell (hP : IsSPres S P) (hD : D.DipoleFree)
    {Ω : Set (FreeGroup Y)} {π : D.Cell} (hπ : IsACell (Ω := Ω) D π) {a : Y} {n : ℕ}
    {cB : Fin n → D.Cell} {yB : Fin (n + 1) → D.Dart} (hB : IsABand D a n cB yB) (hn : 0 < n)
    (h0 : yB 0 ∈ D.cellDarts π) (hl : D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π) :
    False := by
  obtain ⟨x, -, hx⟩ := hπ
  exact hP.no_aBand_two_ends hD (by rw [hx]; exact omegaWord_noneOf_t S x) hB hn h0 hl

end SDiagram

end

end BurnsideDehn
