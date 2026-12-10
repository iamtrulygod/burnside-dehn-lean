/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.ThetaAnnulusNest
import BurnsideDehn.SDiagram.CellLoop

/-!
# M-minimal diagrams have no θ-annuli

W25 (Wagner, arXiv:2509.17841) Lemma 9.1(2) = W20 (Wagner, arXiv:2010.05381) Lemma 8.3(2): an
M-minimal diagram over `M_Ω(S)` contains no θ-annulus (`SDiagram.IsMMinimal.no_tAnnulus`). The
statement is for any S-machine and any diagram (closed components allowed, no connectivity).

## The argument

Let `T` be a θ-annulus, with a side `s` free of contour darts (in a closed component both sides
qualify).

1. **An innermost θ-annulus** (`exists_innermost_tAnnulus`). If a cell inside `T` has a θ-edge, it
   lies on a θ-annulus `T'` all of whose cells are inside `T` (`exists_tAnnulus_inside_tAnnulus`).
   The side of `T'` away from `T` lies inside `T` (`Diagram.IsCellCycle.exists_side_nest`) and
   holds fewer cells (it misses the cells of `T'`). So the θ-annulus with the fewest cells inside
   has no cell with a θ-edge inside. By part (1) of the lemma all cells inside it are a-cells
   (`isACell_inside_of_innermost`).
2. **Empty inside** (`false_of_tAnnulus_empty`). The cells of `T` are (θ, a)-cells
   (`isTACell_tAnnulus`). If no cell lies inside `T`, the inner a-dart of a cell of `T` is paired
   with the inner a-dart of a cell of `T`, and the two cells cancel (as the papers say, and as for
   `M(S)` in `no_tAnnulus_of_dipoleFree`): they have the same letter, the same rule and the same
   sector, so they form a dipole unless their orientations agree, which is impossible for the
   labels.
3. **An a-cell `π` inside `T` that shares no edge with itself** contradicts (MM1)
   (`IsMMinimal.false_of_innermost`, the papers' argument).
4. **An a-cell `π` inside `T` glued to itself** along `x | edge x`
   (`IsMMinimal.false_of_selfGlued`). The papers exclude this by W20 Lemma 8.2 (W25 Lemma 8.4),
   which is false for a-bands of length `0` (`ACellSelfGlue`). Here: the loop of the dual map
   through `x` is a cycle of cells of length one; its side away from `T` lies inside `T`
   (`exists_side_nest`). A cell `c ≠ π` on that side is an a-cell inside the innermost `T`, so by
   (MM2) for a-bands of length `0` it shares no edge with `π` or with another a-cell, and it does
   not reach `T`; its darts are then paired among themselves and it is a whole component of the
   diagram (`Diagram.mem_of_components_of_closed`), while every dart on a side of the loop lies in
   the component of `π`. So the side of the loop away from `T` holds no cell but `π`, and every
   dart of `π` on that side is paired with a dart of `π`. This contradicts
   `Diagram.loop_exists_free`: since relators are cyclically reduced and the self-gluings of a cell
   do not cross (the loop separates), each side of the loop carries a dart of `π` paired with a
   dart off `π`.

## Main results

* `BurnsideDehn.SDiagram.exists_innermost_tAnnulus`: an innermost θ-annulus.
* `BurnsideDehn.SDiagram.false_of_tAnnulus_empty`: no θ-annulus over `M_Ω(S)` has an empty inside.
* `BurnsideDehn.SDiagram.IsMMinimal.false_of_selfGlued`: no a-cell inside an innermost θ-annulus is
  glued to itself.
* `BurnsideDehn.SDiagram.IsMMinimal.no_tAnnulus`: **W25 Lemma 9.1(2), W20 Lemma 8.3(2)**.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w} {Ω : Set (FreeGroup Y)}

/-- **An innermost θ-annulus** (proof of W20 Lemma 8.3(2)). Over a presentation with `IsSPres`, if
a θ-annulus has a side `s` free of contour darts, some θ-annulus has a side free of contour darts
on which no cell has a θ-edge. -/
theorem exists_innermost_tAnnulus (hP : IsSPres S P) {M : ℕ} {cT : Fin M → D.Cell}
    {yT : Fin (M + 1) → D.Dart} (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o)) :
    ∃ (N : ℕ) (cA : Fin N → D.Cell) (yA : Fin (N + 1) → D.Dart)
      (hA : D.IsAnnulus (tLetters S) N cA yA) (s' : Bool),
        (∀ o ∈ D.outside, ¬ Side hA.isCellCycle.dualPath s' (Sum.inl o)) ∧
          ∀ c, CellInsideC hA.isCellCycle s' c → ∀ x ∈ D.cellDarts c,
            ¬ D.IsZDart (tLetters S) x := by
  classical
  suffices key : ∀ n (N : ℕ) (cA : Fin N → D.Cell) (yA : Fin (N + 1) → D.Dart)
      (hA : D.IsAnnulus (tLetters S) N cA yA) (s : Bool),
      (∀ o ∈ D.outside, ¬ Side hA.isCellCycle.dualPath s (Sum.inl o)) →
      Fintype.card {c // CellInsideC hA.isCellCycle s c} ≤ n →
      ∃ (N : ℕ) (cA : Fin N → D.Cell) (yA : Fin (N + 1) → D.Dart)
        (hA : D.IsAnnulus (tLetters S) N cA yA) (s' : Bool),
          (∀ o ∈ D.outside, ¬ Side hA.isCellCycle.dualPath s' (Sum.inl o)) ∧
            ∀ c, CellInsideC hA.isCellCycle s' c → ∀ x ∈ D.cellDarts c,
              ¬ D.IsZDart (tLetters S) x from
    key _ M cT yT hTA s hs le_rfl
  intro n
  induction n with
  | zero =>
    intro N cA yA hA s hs hn
    refine ⟨N, cA, yA, hA, s, hs, fun c hc => ?_⟩
    have : Fintype.card {c // CellInsideC hA.isCellCycle s c} = 0 := by omega
    exact ((Fintype.card_eq_zero_iff.mp this).false ⟨c, hc⟩).elim
  | succ n ih =>
    intro N cA yA hA s hs hn
    by_cases hall : ∀ c, CellInsideC hA.isCellCycle s c → ∀ x ∈ D.cellDarts c,
        ¬ D.IsZDart (tLetters S) x
    · exact ⟨N, cA, yA, hA, s, hs, hall⟩
    push Not at hall
    obtain ⟨c, hc, x, hx, hxt⟩ := hall
    obtain ⟨N', cA', yA', hA', -, hin⟩ := exists_tAnnulus_inside_tAnnulus hP hA hs hc hx hxt
    obtain ⟨s', hs'⟩ := hA.isCellCycle.exists_side_nest hA'.isCellCycle hin
    have hs'o : ∀ o ∈ D.outside, ¬ Side hA'.isCellCycle.dualPath s' (Sum.inl o) :=
      fun o ho h => hs o ho (hs' o h)
    apply ih N' cA' yA' hA' s' hs'o
    have hsub : (Finset.univ.filter fun c => CellInsideC hA'.isCellCycle s' c) ⊂
        Finset.univ.filter fun c => CellInsideC hA.isCellCycle s c := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨cA' ⟨0, hA'.2.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hin _
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hA'.isCellCycle.not_cellInside_cell s' _
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact fun z hz => hs' z (hc z hz)
    have h1 := Finset.card_lt_card hsub
    rw [Fintype.card_subtype] at hn ⊢
    omega

/-- **No θ-annulus with an empty inside** (W20 Lemma 8.3(2), the case `Δ_T \ T = ∅`): in a
dipole-free diagram over `M_Ω(S)`, a θ-annulus has a cell on each side free of contour darts. The
cells of the annulus are (θ, a)-cells; with nothing inside, the inner a-dart of one of them is
paired with the inner a-dart of another one, and the two cells cancel. -/
theorem false_of_tAnnulus_empty (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    (hnone : ∀ c, ¬ CellInsideC hTA.isCellCycle s c) : False := by
  have hA' : D.IsAnnulus {x | isT S x = true} M cT yT := hTA
  have hrule : ∀ (i j : Fin M) (r r' : R),
      ruleOf S (D.label (yT i.succ)).1 = some r → ruleOf S (D.label (yT j.succ)).1 = some r' →
        r = r' := by
    intro i j r r' hr hr'
    have e := (IsTBand.rule_eq hP hTA.1 i.succ).trans (IsTBand.rule_eq hP hTA.1 j.succ).symm
    rw [hr, hr'] at e
    exact Option.some.inj e
  set i : Fin M := ⟨0, hTA.2.1⟩
  obtain ⟨r, k, a, ha, hrk⟩ := isTACell_tAnnulus hP hD hTA i
  have hsplit : Split (isT S) (D.relator (cT i)) (tLetter S r k true) [aLetter S a true]
      (tLetter S r k false) [aLetter S a false] := by
    rw [hrk]
    exact split_thetaAWord_t S r k a
  have hone := hA'.1.oneOf_sideArc i hsplit (oneOf_aLetter a true) (oneOf_aLetter a false) s
  obtain ⟨ℓ, hℓ⟩ := hone
  have hℓm : ℓ ∈ ((sideArc D cT yT s i).map D.label).filter (fun p => isLetter S a p.1) := by
    rw [hℓ]
    exact List.mem_singleton_self _
  rw [List.mem_filter] at hℓm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hℓm.1
  have hxa : isLetter S a (D.label x).1 = true := hℓm.2
  obtain ⟨j, hx'⟩ := hTA.exists_sideArc_edge hs hnone hx
  have hx'm := (hTA.1.mem_sideArc hx').1
  obtain ⟨r', k', a', ha', hrk'⟩ := isTACell_tAnnulus hP hD hTA j
  have hlab : (D.label (D.pairing.edge x)).1 = (D.label x).1 := by rw [D.paired]; rfl
  have haa : a = a' := by
    have h1 := gen_of_relator_eq_thetaAWord hrk' hx'm (hTA.1.not_isZDart_of_mem_sideArc hx')
    rw [hlab] at h1
    rw [h1] at hxa
    exact (by simpa [aGen, isLetter] using hxa : a' = a).symm
  subst haa
  have hrr : r = r' := hrule i j r r'
    (ruleOf_of_relator_eq_thetaAWord hrk (hTA.1.step i).mem' (hTA.1.isZ _))
    (ruleOf_of_relator_eq_thetaAWord hrk' (hTA.1.step j).mem' (hTA.1.isZ _))
  have hkk : k = k' := by
    have h1 : S.sec a = k := ha.2
    have h2 : S.sec a = k' := ha'.2
    exact h1.symm.trans h2
  subst hrr hkk
  refine hA'.not_dipoleFree (κ' := isLetter S a) hx hx' hxa ⟨_, hℓ⟩ (hrk.trans hrk'.symm) ?_ ?_ hD
  · exact (hsplit.signedWord (by simp [tLetter]))
  · rw [hrk]
    exact thetaAWord_twoOf_a S r k a

/-- **No self-glued a-cell inside an innermost θ-annulus** (W20 Lemma 8.3(2), the case the papers
exclude by W20 Lemma 8.2, which is false for a-bands of length `0`). In an M-minimal diagram over
`M_Ω(S)`, let `T` be a θ-annulus with no cell with a θ-edge on its side `s`, which is free of contour
darts. Then no cell `π` inside `T` has a dart `x` with `edge x` on `π`. -/
theorem IsMMinimal.false_of_selfGlued (hP : P.rels ⊆ mΩRels S Ω) (hM : IsMMinimal Ω D)
    {M : ℕ} {cT : Fin M → D.Cell} {yT : Fin (M + 1) → D.Dart}
    (hTA : D.IsAnnulus (tLetters S) M cT yT) {s : Bool}
    (hs : ∀ o ∈ D.outside, ¬ Side hTA.isCellCycle.dualPath s (Sum.inl o))
    (hinner : ∀ c, CellInsideC hTA.isCellCycle s c → ∀ x ∈ D.cellDarts c,
      ¬ D.IsZDart (tLetters S) x)
    {π : D.Cell} (hπ : CellInsideC hTA.isCellCycle s π) {x : D.Dart} (hx : x ∈ D.cellDarts π)
    (hx' : D.pairing.edge x ∈ D.cellDarts π) : False := by
  have hL := isCellCycle_loop hx hx'
  -- the side `t` of the loop away from `T` lies inside `T`
  obtain ⟨t, ht⟩ := hTA.isCellCycle.exists_side_nest hL (fun _ => hπ)
  have hA : ∀ c, CellInsideC hTA.isCellCycle s c → IsACell (Ω := Ω) D c :=
    fun c hc => isACell_inside_of_innermost hP hM.1 hTA hs hinner hc
  have hπa := hA π hπ
  -- a cell on side `t` of the loop, off the loop
  have hside_cell : ∀ {y : D.Dart} {c : D.Cell}, Side hL.dualPath t (Sum.inl y) →
      y ∈ D.cellDarts c → c ≠ π → CellInsideC hL t c := by
    intro y c hy hyc hcπ z hz
    exact (side_iff_of_components _
      (hL.components_of_not_mem (fun _ h => hcπ h.symm) hyc hz)).mp hy
  -- crossing an edge from a dart on side `t` off the loop stays on side `t`, off the contour
  have hcross : ∀ {y : D.Dart}, Side hL.dualPath t (Sum.inl y) → y ≠ x →
      y ≠ D.pairing.edge x → Side hL.dualPath t (Sum.inl (D.pairing.edge y)) ∧
        D.pairing.edge y ∉ D.outside := by
    intro y hy hyx hye
    have hg : ∀ j : Fin 1, (fun _ : Fin 1 => x) j ≠ y := fun _ h => hyx h.symm
    have he : ∀ j : Fin 1, D.pairing.edge ((fun _ : Fin 1 => x) j) ≠ y := fun _ h => hye h.symm
    have h1 := (side_iff_of_components _ (hL.components_edge hg he)).mp hy
    exact ⟨h1, fun ho => hs _ ho (ht _ h1)⟩
  -- no cell other than `π` lies on side `t` of the loop
  have hnoc : ∀ c, c ≠ π → ¬ CellInsideC hL t c := by
    intro c hcπ hct
    have hca : IsACell (Ω := Ω) D c := hA c fun z hz => ht z (hct z hz)
    have hcl : ∀ y ∈ D.cellDarts c, D.pairing.edge y ∈ D.cellDarts c := by
      intro y hy
      have hyx : y ≠ x := fun h => hcπ (D.cell_eq_of_mem _ _ _ hy (h ▸ hx))
      have hye : y ≠ D.pairing.edge x := fun h => hcπ (D.cell_eq_of_mem _ _ _ hy (h ▸ hx'))
      obtain ⟨h1, hno⟩ := hcross (hct y hy) hyx hye
      obtain ⟨c', hc'⟩ := D.exists_cell _ hno
      by_cases hc'π : c' = π
      · subst hc'π
        exact absurd (hM.eq_of_edge_mem hca hπa hy hc') hcπ
      · have hc't := hside_cell h1 hc' hc'π
        have e := hM.eq_of_edge_mem hca (hA c' fun z hz => ht z (hc't z hz)) hy hc'
        rw [e]
        exact hc'
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (D.cellDarts_ne_nil c)
    have hyc : D.pairing.components y x :=
      dual_components_iff.mp (MapCut.components_of_side hL.dualPath (hct y hy))
    exact hcπ (D.cell_eq_of_mem _ _ _ (mem_of_components_of_closed hcl hy hyc) hx)
  -- but some dart of `π` on side `t` is paired with a dart off `π`
  obtain ⟨z, hz, hez⟩ := loop_exists_free hx hx' t
  apply hez
  obtain ⟨-, hzu, hzv⟩ := hL.mem_cycleArc hz
  obtain ⟨h1, hno⟩ := hcross (hL.side_cycleArc t 0 hz) hzv hzu
  obtain ⟨c', hc'⟩ := D.exists_cell _ hno
  by_cases hc'π : c' = π
  · subst hc'π
    exact hc'
  · exact absurd (hside_cell h1 hc' hc'π) (hnoc c' hc'π)

/-- **W25 Lemma 9.1(2), W20 Lemma 8.3(2): an M-minimal diagram over `M_Ω(S)` contains no
θ-annulus.** Stated for every diagram over a presentation whose relators are relators of `M_Ω(S)`
(closed components allowed, no connectivity assumed). -/
theorem IsMMinimal.no_tAnnulus (hP : P.rels ⊆ mΩRels S Ω) (hM : IsMMinimal Ω D) (M : ℕ)
    (cT : Fin M → D.Cell) (yT : Fin (M + 1) → D.Dart) : ¬ D.IsAnnulus (tLetters S) M cT yT := by
  intro hTA0
  obtain ⟨s0, hs0⟩ := hTA0.isCellCycle.exists_innerSide'
  obtain ⟨N, cA, yA, hTA, s, hs, hinner⟩ :=
    exists_innermost_tAnnulus (isSPres_of_subset hP) hTA0 hs0
  by_cases hex : ∃ π, CellInsideC hTA.isCellCycle s π
  · obtain ⟨π, hπ⟩ := hex
    by_cases hglue : ∃ x ∈ D.cellDarts π, D.pairing.edge x ∈ D.cellDarts π
    · obtain ⟨x, hx, hx'⟩ := hglue
      exact hM.false_of_selfGlued hP hTA hs hinner hπ hx hx'
    · push Not at hglue
      exact hM.false_of_innermost hP hTA hs hinner hπ hglue
  · push Not at hex
    exact false_of_tAnnulus_empty hP hM.1 hTA hs hex

/-- W25 Lemma 9.1(2) for diagrams over the canonical presentation of `M_Ω(S)`. -/
theorem IsMMinimal.no_tAnnulus_mΩ {D : Diagram (mΩPres S Ω) w} (hM : IsMMinimal Ω D) (M : ℕ)
    (cT : Fin M → D.Cell) (yT : Fin (M + 1) → D.Dart) : ¬ IsTAnnulus D M cT yT :=
  hM.no_tAnnulus (mΩRels_subset Ω) M cT yT

end SDiagram

end

end BurnsideDehn
