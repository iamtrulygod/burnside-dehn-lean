/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompGlue

/-!
# Every trapezium decomposes into θ-bands

For a dipole-free diagram over `M(S)` with the contour of a trapezium (`TrapeziumBoundary`), i.e.
for a trapezium in the sense of `IsTrapezium`, the maximal θ-bands starting on the left side form a
decomposition into θ-bands glued up to spelling (`TrapeziumBoundary.exists_decomp`), so Lemma 7.2 of
W25 (Lemma 6.4 of W20) holds for every trapezium of a cyclic S-machine
(`TrapeziumBoundary.lemma72`, `IsTrapezium.lemma72`); `TrapeziumBoundary.lemma72_of_isMinimal` is
the special case of minimal diagrams.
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
  {w : Word S.Gen} {D : Diagram (mPres S) w}

namespace TrapeziumBoundary

variable {B : TrapeziumBoundary S D}

/-- **Consecutive θ-bands glue.** -/
theorem glue_step (hcyc : S.cyclic = true) (hD : D.DipoleFree) (J J' : Fin B.m₃)
    (hJJ : J'.val = J.val + 1) (V : SMachineEmulation.Word Q Y)
    (hV : Spells S (trimQ S (B.tband hD J).band.botLabel) V) :
    Spells S (trimQ S (B.tband hD J').band.topLabel) V := by
  have hσ : (B.sigma hD J).succ = (B.sigma hD J').castSucc :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, sigma_val]; omega)
  have h3 : J.succ = J'.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  have hne : J ≠ J' := fun h => by rw [h] at hJJ; omega
  -- the corners
  have hlT : B.y₁ (B.sigma hD J).succ ∈ D.cellDarts ((B.tband hD J).cell 0) := by
    rw [tband_cell_zero]
    exact (B.band₁.step _).mem'
  have hrT : B.y₃ J.succ ∈ D.cellDarts ((B.tband hD J).cell (Fin.last _)) := by
    rw [tband_cell_last]
    exact (B.band₃.step _).mem'
  have hlT' : D.pairing.edge (B.y₁ (B.sigma hD J).succ) ∈ D.cellDarts ((B.tband hD J').cell 0) := by
    rw [tband_cell_zero, hσ]
    exact (B.band₁.step _).mem
  have hrT' : D.pairing.edge (B.y₃ J.succ) ∈ D.cellDarts ((B.tband hD J').cell (Fin.last _)) := by
    rw [tband_cell_last, h3]
    exact (B.band₃.step _).mem
  by_cases hL : (B.tband hD J).len = 0
  · -- a single cell: both trimmed sides read the same `q`-letter
    have e0 : Fin.last (B.tband hD J).len = 0 := Fin.ext (by simp [hL])
    have hr0 := B.tband_right_bot hD J
    rw [e0] at hr0
    have heq : B.y₃ J.succ = B.y₁ (B.sigma hD J).succ :=
      B.qfree_first_bot hD J hr0 (B.band₃.isZ _)
    have hL' : (B.tband hD J').len = 0 := by
      have hc : (B.tband hD J').cell 0 = (B.tband hD J').cell (Fin.last _) :=
        D.cell_eq_of_mem _ _ _ hlT' (heq ▸ hrT')
      have := congrArg Fin.val ((B.tband hD J').band.injective hc)
      simpa using this.symm
    have hbot : trimQ S (B.tband hD J).band.botLabel = [D.label (B.y₁ (B.sigma hD J).succ)] := by
      have hs := (B.tband hD J).band.step 0
      have hn := (D.cellDarts_isBoundary ((B.tband hD J).cell 0)).nodup
      have hl := B.tband_left_bot hD J
      rw [IsBand.botLabel_eq]
      change trimQ S ((List.ofFn fun a =>
        sideArc D (B.tband hD J).cell (B.tband hD J).y false a).flatten.map D.label) = _
      rw [flatten_ofFn_of_eq_zero _ hL]
      simp only [sideArc_false]
      rw [arc_split hn hs.mem hs.mem' hs.ne hl]
      apply trimQ_map_single
      · intro z hz hq
        obtain ⟨h1, h2⟩ := mem_cut_left hn hs.mem hs.mem' hs.ne hl hz
        exact h2 (B.qfree_first_bot hD J h1 hq)
      · intro z hz hq
        obtain ⟨h1, h2⟩ := mem_cut_right hn hs.mem hs.mem' hs.ne hl hz
        exact h2 (B.qfree_first_bot hD J h1 hq)
      · exact B.band₁.isZ _
    have htop : trimQ S (B.tband hD J').band.topLabel = [D.label (B.y₃ J'.castSucc)] := by
      have hs := (B.tband hD J').band.step (Fin.last _)
      have hn := (D.cellDarts_isBoundary ((B.tband hD J').cell (Fin.last _))).nodup
      have hr := B.tband_right_top hD J'
      rw [CBand.topLabel_eq_invRev, trimQ_invRev, IsBand.botLabel_eq]
      change FreeGroup.invRev (trimQ S ((List.ofFn fun a => sideArc D
        (fun i => (B.tband hD J').cell i.rev) (fun i => D.pairing.edge ((B.tband hD J').y i.rev))
          false a).flatten.map D.label)) = _
      rw [flatten_ofFn_of_eq_zero _ hL', CBand.sideArc_reverse, Fin.rev_zero]
      simp only [sideArc_true]
      rw [arc_split hn hs.mem' hs.mem hs.ne.symm hr, trimQ_map_single]
      · simp [FreeGroup.invRev, D.paired, invLetter]
      · intro z hz hq
        obtain ⟨h1, h2⟩ := mem_cut_left hn hs.mem' hs.mem hs.ne.symm hr hz
        exact h2 (B.qfree_last_top hD J' h1 hq)
      · intro z hz hq
        obtain ⟨h1, h2⟩ := mem_cut_right hn hs.mem' hs.mem hs.ne.symm hr hz
        exact h2 (B.qfree_last_top hD J' h1 hq)
      · exact isZDart_edge.mpr (B.band₃.isZ _)
    rw [htop, ← h3, heq, ← hbot]
    exact hV
  -- the corridor between the two bands
  have hL0 : 0 < (B.tband hD J).len := Nat.pos_of_ne_zero hL
  have hrl : B.y₃ J.succ ≠ B.y₁ (B.sigma hD J).succ := by
    intro h
    have hc := D.cell_eq_of_mem _ _ _ hrT (h ▸ hlT)
    have := congrArg Fin.val ((B.tband hD J).band.injective hc)
    simp at this
    exact hL this
  have hL0' : 0 < (B.tband hD J').len := by
    by_contra h0
    have e0 : Fin.last (B.tband hD J').len = 0 := Fin.ext (by simp; omega)
    have hr0 := B.tband_right_top hD J'
    rw [e0] at hr0
    have := B.qfree_first_top hD J' hr0 (isZDart_edge.mpr (B.band₃.isZ _))
    rw [← h3, ← hσ] at this
    exact hrl (D.pairing.edge.injective this)
  have hF := isFaceCycle_corr (Z := tLetters S) (B.tband hD J).band (B.tband hD J').band.reverse
    (r := B.y₃ J.succ) (l := D.pairing.edge (B.y₁ (B.sigma hD J).succ)) hrT
    (by show _ ∈ D.cellDarts ((B.tband hD J').cell (Fin.rev 0)); rw [Fin.rev_zero]; exact hrT')
    (by show _ ∈ D.cellDarts ((B.tband hD J').cell (Fin.rev (Fin.last _))); rw [Fin.rev_last]
        exact hlT')
    (by rw [D.pairing.edge_edge]; exact hlT)
    (fun ht => not_isZDart_q_of_t ht (B.band₃.isZ _))
    (fun ht => not_isZDart_q_of_t ht (isZDart_edge.mpr (B.band₁.isZ _)))
    (by rw [D.pairing.edge_edge]; exact hrl)
    (fun a b h => hne (B.tband_disjoint hD h))
  have hfl := corr_falseList hF
  rw [D.pairing.edge_edge] at hfl
  -- every face off the corridor lies outside it
  have hout : ∀ f,
      (∀ i, corrFace D (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev) i ≠ f) →
      ∀ x ∈ D.faceDarts f, Side hF.dualPath true (Sum.inl x) := by
    have hs0 := (B.tband hD J).band.step 0
    have hn0 := (D.cellDarts_isBoundary ((B.tband hD J).cell 0)).nodup
    have h1 : D.pairing.edge ((B.tband hD J).y (Fin.castSucc 0)) ∈
        faceArc D (corrFace D (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev))
          (corrDart D (B.tband hD J).y (fun i => D.pairing.edge ((B.tband hD J').y i.rev))
            (B.y₃ J.succ) (D.pairing.edge (B.y₁ (B.sigma hD J).succ))) true ⟨0, by omega⟩ := by
      simp only [faceArc_true]
      rw [corrFace_c₁ (i := ⟨0, by omega⟩) (a := 0) rfl, faceDarts_some,
        corrDart_y₁ (i := ⟨0, by omega⟩) (a := Fin.succ 0) hL0 rfl,
        corr_inDart_zero (i := ⟨0, by omega⟩) rfl, D.pairing.edge_edge]
      exact mem_arc_of_mem_rev' hn0 hs0.mem hs0.mem' hs0.ne (B.tband_left_bot hD J)
    have h2 := hF.side_faceArc true _ h1
    obtain ⟨hg, he⟩ := hF.not_path_of_mem_faceArc h1
    have h3' : Side hF.dualPath true (Sum.inl ((B.tband hD J).y 0)) := by
      have := (side_iff_of_components _ (hF.components_edge hg he)).mp h2
      rw [D.pairing.edge_edge] at this
      exact this
    have hnone : ∀ i, corrFace D (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev) i ≠
        none := by
      intro i
      rcases corrFace_mem (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev) i with
        ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [ha]
        exact Option.some_ne_none _
      · rw [hb]
        exact Option.some_ne_none _
    have hout0 : ∀ x ∈ D.outside, Side hF.dualPath true (Sum.inl x) := fun x hx =>
      (side_iff_of_components _ (hF.components_of_not_mem hnone (B.tband hD J).start hx)).mp h3'
    have hnotout : ∀ x i, x ∈ D.faceDarts
        (corrFace D (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev) i) →
        x ∉ D.outside := by
      intro x i hx
      rcases corrFace_mem (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev) i with
        ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [ha] at hx
        exact D.not_mem_outside _ x hx
      · rw [hb] at hx
        exact D.not_mem_outside _ x hx
    intro f hf x hx
    cases f with
    | none => exact hout0 x hx
    | some c =>
      obtain ⟨i, r', hc⟩ := B.exists_tband_cell hD c
      have hiJ : i ≠ J := by
        intro h
        subst h
        exact hf ⟨r'.val, by omega⟩ ((corrFace_c₁ (i := ⟨r'.val, by omega⟩) (a := r') rfl).trans
          (by rw [hc]))
      have hiJ' : i ≠ J' := by
        intro h
        subst h
        exact hf ⟨(B.tband hD J).len + 1 + r'.rev.val, by omega⟩
          ((corrFace_c₂ (i := ⟨(B.tband hD J).len + 1 + r'.rev.val, by omega⟩) (b := r'.rev)
            rfl).trans (by simp only [Fin.rev_rev, hc]))
      have hoff : ∀ i'' r'', corrFace D (B.tband hD J).cell
          (fun i => (B.tband hD J').cell i.rev) i'' ≠ some ((B.tband hD i).cell r'') := by
        intro i'' r'' h
        rcases corrFace_mem (B.tband hD J).cell (fun i => (B.tband hD J').cell i.rev) i'' with
          ⟨a, ha⟩ | ⟨b, hb⟩
        · rw [ha] at h
          exact hiJ (B.tband_disjoint hD (Option.some.inj h)).symm
        · rw [hb] at h
          exact hiJ' (B.tband_disjoint hD (Option.some.inj h)).symm
      have hg0 : ∀ i'', corrDart D (B.tband hD J).y
          (fun i => D.pairing.edge ((B.tband hD J').y i.rev)) (B.y₃ J.succ)
            (D.pairing.edge (B.y₁ (B.sigma hD J).succ)) i'' ≠ (B.tband hD i).y 0 :=
        fun i'' h => hnotout _ i'' (hF.mem i'') (by rw [h]; exact (B.tband hD i).start)
      have he0 : ∀ i'', D.pairing.edge (corrDart D (B.tband hD J).y
          (fun i => D.pairing.edge ((B.tband hD J').y i.rev)) (B.y₃ J.succ)
            (D.pairing.edge (B.y₁ (B.sigma hD J).succ)) i'') ≠ (B.tband hD i).y 0 :=
        fun i'' h => hnotout _ _ (hF.mem_edge i'') (by rw [h]; exact (B.tband hD i).start)
      rw [← hc] at hx
      exact (hF.band_side (B.tband hD i).band hoff (hout0 _ (B.tband hD i).start) hg0 he0).1 r'
        x hx
  -- the two sides of the corridor
  set A := (List.ofFn (segArc D (B.tband hD J).cell (B.tband hD J).y (B.y₁ (B.sigma hD J).succ)
    (B.y₃ J.succ))).flatten with hA
  set A' := (List.ofFn (segArc D (fun i => (B.tband hD J').cell i.rev)
    (fun i => D.pairing.edge ((B.tband hD J').y i.rev)) (D.pairing.edge (B.y₃ J.succ))
      (D.pairing.edge (B.y₁ (B.sigma hD J).succ)))).flatten with hA'
  have hc : ClosedUnder D.pairing.edge (A ++ A') := by
    rw [← hfl]
    exact hF.closedUnder hout
  have hAq : ∀ x ∈ A, isQ S (D.label x).1 = true → D.pairing.edge x ∈ A' := by
    intro x hx hq
    have hex := hc x (List.mem_append_left _ hx)
    rcases List.mem_append.mp hex with h | h
    · exfalso
      obtain ⟨a, ha⟩ := mem_flatten_ofFn.mp hx
      obtain ⟨b, hb⟩ := mem_flatten_ofFn.mp h
      exact tband_no_q_pair hD (B.tband hD J).band (mem_of_mem_arc' ha) (mem_of_mem_arc' hb) hq
    · exact h
  have hA'q : ∀ x ∈ A', isQ S (D.label x).1 = true → D.pairing.edge x ∈ A := by
    intro x hx hq
    have hex := hc x (List.mem_append_right _ hx)
    rcases List.mem_append.mp hex with h | h
    · exact h
    · exfalso
      obtain ⟨a, ha⟩ := mem_flatten_ofFn.mp hx
      obtain ⟨b, hb⟩ := mem_flatten_ofFn.mp h
      exact tband_no_q_pair hD (B.tband hD J').band.reverse (mem_of_mem_arc' ha)
        (mem_of_mem_arc' hb) hq
  obtain ⟨M, hM₁, hM₂⟩ := exists_tapeRed_corridor_ends (e := D.pairing.edge) D.label
    (fun x => D.pairing.edge_edge x) (fun x => D.pairing.edge_ne x)
    (fun x => by rw [D.paired]; rfl) A A' (by rw [← hfl]; exact hF.falseList_nodup) hc
    (by rw [← hfl]; exact hF.nonCrossing) hAq hA'q (D.label (B.y₁ (B.sigma hD J).succ))
    (D.label (B.y₃ J.succ))
  have hbot := trimQ_botLabel_cut hD J hL0
  have htop := trimQ_topLabel_cut hD J' hL0'
  rw [← h3, ← hσ] at htop
  refine IsTBand.spells_of_tapeRed hcyc (mRels_subset ∅) hD (B.tband hD J').band
    (B.tband_first_tq hD J') (B.tband_last_tq hD J') (L := trimQ S (B.tband hD J).band.botLabel)
    (by rw [hbot]; exact hM₁) (by rw [htop]; exact hM₂) hV

variable (B) in
/-- **Consecutive maximal θ-bands of a trapezium glue.** -/
theorem tbandGlue (hcyc : S.cyclic = true) (hD : D.DipoleFree) : B.TbandGlue hD :=
  fun j hj V hV => glue_step hcyc hD ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl V hV

variable (B) in
/-- **Every trapezium decomposes into θ-bands** glued up to spelling, with the bottom, top and
history read off the contour: a dipole-free diagram over `M(S)` (`S` cyclic) with the contour of
a trapezium. -/
theorem exists_decomp (hcyc : S.cyclic = true) (hD : D.DipoleFree) : Nonempty B.Decomp :=
  exists_decomp_of_glue hD (B.tbandGlue hcyc hD)

variable (B) in
/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20) for trapezia given by their contour: for a
dipole-free diagram over `M(S)` (`S` cyclic) with the contour of a trapezium, the label of the
bottom spells an admissible word `W`, the label of the top an admissible word `W'`, and there is a
reduced computation `W → ⋯ → W'` whose history is the history of the trapezium; its length is the
height, and the base of the trapezium is the base of `W`. -/
theorem lemma72 (hcyc : S.cyclic = true) (hD : D.DipoleFree) :
    ∃ W W' : SMachineEmulation.Word Q Y, Spells S B.bottom W ∧ Spells S B.top W' ∧
      S.ReducedComp W B.history W' ∧ B.history.length = B.height ∧
        B.base = S.toHardware.base W :=
  B.exists_reducedComp_of_decomp hcyc (mRels_subset ∅) hD (B.exists_decomp hcyc hD).some

variable (B) in
/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20) for minimal trapezia given by their contour. -/
theorem lemma72_of_isMinimal (hcyc : S.cyclic = true) (hD : D.IsMinimal) :
    ∃ W W' : SMachineEmulation.Word Q Y, Spells S B.bottom W ∧ Spells S B.top W' ∧
      S.ReducedComp W B.history W' ∧ B.history.length = B.height ∧
        B.base = S.toHardware.base W :=
  B.lemma72 hcyc hD.dipoleFree

end TrapeziumBoundary

/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20) for trapezia (`IsTrapezium`: a dipole-free diagram over
`M(S)` whose contour has the shape of a trapezium), with any reading `B` of the contour as a
trapezium. -/
theorem IsTrapezium.lemma72 (hcyc : S.cyclic = true) (hT : IsTrapezium S D)
    (B : TrapeziumBoundary S D) :
    ∃ W W' : SMachineEmulation.Word Q Y, Spells S B.bottom W ∧ Spells S B.top W' ∧
      S.ReducedComp W B.history W' ∧ B.history.length = B.height ∧
        B.base = S.toHardware.base W :=
  B.lemma72 hcyc hT.1

/-- **Every trapezium decomposes into θ-bands** (`IsTrapezium`, `S` cyclic). -/
theorem IsTrapezium.exists_decomp (hcyc : S.cyclic = true) (hT : IsTrapezium S D)
    (B : TrapeziumBoundary S D) : Nonempty B.Decomp :=
  B.exists_decomp hcyc hT.1

end SDiagram

end

end BurnsideDehn
