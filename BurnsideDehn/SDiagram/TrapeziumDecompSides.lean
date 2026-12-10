/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompEnds

/-!
# The first and the last θ-band of a trapezium

For a minimal trapezium (`TrapeziumBoundary`): the labels of the trimmed top of the first θ-band
and of the bottom `T_b` of the contour agree (`TrapeziumBoundary.trimQ_topLabel_tband_first`), and
so do those of the trimmed bottom of the last θ-band and of the top `T_t` of the contour
(`TrapeziumBoundary.trimQ_botLabel_tband_last`). Also: all cells other than those of the `j`-th
band lie on the side of its cycle given by the order of the bands (`tband_side`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

local infixl:50 " <+ " => List.Sublist

namespace Diagram

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

lemma not_mem_arc_of_mem_arc {xs : List D.Dart} (hn : xs.Nodup) {u v x : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (h : x ∈ arc xs u v) : x ∉ arc xs v u := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  have hnr : (u :: (arc xs u v ++ v :: arc xs v u)).Nodup := by
    rw [← hr]
    exact List.nodup_rotate.mpr hn
  have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnr).2).2.2
  exact fun h' => h2 x h x (List.mem_cons_of_mem _ h') rfl

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-! ### Trimmed sides of segments of bands -/

omit [DecidableEq Y] in
lemma mem_invRev_fst {x : S.Gen × Bool} {L : Word S.Gen} (h : x ∈ FreeGroup.invRev L) :
    ∃ z ∈ L, z.1 = x.1 := by
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at h
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, hz, rfl⟩

namespace CBand

variable (T : CBand S D)

/-- The trimmed top of a band is the trimmed top of a segment carrying all its `q`-darts. -/
theorem trimQ_topLabel_eq {m' : ℕ} {cell' : Fin m' → D.Cell} {y' : Fin (m' + 1) → D.Dart}
    (hT' : IsTBand D m' cell' y') (d : ℕ) (hd : d + m' ≤ T.len + 1)
    (hy : ∀ r : Fin (m' + 1), y' r = T.y ⟨d + r, by omega⟩)
    (hc : ∀ r : Fin m', cell' r = T.cell ⟨d + r, by omega⟩)
    (hq : ∀ a, ∀ x ∈ sideArc D T.cell T.y true a, D.IsZDart (qLetters S) x →
      d ≤ a.val ∧ a.val < d + m') :
    trimQ S T.band.topLabel = trimQ S hT'.topLabel := by
  set G : ℕ → Word S.Gen := fun a =>
    if h : a < T.len + 1 then FreeGroup.invRev (T.band.topArc ⟨a, h⟩) else [] with hG
  have h1 : T.band.topLabel = blocks G 0 (T.len + 1) := by
    unfold IsBand.topLabel blocks
    congr 2
    funext i
    simp only [hG, zero_add, i.isLt, ↓reduceDIte]
  have h2 : hT'.topLabel = blocks G d m' := by
    unfold IsBand.topLabel blocks
    congr 2
    funext r
    have hr : d + r.val < T.len + 1 := by omega
    simp only [hG, hr, ↓reduceDIte]
    congr 1
    simp only [IsBand.topArc]
    rw [hc r, hy r.succ, hy r.castSucc]
    congr 3
  rw [h1, h2]
  apply trimBy_blocks G hd
  intro a ha x hx hxq
  simp only [hG, ha, ↓reduceDIte] at hx
  obtain ⟨z, hz, hzx⟩ := mem_invRev_fst hx
  simp only [IsBand.topArc, List.mem_map] at hz
  obtain ⟨e, he, rfl⟩ := hz
  exact hq ⟨a, ha⟩ e he (by show isQ S (D.label e).1 = true; rw [hzx]; exact hxq)

/-- The trimmed bottom of a band is the trimmed bottom of a segment carrying all its
`q`-darts. -/
theorem trimQ_botLabel_eq {m' : ℕ} {cell' : Fin m' → D.Cell} {y' : Fin (m' + 1) → D.Dart}
    (hT' : IsTBand D m' cell' y') (d : ℕ) (hd : d + m' ≤ T.len + 1)
    (hy : ∀ r : Fin (m' + 1), y' r = T.y ⟨d + r, by omega⟩)
    (hc : ∀ r : Fin m', cell' r = T.cell ⟨d + r, by omega⟩)
    (hq : ∀ a, ∀ x ∈ sideArc D T.cell T.y false a, D.IsZDart (qLetters S) x →
      d ≤ a.val ∧ a.val < d + m') :
    trimQ S T.band.botLabel = trimQ S hT'.botLabel := by
  set G : ℕ → Word S.Gen := fun a =>
    if h : a < T.len + 1 then T.band.botArc ⟨a, h⟩ else [] with hG
  have h1 : T.band.botLabel = blocks G 0 (T.len + 1) := by
    unfold IsBand.botLabel blocks
    congr 2
    funext i
    simp only [hG, zero_add, i.isLt, ↓reduceDIte]
  have h2 : hT'.botLabel = blocks G d m' := by
    unfold IsBand.botLabel blocks
    congr 2
    funext r
    have hr : d + r.val < T.len + 1 := by omega
    simp only [hG, hr, ↓reduceDIte]
    simp only [IsBand.botArc]
    rw [hc r, hy r.succ, hy r.castSucc]
    congr 3
  rw [h1, h2]
  apply trimBy_blocks G hd
  intro a ha x hx hxq
  simp only [hG, ha, ↓reduceDIte, IsBand.botArc, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact hq ⟨a, ha⟩ e he hxq

end CBand

namespace TrapeziumBoundary

variable {B : TrapeziumBoundary S D}

lemma tband_faceArc_true (hD : D.IsMinimal) (j : Fin B.m₃) :
    faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y true 0 =
      arc D.outside (D.pairing.edge (B.leftT (B.sigma hD j))) (D.pairing.edge (B.rightT j)) := by
  simp [inDart_zero, tband_start, tband_last]

lemma tband_faceArc_false (hD : D.IsMinimal) (j : Fin B.m₃) :
    faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y false 0 =
      arc D.outside (D.pairing.edge (B.rightT j)) (D.pairing.edge (B.leftT (B.sigma hD j))) := by
  simp [inDart_zero, tband_start, tband_last]

/-- **The other θ-bands lie on one side of a θ-band**: the bands below on side `true`, the bands
above on side `false`. -/
theorem tband_side (hD : D.IsMinimal) {j j' : Fin B.m₃} (hne : j' ≠ j)
    (r : Fin ((B.tband hD j').len + 1)) {x : D.Dart}
    (hx : x ∈ D.cellDarts ((B.tband hD j').cell r)) :
    Side (B.tband hD j).faceCycle.dualPath (decide (j' < j)) (Sum.inl x) := by
  have hC := (B.tband hD j).faceCycle
  have hσ : B.sigma hD j' ≠ B.sigma hD j := fun h => hne (B.sigma_injective hD h)
  have hn := D.boundary.nodup
  have hoff : ∀ i r, bandFaces D (B.tband hD j).cell i ≠ some ((B.tband hD j').cell r) := by
    intro i r h
    cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      simp only [bandFaces_succ, Option.some.injEq] at h
      exact hne (tband_disjoint hD h).symm
  have hstart : D.pairing.edge (B.leftT (B.sigma hD j')) ∈
      faceArc D (bandFaces D (B.tband hD j).cell) (B.tband hD j).y (decide (j' < j)) 0 := by
    by_cases h : j' < j
    · simp only [h, decide_true]
      rw [tband_faceArc_true]
      exact mem_arc_of_rotate₁ hn (B.pair_sublist_rot_left (pair_sublist_outerBot
        ((sigma_lt_iff hD hne).mp h) (B.leftT_mem _) (B.leftT_mem _)))
        (B.pair_sublist_rot (B.edge_leftT_mem _) (B.edge_rightT_mem _))
    · simp only [h, decide_false]
      rw [tband_faceArc_false]
      have h' : B.sigma hD j < B.sigma hD j' := by
        rcases lt_or_gt_of_ne hσ with h'' | h''
        · exact absurd ((sigma_lt_iff hD hne).mpr h'') h
        · exact h''
      exact mem_arc_of_rotate₃ hn (B.pair_sublist_rot_left (pair_sublist_outerBot h'
        (B.leftT_mem _) (B.leftT_mem _)))
        (B.pair_sublist_rot (B.edge_leftT_mem _) (B.edge_rightT_mem _))
  have h1 := hC.side_faceArc _ 0 hstart
  have hp0 := hC.not_path (i := 0) (x := D.pairing.edge (B.leftT (B.sigma hD j')))
    (by simpa using B.edge_leftT_mem_outside _)
    (by rw [inDart_zero, tband_last]; exact B.edge_leftT_ne_edge_rightT _ _)
    (by rw [tband_start]; exact fun h => hσ (B.leftT_injective (D.pairing.edge.injective h)))
  have hbs := hC.band_side (B.tband hD j').band hoff (by rw [tband_start]; exact h1)
    (by rw [tband_start]; exact hp0.1) (by rw [tband_start]; exact hp0.2)
  exact hbs.1 r x hx

/-! ### The contour -/

lemma pair_sublist_rot_P1_Q1 {x z : D.Dart} (hx : x ∈ outerBot D B.cell₁ B.y₁)
    (hz : z ∈ trimQD S D (outerTop D B.cell₂ B.y₂)) : [x, z] <+ D.outside.rotate B.rot := by
  rw [B.rot_spec]
  exact (List.singleton_sublist.mpr hx).append
    (List.singleton_sublist.mpr (List.mem_append_left _ hz))

lemma pair_sublist_rot_Q1_P2 {x z : D.Dart} (hx : x ∈ trimQD S D (outerTop D B.cell₂ B.y₂))
    (hz : z ∈ outerTop D B.cell₃ B.y₃) : [x, z] <+ D.outside.rotate B.rot := by
  rw [B.rot_spec]
  exact ((List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr
    (List.mem_append_left _ hz))).trans (List.sublist_append_right _ _)

lemma pair_sublist_rot_P2_Q2 {x z : D.Dart} (hx : x ∈ outerTop D B.cell₃ B.y₃)
    (hz : z ∈ trimQD S D (outerBot D B.cell₄ B.y₄)) : [x, z] <+ D.outside.rotate B.rot := by
  rw [B.rot_spec]
  exact (((List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hz)).trans
    (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)

/-- The `q`-darts of the contour lie on the trimmed sides `q₁` and `q₂`. -/
lemma outside_q {x : D.Dart} (hx : x ∈ D.outside) (hq : D.IsZDart (qLetters S) x) :
    x ∈ trimQD S D (outerTop D B.cell₂ B.y₂) ∨ x ∈ trimQD S D (outerBot D B.cell₄ B.y₄) := by
  have hx' : x ∈ D.outside.rotate B.rot := List.mem_rotate.mpr hx
  rw [B.rot_spec] at hx'
  have hq' : ∀ z, D.pairing.edge z = x → D.IsZDart (qLetters S) z := fun z hz => by
    rw [← isZDart_edge, hz]
    exact hq
  simp only [List.mem_append] at hx'
  rcases hx' with h | h | h | h
  · obtain ⟨i, z, hz, rfl⟩ := mem_outerBot_iff.mp h
    exact absurd (hq' z rfl) (B.band₁.not_isZDart_of_mem_sideArc hz)
  · exact Or.inl h
  · obtain ⟨j, z, hz, rfl⟩ := mem_outerTop_iff.mp h
    exact absurd (hq' z rfl) (B.band₃.not_isZDart_of_mem_sideArc hz)
  · exact Or.inr h

lemma m₃_pos (hD : D.IsMinimal) : 0 < B.m₃ := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ B.bottom_ne
  obtain ⟨r, -, -, -⟩ := mem_outerTop_iff.mp (mem_of_mem_trimBy hq)
  obtain ⟨j, -, -⟩ := exists_tband_cell (B := B) hD (B.cell₂ r)
  exact j.pos

/-! ### The first and the last band -/

/-- The trimmed top of the first θ-band of a minimal trapezium has the label of the bottom. -/
theorem trimQ_topLabel_tband_first (hD : D.IsMinimal) :
    trimQ S (B.tband hD ⟨0, m₃_pos hD⟩).band.topLabel = B.bottom := by
  set j₀ : Fin B.m₃ := ⟨0, m₃_pos hD⟩
  set T := B.tband hD j₀ with hT
  have hn := D.boundary.nodup
  have hx₀ := B.edge_leftT_mem_outside (B.sigma hD j₀)
  have hz₀ := B.edge_rightT_mem_outside j₀
  have hxz := B.edge_leftT_ne_edge_rightT (B.sigma hD j₀) j₀
  have H1 : ∀ c, (∀ a, T.cell a ≠ c) → ∀ x ∈ D.cellDarts c,
      Side T.faceCycle.dualPath (!true) (Sum.inl x) := by
    intro c hc x hx
    obtain ⟨j', r, hr⟩ := exists_tband_cell (B := B) hD c
    have hne : j' ≠ j₀ := by
      rintro rfl
      exact hc r hr
    have h := tband_side hD hne r (hr ▸ hx)
    have hlt : ¬ j' < j₀ := by
      rw [Fin.lt_def]
      simp [j₀]
    simpa [hlt] using h
  have H2 : ∀ q ∈ faceArc D (bandFaces D T.cell) T.y true 0, D.IsZDart (qLetters S) q →
      ∃ r, ∃ e ∈ sideArc D B.cell₂ B.y₂ true r, D.pairing.edge e = q := by
    intro q hq hqq
    rw [hT, tband_faceArc_true] at hq
    have hqo : q ∈ D.outside := (mem_arc hx₀ hn hq).1
    rcases B.outside_q hqo hqq with h | h
    · exact mem_outerTop_iff.mp (mem_of_mem_trimBy h)
    · exfalso
      have h' := mem_arc_of_rotate₂ hn (B.pair_sublist_rot (B.edge_leftT_mem (B.sigma hD j₀))
        (B.edge_rightT_mem j₀)) (B.pair_sublist_rot_P2_Q2 (B.edge_rightT_mem j₀) h)
      exact not_mem_arc_of_mem_arc hn hx₀ hz₀ hxz hq h'
  have H3 : ∃ r, ∃ e ∈ sideArc D B.cell₂ B.y₂ true r,
      D.pairing.edge e ∈ faceArc D (bandFaces D T.cell) T.y true 0 := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ B.bottom_ne
    obtain ⟨r, e, he, rfl⟩ := mem_outerTop_iff.mp (mem_of_mem_trimBy hq)
    refine ⟨r, e, he, ?_⟩
    rw [hT, tband_faceArc_true]
    exact mem_arc_of_rotate₁ hn (B.pair_sublist_rot_P1_Q1 (B.edge_leftT_mem _) hq)
      (B.pair_sublist_rot_Q1_P2 hq (B.edge_rightT_mem _))
  obtain ⟨d, hd, hy, hc, hq⟩ := T.segment hD B.band₂ H1 H2 H3
  exact T.trimQ_topLabel_eq B.band₂ d hd hy hc hq

/-- The trimmed bottom of the last θ-band of a minimal trapezium has the label of the top. -/
theorem trimQ_botLabel_tband_last (hD : D.IsMinimal) :
    trimQ S (B.tband hD ⟨B.m₃ - 1, by have := m₃_pos (B := B) hD; omega⟩).band.botLabel =
      B.top := by
  set jL : Fin B.m₃ := ⟨B.m₃ - 1, by have := m₃_pos (B := B) hD; omega⟩
  set T := B.tband hD jL with hT
  have hn := D.boundary.nodup
  have hx₀ := B.edge_leftT_mem_outside (B.sigma hD jL)
  have hz₀ := B.edge_rightT_mem_outside jL
  have hxz := B.edge_leftT_ne_edge_rightT (B.sigma hD jL) jL
  have H1 : ∀ c, (∀ a, T.cell a ≠ c) → ∀ x ∈ D.cellDarts c,
      Side T.faceCycle.dualPath (!false) (Sum.inl x) := by
    intro c hc x hx
    obtain ⟨j', r, hr⟩ := exists_tband_cell (B := B) hD c
    have hne : j' ≠ jL := by
      rintro rfl
      exact hc r hr
    have h := tband_side hD hne r (hr ▸ hx)
    have hlt : j' < jL := by
      rw [Fin.lt_def]
      have h1 := j'.isLt
      have h2 : j'.val ≠ B.m₃ - 1 := fun e => hne (Fin.ext e)
      simp [jL]
      omega
    simpa [hlt] using h
  have H2 : ∀ q ∈ faceArc D (bandFaces D T.cell) T.y false 0, D.IsZDart (qLetters S) q →
      ∃ r, ∃ e ∈ sideArc D B.cell₄ B.y₄ false r, D.pairing.edge e = q := by
    intro q hq hqq
    rw [hT, tband_faceArc_false] at hq
    have hqo : q ∈ D.outside := (mem_arc hz₀ hn hq).1
    rcases B.outside_q hqo hqq with h | h
    · exfalso
      have h' := mem_arc_of_rotate₁ hn (B.pair_sublist_rot_P1_Q1
        (B.edge_leftT_mem (B.sigma hD jL)) h) (B.pair_sublist_rot_Q1_P2 h (B.edge_rightT_mem jL))
      exact not_mem_arc_of_mem_arc hn hx₀ hz₀ hxz h' hq
    · exact mem_outerBot_iff.mp (mem_of_mem_trimBy h)
  have H3 : ∃ r, ∃ e ∈ sideArc D B.cell₄ B.y₄ false r,
      D.pairing.edge e ∈ faceArc D (bandFaces D T.cell) T.y false 0 := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ B.top_ne
    obtain ⟨r, e, he, rfl⟩ := mem_outerBot_iff.mp (mem_of_mem_trimBy hq)
    refine ⟨r, e, he, ?_⟩
    rw [hT, tband_faceArc_false]
    exact mem_arc_of_rotate₂ hn (B.pair_sublist_rot (B.edge_leftT_mem _) (B.edge_rightT_mem _))
      (B.pair_sublist_rot_P2_Q2 (B.edge_rightT_mem _) hq)
  obtain ⟨d, hd, hy, hc, hq⟩ := T.segment hD B.band₄ H1 H2 H3
  exact T.trimQ_botLabel_eq B.band₄ d hd hy hc hq

end TrapeziumBoundary

end SDiagram

end

end BurnsideDehn
