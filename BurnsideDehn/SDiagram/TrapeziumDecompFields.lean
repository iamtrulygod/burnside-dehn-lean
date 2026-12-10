/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompCycle

/-!
# The θ-bands of a trapezium form a decomposition, up to gluing

For a dipole-free diagram with the contour of a trapezium (`TrapeziumBoundary`), the maximal θ-bands
`T_0, …, T_n` running from the left side to the right side (`TrapeziumBoundary.tband`) have all
the properties of a decomposition into θ-bands (`TrapeziumBoundary.Decomp`) except possibly the
gluing condition:

* the corners: `T_j` starts in the `j`-th cell of the left side and ends in the `j`-th cell of the
  right side, and the `q`-edges between consecutive cells of the sides lie on the bottom of the end
  cells of `T_j` and on the top of those of `T_{j+1}` (`tband_left_bot`, `tband_left_top`,
  `tband_right_bot`, `tband_right_top`);
* the bottom of the trapezium is the trimmed top of `T_0`, its top the trimmed bottom of `T_n`;
* the history is read on the last cells of the bands.

`TrapeziumBoundary.exists_decomp_of_glue` assembles the decomposition from the gluing condition.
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

/-- If `a` lies on the arc from `u` to `v` and `b` on the arc from `v` to `u`, then `v` lies on the
arc from `a` to `b` and `u` on the arc from `b` to `a`. -/
lemma mem_arc_of_mem_arcs {xs : List D.Dart} (hn : xs.Nodup) {u v a b : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (ha : a ∈ arc xs u v) (hb : b ∈ arc xs v u) :
    v ∈ arc xs a b ∧ u ∈ arc xs b a := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem ha
  obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hb
  rw [hA, hB] at hr
  constructor
  · rw [arc_eq_of_rotate' hn (M := u :: A₁) (N := A₂ ++ v :: B₁) (O := B₂) (by rw [hr]; simp)]
    simp
  · rw [arc_eq_of_rotate_wrap hn (N₂ := u :: A₁) (O := A₂ ++ v :: B₁) (N₁ := B₂)
      (by rw [hr]; simp)]
    simp

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

lemma not_isZDart_q_of_t {x : D.Dart} (ht : D.IsZDart (tLetters S) x) :
    ¬ D.IsZDart (qLetters S) x := by
  intro hq
  unfold IsZDart tLetters qLetters at *
  simp only [Set.mem_ofPred_eq] at ht hq
  generalize (D.label x).1 = z at ht hq
  rcases z with q | a | t <;> simp [isQ, isT] at ht hq

omit [DecidableEq Y] in
/-- Filtering a duplicate-free list in which only `a` can survive. -/
lemma filterMap_eq_of_unique {α β : Type*} {f : α → Option β} {l : List α} (hn : l.Nodup)
    {a : α} (ha : a ∈ l) (h : ∀ z ∈ l, z ≠ a → f z = none) : l.filterMap f = [a].filterMap f := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hn' := List.nodup_middle.mp hn
  rw [List.nodup_cons] at hn'
  have h₁ : l₁.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun z hz =>
    h z (by simp [hz]) (fun e => hn'.1 (by rw [← e]; simp [hz]))
  have h₂ : l₂.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun z hz =>
    h z (by simp [hz]) (fun e => hn'.1 (by rw [← e]; simp [hz]))
  rw [List.filterMap_append, h₁, List.filterMap_cons, h₂]
  simp [List.filterMap_cons]

omit [DecidableEq Y] in
lemma filterMap_ofFn_eq {α β : Type*} (g : α → Option β) :
    ∀ {n : ℕ} (f : Fin n → α),
      (List.ofFn f).filterMap g = (List.ofFn fun j => [f j].filterMap g).flatten
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons,
      ← filterMap_ofFn_eq g (fun i => f i.succ), ← List.filterMap_append]
    rfl

namespace TrapeziumBoundary

variable {B : TrapeziumBoundary S D}

/-! ### The corners -/

/-- The second `θ`-edge of `T_j` lies on the top of the `j`-th cell of the left side. -/
lemma tband_y_one_mem (hD : D.DipoleFree) (j : Fin B.m₃) :
    (B.tband hD j).y (Fin.succ 0) ∈ sideArc D B.cell₁ B.y₁ true (B.sigma hD j) := by
  have hmem := (B.tband hD j).y_mem 0
  rw [tband_cell_zero] at hmem
  have ht : D.IsZDart (tLetters S) ((B.tband hD j).y (Fin.succ 0)) := (B.tband hD j).band.isZ _
  have hs := B.band₁.step (B.sigma hD j)
  have hn := (D.cellDarts_isBoundary (B.cell₁ (B.sigma hD j))).nodup
  rcases mem_arc_or hn hs.mem hs.mem' hs.ne hmem
    (fun h => not_isZDart_q_of_t ht (h ▸ isZDart_edge.mpr (B.band₁.isZ _)))
    (fun h => not_isZDart_q_of_t ht (h ▸ B.band₁.isZ _)) with h | h
  · exfalso
    have e := B.eq_leftT (by simpa using h) ht
    have hne := ((B.tband hD j).band.step 0).ne
    rw [Fin.castSucc_zero, tband_start, D.pairing.edge_edge] at hne
    exact hne e.symm
  · simpa using h

/-- The `θ`-edge of the last cell of `T_j` on its bottom lies on the bottom of the `j`-th cell of
the right side. -/
lemma tband_edge_last_mem (hD : D.DipoleFree) (j : Fin B.m₃) :
    D.pairing.edge ((B.tband hD j).y (Fin.last _).castSucc) ∈
      sideArc D B.cell₃ B.y₃ false j := by
  have hmem := (B.tband hD j).edge_y_mem (Fin.last _)
  rw [tband_cell_last] at hmem
  have ht : D.IsZDart (tLetters S) (D.pairing.edge ((B.tband hD j).y (Fin.last _).castSucc)) :=
    isZDart_edge.mpr ((B.tband hD j).band.isZ _)
  have hs := B.band₃.step j
  have hn := (D.cellDarts_isBoundary (B.cell₃ j)).nodup
  rcases mem_arc_or hn hs.mem hs.mem' hs.ne hmem
    (fun h => not_isZDart_q_of_t ht (h ▸ isZDart_edge.mpr (B.band₃.isZ _)))
    (fun h => not_isZDart_q_of_t ht (h ▸ B.band₃.isZ _)) with h | h
  · simpa using h
  · exfalso
    have e := B.eq_rightT (by simpa using h) ht
    have hne := ((B.tband hD j).band.step (Fin.last _)).ne
    rw [Fin.succ_last, tband_last] at hne
    exact hne e

lemma tband_left_bot (hD : D.DipoleFree) (j : Fin B.m₃) :
    B.y₁ (B.sigma hD j).succ ∈ arc (D.cellDarts ((B.tband hD j).cell 0))
      (D.pairing.edge ((B.tband hD j).y (Fin.castSucc 0))) ((B.tband hD j).y (Fin.succ 0)) := by
  have hT := B.tband_y_one_mem hD j
  have hs := B.band₁.step (B.sigma hD j)
  have hn := (D.cellDarts_isBoundary (B.cell₁ (B.sigma hD j))).nodup
  rw [tband_cell_zero, Fin.castSucc_zero, tband_start, D.pairing.edge_edge]
  exact (mem_arc_of_mem_arcs hn hs.mem hs.mem' hs.ne (by simpa using B.leftT_mem _)
    (by simpa using hT)).1

lemma tband_left_top (hD : D.DipoleFree) (j : Fin B.m₃) :
    D.pairing.edge (B.y₁ (B.sigma hD j).castSucc) ∈ arc (D.cellDarts ((B.tband hD j).cell 0))
      ((B.tband hD j).y (Fin.succ 0)) (D.pairing.edge ((B.tband hD j).y (Fin.castSucc 0))) := by
  have hT := B.tband_y_one_mem hD j
  have hs := B.band₁.step (B.sigma hD j)
  have hn := (D.cellDarts_isBoundary (B.cell₁ (B.sigma hD j))).nodup
  rw [tband_cell_zero, Fin.castSucc_zero, tband_start, D.pairing.edge_edge]
  exact (mem_arc_of_mem_arcs hn hs.mem hs.mem' hs.ne (by simpa using B.leftT_mem _)
    (by simpa using hT)).2

lemma tband_right_bot (hD : D.DipoleFree) (j : Fin B.m₃) :
    B.y₃ j.succ ∈ arc (D.cellDarts ((B.tband hD j).cell (Fin.last _)))
      (D.pairing.edge ((B.tband hD j).y (Fin.last _).castSucc))
      ((B.tband hD j).y (Fin.last _).succ) := by
  have hT := B.tband_edge_last_mem hD j
  have hs := B.band₃.step j
  have hn := (D.cellDarts_isBoundary (B.cell₃ j)).nodup
  rw [tband_cell_last, Fin.succ_last, tband_last]
  exact (mem_arc_of_mem_arcs hn hs.mem hs.mem' hs.ne (by simpa using hT)
    (by simpa using B.rightT_mem j)).1

lemma tband_right_top (hD : D.DipoleFree) (j : Fin B.m₃) :
    D.pairing.edge (B.y₃ j.castSucc) ∈ arc (D.cellDarts ((B.tband hD j).cell (Fin.last _)))
      ((B.tband hD j).y (Fin.last _).succ)
      (D.pairing.edge ((B.tband hD j).y (Fin.last _).castSucc)) := by
  have hT := B.tband_edge_last_mem hD j
  have hs := B.band₃.step j
  have hn := (D.cellDarts_isBoundary (B.cell₃ j)).nodup
  rw [tband_cell_last, Fin.succ_last, tband_last]
  exact (mem_arc_of_mem_arcs hn hs.mem hs.mem' hs.ne (by simpa using hT)
    (by simpa using B.rightT_mem j)).2

lemma tband_first_tq (hD : D.DipoleFree) (j : Fin B.m₃) : IsTQCell D ((B.tband hD j).cell 0) := by
  rw [tband_cell_zero]
  exact isTQCell_of_isZDart_q (mRels_subset (S := S) ∅) (B.band₁.step _).mem' (B.band₁.isZ _)

lemma tband_last_tq (hD : D.DipoleFree) (j : Fin B.m₃) :
    IsTQCell D ((B.tband hD j).cell (Fin.last _)) := by
  rw [tband_cell_last]
  exact isTQCell_of_isZDart_q (mRels_subset (S := S) ∅) (B.band₃.step _).mem' (B.band₃.isZ _)

/-! ### The history -/

lemma filterMap_topArc (j : Fin B.m₃) :
    (FreeGroup.invRev (B.band₃.topArc j)).filterMap (thetaOf S) =
      [D.label (D.pairing.edge (B.rightT j))].filterMap (thetaOf S) := by
  have hl : FreeGroup.invRev (B.band₃.topArc j) =
      ((sideArc D B.cell₃ B.y₃ true j).map fun z => D.label (D.pairing.edge z)).reverse := by
    simp only [IsBand.topArc, FreeGroup.invRev, List.map_map]
    congr 1
    apply List.map_congr_left
    intro z _
    simp [D.paired, Function.comp, invLetter]
  rw [hl, List.filterMap_reverse, List.filterMap_map]
  have hn : (sideArc D B.cell₃ B.y₃ true j).Nodup := by
    simpa using arc_nodup _ (D.cellDarts_isBoundary (B.cell₃ j)).nodup _ _
  rw [filterMap_eq_of_unique hn (B.rightT_mem j)]
  · cases h : thetaOf S (D.label (D.pairing.edge (B.rightT j))) <;> simp [h]
  · intro z hz hne
    simp only [Function.comp]
    by_contra hc
    apply hne
    apply B.eq_rightT hz
    unfold IsZDart tLetters
    simp only [Set.mem_ofPred_eq]
    rw [D.paired] at hc
    revert hc
    simp only [invLetter]
    generalize D.label z = l
    rcases l with ⟨g, b⟩
    rcases g with q | a | t <;> simp [thetaOf, isT]

theorem history_eq_tband (hD : D.DipoleFree) :
    B.history = (List.ofFn fun j : Fin B.m₃ =>
      [D.label (D.pairing.edge ((B.tband hD j).y (Fin.last _)))].filterMap
        (thetaOf S)).flatten := by
  rw [B.history_eq_right (mRels_subset (S := S) ∅), right, thetaProj, topLabel_filterMap]
  congr 1
  congr 1
  funext j
  rw [filterMap_topArc, tband_last]

/-! ### Assembly -/

variable (B) in
/-- The gluing condition between consecutive maximal θ-bands `T_j` and `T_{j+1}`: every word
spelled by the trimmed bottom of `T_j` is spelled by the trimmed top of `T_{j+1}`. -/
def TbandGlue (hD : D.DipoleFree) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < B.m₃) (V : SMachineEmulation.Word Q Y),
    Spells S (trimQ S (B.tband hD ⟨j, by omega⟩).band.botLabel) V →
      Spells S (trimQ S (B.tband hD ⟨j + 1, hj⟩).band.topLabel) V

/-- **The θ-bands of a trapezium form a decomposition** as soon as consecutive bands glue. -/
theorem exists_decomp_of_glue (hD : D.DipoleFree) (hglue : B.TbandGlue hD) :
    Nonempty B.Decomp := by
  have hm := m₃_pos (B := B) hD
  let idx : Fin (B.m₃ - 1 + 1) → Fin B.m₃ := fun j => ⟨j.val, by have := j.isLt; omega⟩
  have hσ : ∀ j : Fin (B.m₃ - 1), (B.sigma hD (idx j.castSucc)).succ =
      (B.sigma hD (idx j.succ)).castSucc := by
    intro j
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_castSucc, sigma_val, idx]
  refine ⟨{
    n := B.m₃ - 1
    len := fun j => (B.tband hD (idx j)).len
    cell := fun j => (B.tband hD (idx j)).cell
    dart := fun j => (B.tband hD (idx j)).y
    band := fun j => (B.tband hD (idx j)).band
    first_tq := fun j => B.tband_first_tq hD (idx j)
    last_tq := fun j => B.tband_last_tq hD (idx j)
    glue := fun j V h => hglue j.val (by have := j.isLt; omega) V h
    left := fun j => B.y₁ (B.sigma hD (idx j.castSucc)).succ
    left_q := fun j => B.band₁.isZ _
    left_bot := fun j => B.tband_left_bot hD (idx j.castSucc)
    left_top := fun j => by
      rw [hσ j]
      exact B.tband_left_top hD (idx j.succ)
    right := fun j => B.y₃ (idx j.castSucc).succ
    right_q := fun j => B.band₃.isZ _
    right_bot := fun j => B.tband_right_bot hD (idx j.castSucc)
    right_top := fun j => by
      have e : (idx j.castSucc).succ = (idx j.succ).castSucc := Fin.ext (by simp [idx])
      rw [e]
      exact B.tband_right_top hD (idx j.succ)
    contour := by
      obtain ⟨k, hk⟩ := B.contour_label
      refine ⟨k, B.left, B.right, ?_⟩
      rw [hk]
      have h0 := trimQ_topLabel_tband_first (B := B) hD
      have hl := trimQ_botLabel_tband_last (B := B) hD
      exact congrArg₂ (fun a b => FreeGroup.invRev B.left ++ a ++ B.right ++ FreeGroup.invRev b)
        h0.symm hl.symm
    tbot_eq := trimQ_topLabel_tband_first (B := B) hD
    ttop_eq := trimQ_botLabel_tband_last (B := B) hD
    history_eq := by
      rw [history_eq_tband hD]
      unfold SpTrapezium.history
      simp only [thetaProj]
      rw [filterMap_ofFn_eq, List.ofFn_congr (show B.m₃ - 1 + 1 = B.m₃ by omega)]
      rfl }⟩

end TrapeziumBoundary

end SDiagram

end

end BurnsideDehn
