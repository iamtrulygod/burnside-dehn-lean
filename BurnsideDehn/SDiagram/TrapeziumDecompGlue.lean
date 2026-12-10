/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompCorridor

/-!
# Consecutive θ-bands of a trapezium glue

For a dipole-free diagram with the contour of a trapezium, consecutive maximal θ-bands `T_j` and
`T_{j+1}` glue: every word spelled by the trimmed bottom of `T_j` is spelled by the trimmed top of
`T_{j+1}` (`TrapeziumBoundary.tbandGlue`). The corridor between the two bands is a cycle of faces
whose inside contains no cell (every cell lies on a maximal θ-band), so its darts are paired among
themselves without crossings, and its `q`-darts are paired across the corridor (a `q`-edge with
both darts on one θ-band would give a `q`-band crossing it twice, or a `q`-annulus); the words of
the two sides then have a common reduct by tape cancellations
(`exists_tapeRed_corridor_ends`), and `IsTBand.spells_of_tapeRed` transfers spelling.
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

lemma mem_of_mem_arc' {xs : List D.Dart} {u v x : D.Dart} (hx : x ∈ arc xs u v) : x ∈ xs :=
  List.mem_rotate.mp (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset hx))

lemma corrFace_mem {L L' : ℕ} (c₁ : Fin (L + 1) → D.Cell) (c₂ : Fin (L' + 1) → D.Cell)
    (i : Fin (L + 1 + (L' + 1))) :
    (∃ a, corrFace D c₁ c₂ i = some (c₁ a)) ∨ ∃ b, corrFace D c₁ c₂ i = some (c₂ b) := by
  unfold corrFace
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma qfree_aux {xs : List D.Dart} (hn : xs.Nodup) {u v z z' x : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (hz' : z' ∈ arc xs v u) (honly : x = z ∨ x = z')
    (hx : x ∈ arc xs u v) : x = z :=
  honly.resolve_right fun h => not_mem_arc_of_mem_arc hn hu hv huv hx (h ▸ hz')

end Diagram

lemma invRev_flatten {α : Type*} (L : List (List (α × Bool))) :
    FreeGroup.invRev L.flatten = (L.reverse.map FreeGroup.invRev).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [FreeGroup.invRev_append, ih]

lemma flatten_ofFn_of_eq_zero {α : Type*} {n : ℕ} (F : Fin (n + 1) → List α) (h : n = 0) :
    (List.ofFn F).flatten = F 0 := by
  rw [List.ofFn_succ, List.flatten_cons, List.ofFn_eq_nil_iff.mpr h]
  simp

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-! ### Words read across cut sides -/

lemma trimQ_map_cut {Pre A Post : List D.Dart} {a b : D.Dart}
    (hPre : ∀ z ∈ Pre, ¬ D.IsZDart (qLetters S) z) (hPost : ∀ z ∈ Post, ¬ D.IsZDart (qLetters S) z)
    (ha : D.IsZDart (qLetters S) a) (hb : D.IsZDart (qLetters S) b) :
    trimQ S ((Pre ++ a :: (A ++ b :: Post)).map D.label) =
      D.label a :: (A.map D.label ++ [D.label b]) := by
  have e : (Pre ++ a :: (A ++ b :: Post)).map D.label =
      Pre.map D.label ++ (D.label a :: (A.map D.label ++ [D.label b])) ++ Post.map D.label := by
    simp
  rw [e]
  unfold trimQ
  apply trimBy_append
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    by_contra h
    exact hPre z hz (show isQ S (D.label z).1 = true by simpa using h)
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    by_contra h
    exact hPost z hz (show isQ S (D.label z).1 = true by simpa using h)
  · intro p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact ha
  · intro p hp
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)] at hp
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact hb

lemma trimQ_map_single {Pre Post : List D.Dart} {a : D.Dart}
    (hPre : ∀ z ∈ Pre, ¬ D.IsZDart (qLetters S) z) (hPost : ∀ z ∈ Post, ¬ D.IsZDart (qLetters S) z)
    (ha : D.IsZDart (qLetters S) a) :
    trimQ S ((Pre ++ a :: Post).map D.label) = [D.label a] := by
  have e : (Pre ++ a :: Post).map D.label = Pre.map D.label ++ [D.label a] ++ Post.map D.label := by
    simp
  rw [e]
  unfold trimQ
  apply trimBy_append
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    by_contra h
    exact hPre z hz (show isQ S (D.label z).1 = true by simpa using h)
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    by_contra h
    exact hPost z hz (show isQ S (D.label z).1 = true by simpa using h)
  · intro p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact ha
  · intro p hp
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact ha

/-- Members of a cut arc lie on the arc and differ from the cut point. -/
lemma mem_cut_left {xs : List D.Dart} (hn : xs.Nodup) {u v z x : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (hz : z ∈ arc xs u v) (hx : x ∈ arc xs u z) :
    x ∈ arc xs u v ∧ x ≠ z := by
  rw [arc_split hn hu hv huv hz]
  exact ⟨List.mem_append_left _ hx, (mem_arc hu hn hx).2.2⟩

lemma mem_cut_right {xs : List D.Dart} (hn : xs.Nodup) {u v z x : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (hz : z ∈ arc xs u v) (hx : x ∈ arc xs z v) :
    x ∈ arc xs u v ∧ x ≠ z := by
  have hz' := (mem_arc hu hn hz).1
  rw [arc_split hn hu hv huv hz]
  exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hx), (mem_arc hz' hn hx).2.1⟩

/-! ### Reversed bands -/

namespace CBand

/-- The sides of the reversed band. -/
lemma sideArc_reverse (T : CBand S D) (i : Fin (T.len + 1)) :
    sideArc D (fun i => T.cell i.rev) (fun i => D.pairing.edge (T.y i.rev)) false i =
      sideArc D T.cell T.y true i.rev := by
  simp only [sideArc_false, sideArc_true]
  rw [D.pairing.edge_edge, Fin.rev_castSucc, Fin.rev_succ]

lemma topLabel_eq_invRev (T : CBand S D) :
    T.band.topLabel = FreeGroup.invRev T.band.reverse.botLabel := by
  have h : List.ofFn T.band.reverse.botArc = (List.ofFn T.band.topArc).reverse := by
    rw [← ofFn_comp_rev]
    congr 1
    funext i
    simp only [IsBand.botArc, IsBand.topArc]
    rw [D.pairing.edge_edge, Fin.rev_castSucc, Fin.rev_succ]
  unfold IsBand.topLabel IsBand.botLabel
  rw [invRev_flatten, h, List.reverse_reverse, List.map_ofFn]
  rfl

end CBand

/-! ### No `q`-edge has both darts on one θ-band -/

theorem tband_no_q_pair (hD : D.DipoleFree) {m : ℕ} {cell : Fin m → D.Cell}
    {y : Fin (m + 1) → D.Dart} (hT : IsTBand D m cell y) {a b : Fin m} {x : D.Dart}
    (hx : x ∈ D.cellDarts (cell a)) (hex : D.pairing.edge x ∈ D.cellDarts (cell b))
    (hq : D.IsZDart (qLetters S) x) : False := by
  have hP := mRels_subset (S := S) ∅
  have hq' : D.IsZDart (qLetters S) (D.pairing.edge x) := isZDart_edge.mpr hq
  have hca := forall_isBandCell_q hP (cell a) x hx hq
  have hcb := forall_isBandCell_q hP (cell b) _ hex hq'
  have hxa : D.pairing.edge (D.pairing.edge x) ∈ D.cellDarts (cell a) := by
    rw [D.pairing.edge_edge]
    exact hx
  by_cases hab : a = b
  · subst hab
    obtain ⟨y', hy'⟩ := hca.exists_step hxa hq'
    have hy'e : y' = D.pairing.edge x := by
      rcases hy'.only _ hex hq' with h | h
      · rw [D.pairing.edge_edge] at h
        exact absurd h (D.pairing.edge_ne x)
      · exact h.symm
    subst hy'e
    apply no_qAnnulus_of_dipoleFree' hD 1 (fun _ => cell a) (fun _ => D.pairing.edge x)
    refine ⟨⟨fun _ => hq', fun _ => hy', fun i j _ => ?_⟩, by omega, rfl⟩
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · obtain ⟨y0, hy0⟩ := hcb.exists_step_left hex hq'
    obtain ⟨y2, hy2⟩ := hca.exists_step hxa hq'
    have hQ : IsQBand D 2 ![cell b, cell a] ![y0, D.pairing.edge x, y2] := by
      refine ⟨fun i => ?_, fun i => ?_, fun i j h => ?_⟩
      · fin_cases i
        · exact hy0.isZ
        · exact hq'
        · exact hy2.isZ'
      · fin_cases i
        · exact hy0
        · exact hy2
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (hT.injective h) (Ne.symm hab)
        · exact absurd (hT.injective h) hab
        · rfl
    exact hab (tBand_qBand_cross_at_most_once_of_dipoleFree hD hT hQ (i := b) (j := 0)
      (i' := a) (j' := 1) rfl rfl).symm

namespace TrapeziumBoundary

variable {B : TrapeziumBoundary S D}

/-! ### The `q`-darts on the end cells of a θ-band -/

lemma qfree_first_bot (hD : D.DipoleFree) (j : Fin B.m₃) {x : D.Dart}
    (hx : x ∈ sideArc D (B.tband hD j).cell (B.tband hD j).y false 0)
    (hq : D.IsZDart (qLetters S) x) : x = B.y₁ (B.sigma hD j).succ := by
  have hs := (B.tband hD j).band.step 0
  have hn := (D.cellDarts_isBoundary ((B.tband hD j).cell 0)).nodup
  have hmem : x ∈ D.cellDarts (B.cell₁ (B.sigma hD j)) := by
    rw [← tband_cell_zero]
    exact (mem_arc hs.mem hn hx).1
  exact qfree_aux hn hs.mem hs.mem' hs.ne (B.tband_left_top hD j)
    ((B.band₁.step _).only x hmem hq).symm hx

lemma qfree_first_top (hD : D.DipoleFree) (j : Fin B.m₃) {x : D.Dart}
    (hx : x ∈ sideArc D (B.tband hD j).cell (B.tband hD j).y true 0)
    (hq : D.IsZDart (qLetters S) x) : x = D.pairing.edge (B.y₁ (B.sigma hD j).castSucc) := by
  have hs := (B.tband hD j).band.step 0
  have hn := (D.cellDarts_isBoundary ((B.tband hD j).cell 0)).nodup
  have hmem : x ∈ D.cellDarts (B.cell₁ (B.sigma hD j)) := by
    rw [← tband_cell_zero]
    exact (mem_arc hs.mem' hn hx).1
  exact qfree_aux hn hs.mem' hs.mem hs.ne.symm (B.tband_left_bot hD j)
    ((B.band₁.step _).only x hmem hq) hx

lemma qfree_last_bot (hD : D.DipoleFree) (j : Fin B.m₃) {x : D.Dart}
    (hx : x ∈ sideArc D (B.tband hD j).cell (B.tband hD j).y false (Fin.last _))
    (hq : D.IsZDart (qLetters S) x) : x = B.y₃ j.succ := by
  have hs := (B.tband hD j).band.step (Fin.last _)
  have hn := (D.cellDarts_isBoundary ((B.tband hD j).cell (Fin.last _))).nodup
  have hmem : x ∈ D.cellDarts (B.cell₃ j) := by
    rw [← tband_cell_last]
    exact (mem_arc hs.mem hn hx).1
  exact qfree_aux hn hs.mem hs.mem' hs.ne (B.tband_right_top hD j)
    ((B.band₃.step _).only x hmem hq).symm hx

lemma qfree_last_top (hD : D.DipoleFree) (j : Fin B.m₃) {x : D.Dart}
    (hx : x ∈ sideArc D (B.tband hD j).cell (B.tband hD j).y true (Fin.last _))
    (hq : D.IsZDart (qLetters S) x) : x = D.pairing.edge (B.y₃ j.castSucc) := by
  have hs := (B.tband hD j).band.step (Fin.last _)
  have hn := (D.cellDarts_isBoundary ((B.tband hD j).cell (Fin.last _))).nodup
  have hmem : x ∈ D.cellDarts (B.cell₃ j) := by
    rw [← tband_cell_last]
    exact (mem_arc hs.mem' hn hx).1
  exact qfree_aux hn hs.mem' hs.mem hs.ne.symm (B.tband_right_bot hD j)
    ((B.band₃.step _).only x hmem hq) hx

/-! ### The trimmed sides of a θ-band, cut at the corners -/

theorem trimQ_botLabel_cut (hD : D.DipoleFree) (j : Fin B.m₃) (hL : 0 < (B.tband hD j).len) :
    trimQ S (B.tband hD j).band.botLabel = D.label (B.y₁ (B.sigma hD j).succ) ::
      ((List.ofFn (segArc D (B.tband hD j).cell (B.tband hD j).y (B.y₁ (B.sigma hD j).succ)
        (B.y₃ j.succ))).flatten.map D.label ++ [D.label (B.y₃ j.succ)]) := by
  have hl := B.tband_left_bot hD j
  have hr := B.tband_right_bot hD j
  have hs0 := (B.tband hD j).band.step 0
  have hsl := (B.tband hD j).band.step (Fin.last _)
  have hn0 := (D.cellDarts_isBoundary ((B.tband hD j).cell 0)).nodup
  have hnl := (D.cellDarts_isBoundary ((B.tband hD j).cell (Fin.last _))).nodup
  rw [IsBand.botLabel_eq]
  change trimQ S ((List.ofFn fun a =>
    sideArc D (B.tband hD j).cell (B.tband hD j).y false a).flatten.map D.label) = _
  rw [(B.tband hD j).band.flatten_sideArc_false hL hl hr]
  apply trimQ_map_cut
  · intro z hz hq
    obtain ⟨h1, h2⟩ := mem_cut_left hn0 hs0.mem hs0.mem' hs0.ne hl hz
    exact h2 (B.qfree_first_bot hD j h1 hq)
  · intro z hz hq
    obtain ⟨h1, h2⟩ := mem_cut_right hnl hsl.mem hsl.mem' hsl.ne hr hz
    exact h2 (B.qfree_last_bot hD j h1 hq)
  · exact B.band₁.isZ _
  · exact B.band₃.isZ _

theorem trimQ_topLabel_cut (hD : D.DipoleFree) (j : Fin B.m₃) (hL : 0 < (B.tband hD j).len) :
    trimQ S (B.tband hD j).band.topLabel = D.label (B.y₁ (B.sigma hD j).castSucc) ::
      (FreeGroup.invRev ((List.ofFn (segArc D (fun i => (B.tband hD j).cell i.rev)
        (fun i => D.pairing.edge ((B.tband hD j).y i.rev))
        (D.pairing.edge (B.y₃ j.castSucc))
          (D.pairing.edge (B.y₁ (B.sigma hD j).castSucc)))).flatten.map D.label) ++
        [D.label (B.y₃ j.castSucc)]) := by
  have hl : D.pairing.edge (B.y₁ (B.sigma hD j).castSucc) ∈
      sideArc D (fun i => (B.tband hD j).cell i.rev)
        (fun i => D.pairing.edge ((B.tband hD j).y i.rev)) false (Fin.last _) := by
    rw [CBand.sideArc_reverse, Fin.rev_last]
    exact B.tband_left_top hD j
  have hr : D.pairing.edge (B.y₃ j.castSucc) ∈
      sideArc D (fun i => (B.tband hD j).cell i.rev)
        (fun i => D.pairing.edge ((B.tband hD j).y i.rev)) false 0 := by
    rw [CBand.sideArc_reverse, Fin.rev_zero]
    exact B.tband_right_top hD j
  have hR := (B.tband hD j).band.reverse
  have hs0 := hR.step 0
  have hsl := hR.step (Fin.last _)
  have hn0 := (D.cellDarts_isBoundary ((B.tband hD j).cell (Fin.rev 0))).nodup
  have hnl := (D.cellDarts_isBoundary ((B.tband hD j).cell (Fin.rev (Fin.last _)))).nodup
  rw [CBand.topLabel_eq_invRev, trimQ_invRev, IsBand.botLabel_eq]
  change FreeGroup.invRev (trimQ S ((List.ofFn fun a =>
    sideArc D (fun i => (B.tband hD j).cell i.rev)
      (fun i => D.pairing.edge ((B.tband hD j).y i.rev)) false a).flatten.map D.label)) = _
  rw [hR.flatten_sideArc_false hL hr hl]
  rw [trimQ_map_cut]
  · simp [FreeGroup.invRev, D.paired, invLetter]
  · intro z hz hq
    obtain ⟨h1, h2⟩ := mem_cut_left hn0 hs0.mem hs0.mem' hs0.ne hr hz
    have h1' : z ∈ sideArc D (fun i => (B.tband hD j).cell i.rev)
        (fun i => D.pairing.edge ((B.tband hD j).y i.rev)) false 0 := h1
    rw [CBand.sideArc_reverse, Fin.rev_zero] at h1'
    exact h2 (B.qfree_last_top hD j h1' hq)
  · intro z hz hq
    obtain ⟨h1, h2⟩ := mem_cut_right hnl hsl.mem hsl.mem' hsl.ne hl hz
    have h1' : z ∈ sideArc D (fun i => (B.tband hD j).cell i.rev)
        (fun i => D.pairing.edge ((B.tband hD j).y i.rev)) false (Fin.last _) := h1
    rw [CBand.sideArc_reverse, Fin.rev_last] at h1'
    exact h2 (B.qfree_first_top hD j h1' hq)
  · exact isZDart_edge.mpr (B.band₃.isZ _)
  · exact isZDart_edge.mpr (B.band₁.isZ _)

end TrapeziumBoundary

end SDiagram

end

end BurnsideDehn
