/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliTheta

/-!
# Cycles of cells

A *cycle of cells* is a cyclic sequence of distinct cells `cell 0, …, cell (k-1)` together with
darts `g i` of `cell i` whose reverse `edge (g i)` lies in the next cell: a simple closed path in
the dual map (`IsCellCycle.dualPath`). Annuli are cycles of cells; so is the closed path made of a
segment of an annulus and a band joining two of its cells (`bigon_isCellCycle`), which is the
situation of a θ-band inside a q-annulus.

For a cycle of cells, the darts of `cell i` between the incoming dart `inDart D g i` and the
outgoing dart `g i` lie on side `false` of the dual path, those between `g i` and the incoming dart
on side `true` (`IsCellCycle.side_cycleArc`), and a cell off the cycle lies on one side
(`IsCellCycle.components_of_not_mem`).

## Main results

* `BurnsideDehn.Diagram.arc_cyclic`: the cyclic order of three darts of a face.
* `BurnsideDehn.Diagram.IsCellCycle.side_cycleArc`: the two sides of a cycle of cells.
* `BurnsideDehn.Diagram.IsAnnulus.edge_mem_cases`: a dart on the inner side of an annulus, off the
  annulus, is paired with a dart of a cell inside or of the inner side of a cell of the annulus.
* `BurnsideDehn.Diagram.bigon_isCellCycle`: an annulus segment and a band joining its two ends form
  a cycle of cells.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u

noncomputable section

lemma val_finRotate_symm_of_pos {k : ℕ} (i : Fin k) (hi : 0 < i.val) :
    ((finRotate k).symm i).val = i.val - 1 := by
  set j := (finRotate k).symm i
  have h : finRotate k j = i := Equiv.apply_symm_apply _ _
  have hv := val_finRotate j
  rw [h] at hv
  have hj := j.isLt
  rcases Nat.lt_or_ge (j.val + 1) k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv
    omega
  · have h2 : j.val + 1 = k := by omega
    rw [h2, Nat.mod_self] at hv
    omega

lemma val_finRotate_symm_zero {k : ℕ} (i : Fin k) (hi : i.val = 0) :
    ((finRotate k).symm i).val = k - 1 := by
  set j := (finRotate k).symm i
  have h : finRotate k j = i := Equiv.apply_symm_apply _ _
  have hv := val_finRotate j
  rw [h] at hv
  have hj := j.isLt
  rcases Nat.lt_or_ge (j.val + 1) k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv
    omega
  · omega

lemma finRotate_pow_succ_apply {m : ℕ} (a : Fin m) (j : ℕ) :
    (finRotate m ^ (j + 1)) a = finRotate m ((finRotate m ^ j) a) := by
  rw [pow_succ', Perm.mul_apply]

lemma finRotate_pow_injOn {m : ℕ} (a : Fin m) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : (finRotate m ^ i) a = (finRotate m ^ j) a) : i = j := by
  have h' := congrArg Fin.val h
  rw [val_finRotate_pow, val_finRotate_pow] at h'
  exact mod_inj_of_lt hi hj h'

lemma exists_finRotate_pow_eq {m : ℕ} (a e : Fin m) : ∃ j < m, (finRotate m ^ j) a = e := by
  have ha := a.isLt
  have he := e.isLt
  refine ⟨(e.val + m - a.val) % m, Nat.mod_lt _ (by omega), Fin.ext ?_⟩
  rw [val_finRotate_pow, Nat.add_mod_mod, show a.val + (e.val + m - a.val) = e.val + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt he]

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-! ### Arcs and cyclic order -/

lemma arc_eq_of_rotate {xs : List D.Dart} (hn : xs.Nodup) {n : ℕ} {u v : D.Dart}
    {L₁ L₂ : List D.Dart} (h : xs.rotate n = u :: (L₁ ++ v :: L₂)) : arc xs u v = L₁ := by
  have hu : u ∈ xs := List.mem_rotate.mp (by rw [h]; exact List.mem_cons_self)
  have hnr : (u :: (L₁ ++ v :: L₂)).Nodup := by rw [← h]; exact List.nodup_rotate.mpr hn
  have hvL : v ∉ L₁ := fun hv =>
    (List.nodup_append.mp (List.nodup_cons.mp hnr).2).2.2 v hv v List.mem_cons_self rfl
  have hrot : xs.rotate (xs.idxOf u) = xs.rotate n := by
    apply rotate_eq_of_head?_eq hn (a := u)
    · rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hu), List.getElem?_idxOf hu]
    · rw [h]
      rfl
  rw [arc, hrot, h, List.drop_one, List.tail_cons, List.takeWhile_append_of_pos]
  · simp
  · intro a ha
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    exact hvL ha

/-- **Cyclic order.** If `d` lies strictly between `u` and `v` on a face, then `v` lies strictly
between `d` and `u`, and `u` strictly between `v` and `d`. -/
lemma arc_cyclic {xs : List D.Dart} (hn : xs.Nodup) {u v d : D.Dart} (hu : u ∈ xs) (hv : v ∈ xs)
    (huv : u ≠ v) (hd : d ∈ arc xs u v) : v ∈ arc xs d u ∧ u ∈ arc xs v d := by
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hd
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  have hr' := rotate_idxOf_eq_arc hn hv hu huv.symm
  rw [hA] at hr hr'
  constructor
  · have h1 : xs.rotate (xs.idxOf u + (A₁.length + 1)) =
        d :: ((A₂ ++ v :: arc xs v u) ++ u :: A₁) := by
      rw [← List.rotate_rotate, hr]
      have e : u :: (A₁ ++ d :: A₂ ++ v :: arc xs v u) =
          (u :: A₁) ++ (d :: (A₂ ++ v :: arc xs v u)) := by simp
      rw [e, show A₁.length + 1 = (u :: A₁).length from rfl, List.rotate_append_length_eq]
      simp
    rw [arc_eq_of_rotate hn h1]
    simp
  · have h2 : xs.rotate (xs.idxOf v) = v :: ((arc xs v u ++ u :: A₁) ++ d :: A₂) := by
      rw [hr']
      simp
    rw [arc_eq_of_rotate hn h2]
    simp

/-! ### Words with exactly one letter of a kind, on a list of darts -/

/-- On a list of darts whose word has exactly one `κ`-letter, the `κ`-dart is unique. -/
lemma OneOf.eq_of_mem {κ : X → Bool} {A : List D.Dart} (h : OneOf κ (A.map D.label))
    {z z' : D.Dart} (hz : z ∈ A) (hz' : z' ∈ A) (hκ : κ (D.label z).1 = true)
    (hκ' : κ (D.label z').1 = true) : z = z' := by
  obtain ⟨ℓ, hℓ⟩ := h
  have hds : (A.filter (fun d => κ (D.label d).1)).map D.label = [ℓ] := by
    rw [← hℓ, List.filter_map]
    rfl
  obtain ⟨d, l, hl, -, hl'⟩ := List.map_eq_cons_iff.mp hds
  rw [List.map_eq_nil_iff] at hl'
  subst hl'
  have h1 : z ∈ A.filter (fun d => κ (D.label d).1) := List.mem_filter.mpr ⟨hz, hκ⟩
  have h2 : z' ∈ A.filter (fun d => κ (D.label d).1) := List.mem_filter.mpr ⟨hz', hκ'⟩
  rw [hl, List.mem_singleton] at h1 h2
  rw [h1, h2]

/-- On a list of darts whose word has exactly one `κ`-letter, there is a `κ`-dart. -/
lemma OneOf.exists_mem {κ : X → Bool} {A : List D.Dart} (h : OneOf κ (A.map D.label)) :
    ∃ z ∈ A, κ (D.label z).1 = true := by
  obtain ⟨ℓ, hℓ⟩ := h
  have hm : ℓ ∈ (A.map D.label).filter (fun p => κ p.1) := by
    rw [hℓ]
    exact List.mem_singleton_self _
  rw [List.mem_filter] at hm
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm.1
  exact ⟨z, hz, hm.2⟩

/-! ### Cycles of cells -/

variable (D) in
/-- A cycle of cells: distinct cells `cell i` and darts `g i ∈ cell i` with `edge (g i)` in the
next cell, no dart `g i` being the reverse of a dart `g j`. -/
structure IsCellCycle (k : ℕ) (cell : Fin k → D.Cell) (g : Fin k → D.Dart) : Prop where
  pos : 0 < k
  mem : ∀ i, g i ∈ D.cellDarts (cell i)
  mem_edge : ∀ i, D.pairing.edge (g i) ∈ D.cellDarts (cell (finRotate k i))
  injective : Function.Injective cell
  edge_ne : ∀ i j, D.pairing.edge (g i) ≠ g j

variable {k : ℕ} {cell : Fin k → D.Cell} {g : Fin k → D.Dart}

/-- A cycle of cells is a simple closed path in the dual map. -/
theorem IsCellCycle.dualPath (hC : D.IsCellCycle k cell g) :
    SimpleClosedPath (dual D.pairing) k g where
  pos := hC.pos
  step := by
    intro i
    rw [dual_vertex]
    exact (D.cellDarts_isBoundary _).sameCycle (hC.mem_edge i) (hC.mem _)
  simple := by
    intro i j h
    rw [dual_vertex] at h
    have h1 := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hC.mem i) h
    exact hC.injective (D.cell_eq_of_mem _ _ _ h1 (hC.mem j))
  edge_ne := hC.edge_ne

variable (D) in
/-- The dart by which a cycle of cells enters its `i`-th cell. -/
def inDart (g : Fin k → D.Dart) (i : Fin k) : D.Dart :=
  D.pairing.edge (g ((finRotate k).symm i))

lemma IsCellCycle.mem_inDart (hC : D.IsCellCycle k cell g) (i : Fin k) :
    inDart D g i ∈ D.cellDarts (cell i) := by
  have h := hC.mem_edge ((finRotate k).symm i)
  rwa [Equiv.apply_symm_apply] at h

variable (D) in
/-- The darts of the `i`-th cell of a cycle on its side `s`: from the incoming to the outgoing dart
for `s = false`, from the outgoing to the incoming dart for `s = true`. -/
def cycleArc (cell : Fin k → D.Cell) (g : Fin k → D.Dart) (s : Bool) (i : Fin k) :
    List D.Dart :=
  bif s then arc (D.cellDarts (cell i)) (g i) (inDart D g i)
  else arc (D.cellDarts (cell i)) (inDart D g i) (g i)

@[simp] lemma cycleArc_false (i : Fin k) :
    cycleArc D cell g false i = arc (D.cellDarts (cell i)) (inDart D g i) (g i) := rfl

@[simp] lemma cycleArc_true (i : Fin k) :
    cycleArc D cell g true i = arc (D.cellDarts (cell i)) (g i) (inDart D g i) := rfl

/-- A dart of a cell of a cycle other than its two darts on the cycle is not on the cycle. -/
lemma IsCellCycle.not_path (hC : D.IsCellCycle k cell g) {i : Fin k} {x : D.Dart}
    (hx : x ∈ D.cellDarts (cell i)) (hxu : x ≠ inDart D g i) (hxv : x ≠ g i) :
    (∀ j, g j ≠ x) ∧ ∀ j, D.pairing.edge (g j) ≠ x := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hji := hC.injective (D.cell_eq_of_mem _ _ _ (hj ▸ hC.mem j) hx)
    subst hji
    exact hxv hj.symm
  · have hji := hC.injective (D.cell_eq_of_mem _ _ _ (hj ▸ hC.mem_edge j) hx)
    apply hxu
    rw [← hj, inDart, ← hji, Equiv.symm_apply_apply]

/-- The darts of a cell off the cycle are not on the cycle. -/
lemma IsCellCycle.not_path_of_not_mem (hC : D.IsCellCycle k cell g) {c : D.Cell}
    (hc : ∀ i, cell i ≠ c) {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    (∀ j, g j ≠ x) ∧ ∀ j, D.pairing.edge (g j) ≠ x := by
  refine ⟨fun j hj => hc j (D.cell_eq_of_mem _ _ _ (hj ▸ hC.mem j) hx), fun j hj => ?_⟩
  exact hc _ (D.cell_eq_of_mem _ _ _ (hj ▸ hC.mem_edge j) hx)

lemma IsCellCycle.mem_cycleArc (hC : D.IsCellCycle k cell g) {s : Bool} {i : Fin k}
    {x : D.Dart} (hx : x ∈ cycleArc D cell g s i) :
    x ∈ D.cellDarts (cell i) ∧ x ≠ inDart D g i ∧ x ≠ g i := by
  have hn := (D.cellDarts_isBoundary (cell i)).nodup
  cases s
  · exact mem_arc (hC.mem_inDart i) hn hx
  · obtain ⟨h1, h2, h3⟩ := mem_arc (hC.mem i) hn hx
    exact ⟨h1, h3, h2⟩

/-- Away from the cycle, crossing an edge keeps the side. -/
lemma IsCellCycle.components_edge (hC : D.IsCellCycle k cell g) {x : D.Dart}
    (hg : ∀ j, g j ≠ x) (he : ∀ j, D.pairing.edge (g j) ≠ x) :
    (cut hC.dualPath).components (Sum.inl x) (Sum.inl (D.pairing.edge x)) :=
  cut_components_edge_other hC.dualPath (M := dual D.pairing) hg he

/-- A cell off the cycle lies on one side of it. -/
lemma IsCellCycle.components_of_not_mem (hC : D.IsCellCycle k cell g) {c : D.Cell}
    (hc : ∀ i, cell i ≠ c) {x z : D.Dart} (hx : x ∈ D.cellDarts c) (hz : z ∈ D.cellDarts c) :
    (cut hC.dualPath).components (Sum.inl x) (Sum.inl z) := by
  have hoff : ∀ j, ¬ (dual D.pairing).vertex.SameCycle x (g j) := by
    intro j h
    rw [dual_vertex] at h
    have hm := (D.cellDarts_isBoundary c).mem_of_sameCycle hx h
    exact hc j (D.cell_eq_of_mem _ _ _ (hC.mem j) hm)
  exact cut_components_of_sameCycle hC.dualPath hoff (by
    rw [dual_vertex]
    exact (D.cellDarts_isBoundary c).sameCycle hx hz)

/-- **The sides of a cycle of cells.** The darts of `cell i` from the incoming to the outgoing dart
lie on side `false`, those from the outgoing to the incoming dart on side `true`. -/
theorem IsCellCycle.side_cycleArc (hC : D.IsCellCycle k cell g) (s : Bool) (i : Fin k)
    {x : D.Dart} (hx : x ∈ cycleArc D cell g s i) : Side hC.dualPath s (Sum.inl x) := by
  have hn := (D.cellDarts_isBoundary (cell i)).nodup
  have hu := hC.mem_inDart i
  have hv := hC.mem i
  have huv : inDart D g i ≠ g i := hC.edge_ne _ _
  have hmove : ∀ s z, z ∈ D.cellDarts (cell i) → z ≠ inDart D g i → z ≠ g i →
      Side hC.dualPath s (Sum.inl (D.pairing.face z)) → Side hC.dualPath s (Sum.inl z) := by
    intro s z hz hzu hzv h
    obtain ⟨hg, he⟩ := hC.not_path hz hzu hzv
    have h1 : (cut hC.dualPath).components (Sum.inl z) (Sum.inl (D.pairing.face z)) := by
      have h2 : (cut hC.dualPath).vertex (Sum.inl z) = Sum.inl (D.pairing.face z) := by
        rw [cut_vertex, Perm.mul_apply, perm_inl_other (M := dual D.pairing) hg he]
        change Sum.inl ((dual D.pairing).vertex z) = _
        rw [dual_vertex]
      have h3 := (cut hC.dualPath).vertex_le_components
        (SameCycle.rfl (x := (Sum.inl z : D.Dart ⊕ Bool × Fin k))).apply_right
      rwa [h2] at h3
    exact (side_iff_of_components _ h1).mpr h
  cases s
  · have hb : IsBoundary D.pairing.face ([inDart D g i] ++
        arc (D.cellDarts (cell i)) (inDart D g i) (g i) ++
          g i :: arc (D.cellDarts (cell i)) (g i) (inDart D g i)) := by
      have h := (D.cellDarts_isBoundary (cell i)).rotate
        ((D.cellDarts (cell i)).idxOf (inDart D g i))
      rw [rotate_idxOf_eq_arc hn hu hv huv] at h
      simpa using h
    have hgs : Side hC.dualPath false (Sum.inl (g i)) :=
      (side_iff_of_components _ (cut_components_g hC.dualPath i)).mpr
        ((side_inr_iff _ dual_genusZero' _ _ _).mpr rfl)
    refine forall_of_chain (p := fun z => Side hC.dualPath false (Sum.inl z)) hgs _ _ hb ?_ x hx
    intro z hz
    obtain ⟨hzm, hzu, hzv⟩ := mem_arc hu hn hz
    exact hmove false z hzm hzu hzv
  · have hb : IsBoundary D.pairing.face ([g i] ++
        arc (D.cellDarts (cell i)) (g i) (inDart D g i) ++
          inDart D g i :: arc (D.cellDarts (cell i)) (inDart D g i) (g i)) := by
      have h := (D.cellDarts_isBoundary (cell i)).rotate ((D.cellDarts (cell i)).idxOf (g i))
      rw [rotate_idxOf_eq_arc hn hv hu huv.symm] at h
      simpa using h
    have hus : Side hC.dualPath true (Sum.inl (inDart D g i)) :=
      (side_iff_of_components _ (cut_components_edge hC.dualPath ((finRotate k).symm i))).mpr
        ((side_inr_iff _ dual_genusZero' _ _ _).mpr rfl)
    refine forall_of_chain (p := fun z => Side hC.dualPath true (Sum.inl z)) hus _ _ hb ?_ x hx
    intro z hz
    obtain ⟨hzm, hzv, hzu⟩ := mem_arc hv hn hz
    exact hmove true z hzm hzu hzv

/-! ### Leaving the inside of an annulus -/

variable {Z : Set X} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- The darts of a cell inside an annulus are not on the annulus. -/
lemma IsAnnulus.not_path_of_cellInside (hA : D.IsAnnulus Z m cell y) {s : Bool} {c : D.Cell}
    (hc : CellInside hA s c) {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    (∀ j : Fin m, y j.succ ≠ x) ∧ ∀ j : Fin m, D.pairing.edge (y j.succ) ≠ x := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := D.cell_eq_of_mem _ _ _ (hj ▸ (hA.1.step j).mem') hx
    exact hA.not_cellInside_cell s j (this ▸ hc)
  · have hm : D.pairing.edge (y j.succ) ∈ D.cellDarts (cell (finRotate m j)) := by
      rw [hA.y_succ_eq]
      exact (hA.1.step _).mem
    have := D.cell_eq_of_mem _ _ _ (hj ▸ hm) hx
    exact hA.not_cellInside_cell s _ (this ▸ hc)

/-- **Leaving the inside of an annulus.** A dart on the inner side `s` of an annulus, not on the
annulus and not a `Z`-dart, is paired with a dart of a cell inside the annulus or with a dart on
the `s`-side of a cell of the annulus. -/
theorem IsAnnulus.edge_mem_cases (hA : D.IsAnnulus Z m cell y) {s : Bool} (hs : InnerSide hA s)
    {x : D.Dart} (hxs : Side hA.dualPath s (Sum.inl x)) (hg : ∀ j : Fin m, y j.succ ≠ x)
    (he : ∀ j : Fin m, D.pairing.edge (y j.succ) ≠ x) (hxZ : ¬ D.IsZDart Z x) :
    (∃ c, CellInside hA s c ∧ D.pairing.edge x ∈ D.cellDarts c) ∨
      ∃ j, D.pairing.edge x ∈ sideArc D cell y s j := by
  have h1 := cut_components_edge_other hA.dualPath (M := dual D.pairing) hg he
  have h2 : Side hA.dualPath s (Sum.inl (D.pairing.edge x)) :=
    (side_iff_of_components _ h1).mp hxs
  have hno : D.pairing.edge x ∉ D.outside := fun hm => hs _ hm h2
  obtain ⟨c', hc'⟩ := D.exists_cell _ hno
  by_cases hcell : ∃ j, cell j = c'
  · obtain ⟨j, rfl⟩ := hcell
    right
    have hstj := hA.1.step j
    have hnj := (D.cellDarts_isBoundary (cell j)).nodup
    have hneZ : ¬ D.IsZDart Z (D.pairing.edge x) := fun h => hxZ (isZDart_edge.mp h)
    have hu : D.pairing.edge x ≠ D.pairing.edge (y j.castSucc) := fun h =>
      hneZ (h ▸ isZDart_edge.mpr hstj.isZ)
    have hv : D.pairing.edge x ≠ y j.succ := fun h => hneZ (h ▸ hstj.isZ')
    refine ⟨j, ?_⟩
    rcases mem_arc_or hnj hstj.mem hstj.mem' hstj.ne hc' hu hv with h | h
    · have h3 := hA.side_sideArc false j (x := D.pairing.edge x) h
      cases s
      · exact h
      · exact (not_side_both hA.dualPath dual_genusZero' h3 h2).elim
    · have h3 := hA.side_sideArc true j (x := D.pairing.edge x) h
      cases s
      · exact (not_side_both hA.dualPath dual_genusZero' h3 h2).elim
      · exact h
  · push Not at hcell
    left
    refine ⟨c', ?_, hc'⟩
    have hoff : ∀ j, ¬ (dual D.pairing).vertex.SameCycle (D.pairing.edge x) (y (Fin.succ j)) := by
      intro j h
      rw [dual_vertex] at h
      have hm := (D.cellDarts_isBoundary c').mem_of_sameCycle hc' h
      exact hcell j (D.cell_eq_of_mem _ _ _ (hA.1.step j).mem' hm)
    intro z hz
    have h3 := cut_components_of_sameCycle hA.dualPath (z' := z) hoff (by
      rw [dual_vertex]
      exact (D.cellDarts_isBoundary c').sameCycle hc' hz)
    exact (side_iff_of_components _ h3).mp h2

/-! ### An annulus segment closed up by a band -/

section Bigon

variable {Z₁ Z₂ : Set X} {n : ℕ} {cT : Fin (n + 2) → D.Cell} {yT : Fin (n + 3) → D.Dart}

/-- The cells of a band, indexed by natural numbers. -/
def bandCellN (cT : Fin (n + 2) → D.Cell) (p : ℕ) : D.Cell :=
  if h : p < n + 2 then cT ⟨p, h⟩ else cT 0

/-- The darts of a band, indexed by natural numbers. -/
def bandDartN (yT : Fin (n + 3) → D.Dart) (p : ℕ) : D.Dart :=
  if h : p < n + 3 then yT ⟨p, h⟩ else yT 0

lemma bandCellN_eq (p : ℕ) (hp : p < n + 2) : bandCellN cT p = cT ⟨p, hp⟩ := dite_eq_left hp

lemma bandDartN_eq (p : ℕ) (hp : p < n + 3) : bandDartN yT p = yT ⟨p, hp⟩ := dite_eq_left hp

lemma IsBand.stepN (hT : D.IsBand Z₂ (n + 2) cT yT) (p : ℕ) (hp : p < n + 2) :
    D.BandStep Z₂ (bandCellN cT p) (bandDartN yT p) (bandDartN yT (p + 1)) := by
  rw [bandCellN_eq p hp, bandDartN_eq p (by omega), bandDartN_eq (p + 1) (by omega)]
  exact hT.step ⟨p, hp⟩

variable (D) in
/-- The cells of the cycle made of the segment `a, a+1, …, a+L` of an annulus followed by a band
from `cell (a+L)` back to `cell a`. -/
def bigonCell (cell : Fin m → D.Cell) (a : Fin m) (L : ℕ) (cT : Fin (n + 2) → D.Cell)
    (i : Fin (L + n + 1)) : D.Cell :=
  if i.val < L then cell ((finRotate m ^ i.val) a) else bandCellN cT (L + n + 1 - i.val)

variable (D) in
/-- The darts of the cycle `bigonCell`. -/
def bigonDart (y : Fin (m + 1) → D.Dart) (a : Fin m) (L : ℕ) (yT : Fin (n + 3) → D.Dart)
    (i : Fin (L + n + 1)) : D.Dart :=
  if i.val < L then y ((finRotate m ^ i.val) a).succ
  else D.pairing.edge (bandDartN yT (L + n + 1 - i.val))

lemma bigonCell_of_lt {a : Fin m} {L : ℕ} (i : Fin (L + n + 1)) (hi : i.val < L) :
    bigonCell D cell a L cT i = cell ((finRotate m ^ i.val) a) := ite_eq_left hi

lemma bigonCell_of_ge {a : Fin m} {L : ℕ} (i : Fin (L + n + 1)) (hi : L ≤ i.val) :
    bigonCell D cell a L cT i = bandCellN cT (L + n + 1 - i.val) := ite_eq_right (by omega)

lemma bigonDart_of_lt {a : Fin m} {L : ℕ} (i : Fin (L + n + 1)) (hi : i.val < L) :
    bigonDart D y a L yT i = y ((finRotate m ^ i.val) a).succ := ite_eq_left hi

lemma bigonDart_of_ge {a : Fin m} {L : ℕ} (i : Fin (L + n + 1)) (hi : L ≤ i.val) :
    bigonDart D y a L yT i = D.pairing.edge (bandDartN yT (L + n + 1 - i.val)) := ite_eq_right (by omega)

lemma IsAnnulus.edge_mem_pow (hA : D.IsAnnulus Z m cell y) (a : Fin m) (j : ℕ) :
    D.pairing.edge (y ((finRotate m ^ j) a).succ) ∈ D.cellDarts (cell ((finRotate m ^ (j + 1)) a)) := by
  rw [hA.y_succ_eq, finRotate_pow_succ_apply]
  exact (hA.1.step _).mem

lemma IsAnnulus.edge_succ_pow (hA : D.IsAnnulus Z m cell y) (a : Fin m) (j : ℕ) :
    D.pairing.edge (y ((finRotate m ^ j) a).succ) =
      D.pairing.edge (y ((finRotate m ^ (j + 1)) a).castSucc) := by
  rw [hA.y_succ_eq, finRotate_pow_succ_apply]

/-- **A segment of an annulus closed up by a band** is a cycle of cells: the cells
`a, a+1, …, a+L` of a `Z₁`-annulus (`1 ≤ L < m`) and a `Z₂`-band from `cell a` to `cell (a+L)` whose
other cells are not cells of the annulus. -/
theorem bigon_isCellCycle (hA : D.IsAnnulus Z₁ m cell y) (a : Fin m) {L : ℕ} (hL : 1 ≤ L)
    (hLm : L < m) (hT : D.IsBand Z₂ (n + 2) cT yT) (hT0 : cT 0 = cell a)
    (hTl : cT (Fin.last _) = cell ((finRotate m ^ L) a))
    (hmid : ∀ p (hp : p < n + 2), 0 < p → p < n + 1 → ∀ j, cT ⟨p, hp⟩ ≠ cell j)
    (hZ : ∀ x, D.IsZDart Z₁ x → ¬ D.IsZDart Z₂ x) :
    D.IsCellCycle (L + n + 1) (bigonCell D cell a L cT) (bigonDart D y a L yT) := by
  have hcl : bandCellN cT (n + 1) = cell ((finRotate m ^ L) a) := by
    rw [bandCellN_eq (n + 1) (by omega)]
    exact hTl
  have hc0 : bandCellN cT 0 = cell a := by
    rw [bandCellN_eq 0 (by omega)]
    exact hT0
  have hmidN : ∀ p, 0 < p → p < n + 1 → ∀ j, bandCellN cT p ≠ cell j := by
    intro p hp hp' j
    rw [bandCellN_eq p (by omega)]
    exact hmid p _ hp hp' j
  refine ⟨by omega, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · -- mem
    by_cases hi : i.val < L
    · rw [bigonDart_of_lt i hi, bigonCell_of_lt i hi]
      exact (hA.1.step _).mem'
    · rw [bigonDart_of_ge i (by omega), bigonCell_of_ge i (by omega)]
      exact (hT.stepN _ (by omega)).mem
  · -- mem_edge
    have hv := val_finRotate i
    by_cases hlast : i.val + 1 < L + n + 1
    · rw [Nat.mod_eq_of_lt hlast] at hv
      by_cases hi : i.val < L
      · rw [bigonDart_of_lt i hi]
        by_cases hi' : i.val + 1 < L
        · rw [bigonCell_of_lt _ (by omega), hv]
          exact hA.edge_mem_pow a i.val
        · have hL' : (finRotate m ^ L) a = (finRotate m ^ (i.val + 1)) a :=
            congrArg (fun j => (finRotate m ^ j) a) (show L = i.val + 1 by omega)
          rw [bigonCell_of_ge _ (by omega), hv, show L + n + 1 - (i.val + 1) = n + 1 by omega, hcl,
            hL']
          exact hA.edge_mem_pow a i.val
      · rw [bigonDart_of_ge i (by omega), bigonCell_of_ge _ (by omega), hv, D.pairing.edge_edge]
        have h := (hT.stepN (L + n + 1 - (i.val + 1)) (by omega)).mem'
        rwa [show L + n + 1 - (i.val + 1) + 1 = L + n + 1 - i.val by omega] at h
    · have h0 : (finRotate (L + n + 1) i).val = 0 := by
        rw [hv, show i.val + 1 = L + n + 1 by omega, Nat.mod_self]
      rw [bigonDart_of_ge i (by omega), bigonCell_of_lt _ (by omega), h0, D.pairing.edge_edge,
        pow_zero, Perm.one_apply, ← hc0, show L + n + 1 - i.val = 0 + 1 by omega]
      exact (hT.stepN 0 (by omega)).mem'
  · -- injective
    apply Fin.ext
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [bigonCell_of_lt i hi, bigonCell_of_lt j hj] at hij
      exact finRotate_pow_injOn a (by omega) (by omega) (hA.1.injective hij)
    · rw [bigonCell_of_lt i hi, bigonCell_of_ge j (by omega)] at hij
      by_cases hp : L + n + 1 - j.val = n + 1
      · rw [hp, hcl] at hij
        have := finRotate_pow_injOn a (by omega) hLm (hA.1.injective hij)
        omega
      · exact absurd hij.symm (hmidN _ (by omega) (by omega) _)
    · rw [bigonCell_of_ge i (by omega), bigonCell_of_lt j hj] at hij
      by_cases hp : L + n + 1 - i.val = n + 1
      · rw [hp, hcl] at hij
        have := finRotate_pow_injOn a hLm (by omega) (hA.1.injective hij)
        omega
      · exact absurd hij (hmidN _ (by omega) (by omega) _)
    · rw [bigonCell_of_ge i (by omega), bigonCell_of_ge j (by omega),
        bandCellN_eq _ (by omega), bandCellN_eq _ (by omega)] at hij
      have := congrArg Fin.val (hT.injective hij)
      simp only at this
      omega
  · -- edge_ne
    intro h
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [bigonDart_of_lt i hi, bigonDart_of_lt j hj] at h
      exact hA.1.edge_ne _ _ h
    · rw [bigonDart_of_lt i hi, bigonDart_of_ge j (by omega)] at h
      have h1 : D.IsZDart Z₁ (D.pairing.edge (y ((finRotate m ^ i.val) a).succ)) :=
        isZDart_edge.mpr (hA.1.isZ _)
      have h2 : D.IsZDart Z₂ (D.pairing.edge (bandDartN yT (L + n + 1 - j.val))) := by
        rw [bandDartN_eq _ (by omega)]
        exact isZDart_edge.mpr (hT.isZ _)
      rw [h] at h1
      exact hZ _ h1 h2
    · rw [bigonDart_of_ge i (by omega), bigonDart_of_lt j hj, D.pairing.edge_edge] at h
      have h1 : D.IsZDart Z₂ (bandDartN yT (L + n + 1 - i.val)) := by
        rw [bandDartN_eq _ (by omega)]
        exact hT.isZ _
      rw [h] at h1
      exact hZ _ (hA.1.isZ _) h1
    · rw [bigonDart_of_ge i (by omega), bigonDart_of_ge j (by omega), D.pairing.edge_edge,
        bandDartN_eq _ (by omega), bandDartN_eq _ (by omega)] at h
      exact hT.edge_ne _ _ h.symm

/-- The incoming dart of the `i`-th cell of the cycle `bigonCell`, `0 < i ≤ L`. -/
lemma bigon_inDart (hA : D.IsAnnulus Z₁ m cell y) (a : Fin m) {L : ℕ}
    (i : Fin (L + n + 1)) (hi : 0 < i.val) (hiL : i.val ≤ L) :
    inDart D (bigonDart D y a L yT) i = D.pairing.edge (y ((finRotate m ^ i.val) a).castSucc) := by
  have hv := val_finRotate_symm_of_pos i hi
  rw [inDart, bigonDart_of_lt _ (by omega), hv, hA.edge_succ_pow,
    show i.val - 1 + 1 = i.val by omega]

/-- The `i`-th side of the cycle `bigonCell`, `0 < i < L`, is the `i`-th side of the annulus. -/
lemma bigon_cycleArc (hA : D.IsAnnulus Z₁ m cell y) (a : Fin m) {L : ℕ}
    (i : Fin (L + n + 1)) (hi : 0 < i.val) (hiL : i.val < L) (s : Bool) :
    cycleArc D (bigonCell D cell a L cT) (bigonDart D y a L yT) s i =
      sideArc D cell y s ((finRotate m ^ i.val) a) := by
  cases s <;>
    simp only [cycleArc_false, cycleArc_true, sideArc_false, sideArc_true,
      bigon_inDart hA a i hi hiL.le, bigonCell_of_lt i hiL, bigonDart_of_lt i hiL]

end Bigon

end Diagram

end

end BurnsideDehn
