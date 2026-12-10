/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumBoundaryWords

/-!
# Cycles of faces and the inside of a cycle of cells

Tools for cutting a trapezium into θ-bands (`TrapeziumDecomp`):

* `IsFaceCycle`: a cycle of faces, where a face is a cell or the exterior face (`faceDarts`). It
  is a simple closed path in the dual map, so the Jordan curve theorem applies: the darts of the
  `i`-th face from the incoming to the outgoing dart lie on one side, the others on the other side
  (`IsFaceCycle.side_faceArc`). A θ-band ending on the contour together with the exterior face is
  such a cycle. `IsFaceCycle.band_side`: a band off the cycle lies on one side.
* The darts on side `false` of a cycle of faces are studied in `TrapeziumDecompCycle`
  (`IsFaceCycle.nonCrossing`, `IsFaceCycle.closedUnder`).
* Sublists and arcs: positions of elements in flattened lists of blocks (`ofFn_flatten_pair`) and
  in arcs of faces.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u

noncomputable section

local infixl:50 " <+ " => List.Sublist

/-! ### Sublists -/

section Lists

variable {α : Type*}

lemma sublist_right_of_not_mem {l P M : List α} (h : l <+ P ++ M) (hP : ∀ a ∈ l, a ∉ P) :
    l <+ M := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp h
  cases l₁ with
  | nil => simpa using h₂
  | cons a l₁ => exact absurd (h₁.subset List.mem_cons_self) (hP a (by simp))

lemma sublist_left_of_not_mem {l P M : List α} (h : l <+ M ++ P) (hP : ∀ a ∈ l, a ∉ P) :
    l <+ M := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp h
  cases l₂ with
  | nil => simpa using h₁
  | cons a l₂ => exact absurd (h₂.subset List.mem_cons_self) (hP a (by simp))

lemma rotate_add_length {xs A B : List α} {n : ℕ} (h : xs.rotate n = A ++ B) :
    xs.rotate (n + A.length) = B ++ A := by
  rw [← List.rotate_rotate, h, List.rotate_append_length_eq]

/-- Two elements `F i` and `F j` of `ofFn F` with `i < j` appear in this order. -/
lemma pair_sublist_ofFn {β : Type*} : ∀ {n : ℕ} (F : Fin n → β) {i j : Fin n}, i < j →
    [F i, F j] <+ List.ofFn F
  | 0, _, i, _, _ => i.elim0
  | n + 1, F, i, j, hij => by
    rw [List.ofFn_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j =>
        refine List.Sublist.cons_cons _ (List.singleton_sublist.mpr ?_)
        exact List.mem_ofFn.mpr ⟨j, rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
        exact (pair_sublist_ofFn (fun k : Fin n => F k.succ) (Fin.succ_lt_succ_iff.mp hij)).cons _

/-- An element of an earlier block comes before an element of a later block. -/
lemma pair_sublist_ofFn_flatten {n : ℕ} (F : Fin n → List α) {i j : Fin n} (hij : i < j)
    {x z : α} (hx : x ∈ F i) (hz : z ∈ F j) : [x, z] <+ (List.ofFn F).flatten := by
  have h := (pair_sublist_ofFn F hij).flatten
  have h2 : [x] ++ [z] <+ F i ++ F j :=
    (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hz)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
  simpa using h2.trans h

lemma mem_flatten_ofFn {n : ℕ} {F : Fin n → List α} {x : α} :
    x ∈ (List.ofFn F).flatten ↔ ∃ i, x ∈ F i := by
  constructor
  · intro h
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨i, hxl⟩
  · rintro ⟨i, hi⟩
    exact List.mem_flatten.mpr ⟨F i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

variable [DecidableEq α]

lemma idxOf_lt_of_pair_sublist : ∀ {L : List α} {a b : α}, L.Nodup → [a, b] <+ L →
    L.idxOf a < L.idxOf b
  | [], _, _, _, h => by simp at h
  | c :: L, a, b, hn, h => by
    have hn' := List.nodup_cons.mp hn
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · have ha : a ∈ L := h.subset (by simp)
      have hb : b ∈ L := h.subset (by simp)
      have hac : c ≠ a := fun e => hn'.1 (e ▸ ha)
      have hbc : c ≠ b := fun e => hn'.1 (e ▸ hb)
      rw [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc]
      exact Nat.succ_lt_succ (idxOf_lt_of_pair_sublist hn'.2 h)
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hb : b ∈ L := h.subset (by simp)
      have hbc : a ≠ b := fun e => hn'.1 (e ▸ hb)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hbc]
      exact Nat.succ_pos _

lemma not_pair_sublist_both {L : List α} {a b : α} (hn : L.Nodup) (h : [a, b] <+ L)
    (h' : [b, a] <+ L) : False := by
  have h1 := idxOf_lt_of_pair_sublist hn h
  have h2 := idxOf_lt_of_pair_sublist hn h'
  omega

lemma ne_of_pair_sublist {L : List α} {a b : α} (hn : L.Nodup) (h : [a, b] <+ L) : a ≠ b := by
  rintro rfl
  have := idxOf_lt_of_pair_sublist hn h
  omega

/-- In a list without repetitions, an element following `x` lies after it. -/
lemma mem_right_of_pair_sublist {C C' : List α} {x z : α} (hn : (C ++ x :: C').Nodup)
    (h : [x, z] <+ C ++ x :: C') : z ∈ C' := by
  have hlt := idxOf_lt_of_pair_sublist hn h
  have hxC : x ∉ C := fun hx => (List.nodup_append.mp hn).2.2 x hx x List.mem_cons_self rfl
  have hz : z ∈ C ++ x :: C' := h.subset (by simp)
  rcases List.mem_append.mp hz with hz | hz
  · exfalso
    rw [List.idxOf_append_of_notMem hxC, List.idxOf_append_of_mem hz, List.idxOf_cons_self] at hlt
    have := List.idxOf_lt_length_of_mem hz
    omega
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact absurd hlt (lt_irrefl _)
    · exact hz

/-- In a list without repetitions, an element preceding `x` lies before it. -/
lemma mem_left_of_pair_sublist {C C' : List α} {x z : α} (hn : (C ++ x :: C').Nodup)
    (h : [z, x] <+ C ++ x :: C') : z ∈ C := by
  have hlt := idxOf_lt_of_pair_sublist hn h
  have hxC : x ∉ C := fun hx => (List.nodup_append.mp hn).2.2 x hx x List.mem_cons_self rfl
  have hz : z ∈ C ++ x :: C' := h.subset (by simp)
  rcases List.mem_append.mp hz with hz | hz
  · exact hz
  · exfalso
    have hzC : z ∉ C := fun h' => (List.nodup_append.mp hn).2.2 z h' z hz rfl
    rw [List.idxOf_append_of_notMem hxC, List.idxOf_append_of_notMem hzC,
      List.idxOf_cons_self] at hlt
    omega

/-- A pair in a list without repetitions splits it into three parts. -/
lemma exists_split_of_pair_sublist {P : List α} {x y : α} (hn : P.Nodup) (h : [x, y] <+ P) :
    ∃ P₁ P₂ P₃, P = P₁ ++ x :: (P₂ ++ y :: P₃) := by
  obtain ⟨P₁, Q, rfl⟩ := List.append_of_mem (h.subset (by simp) : x ∈ P)
  obtain ⟨P₂, P₃, rfl⟩ := List.append_of_mem (mem_right_of_pair_sublist hn h)
  exact ⟨P₁, P₂, P₃, rfl⟩

/-- In a flattened list of blocks without repetitions, two elements in the order `x, z` lie in
blocks `i ≤ j`, and in the same order inside the block if `i = j`. -/
lemma ofFn_flatten_pair {n : ℕ} {F : Fin n → List α} (hn : (List.ofFn F).flatten.Nodup)
    {i j : Fin n} {x z : α} (hx : x ∈ F i) (hz : z ∈ F j)
    (h : [x, z] <+ (List.ofFn F).flatten) : i ≤ j ∧ (i = j → [x, z] <+ F i) := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact not_pair_sublist_both hn h (pair_sublist_ofFn_flatten F hlt hz hx)
  · rintro rfl
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩ : F i ∈ List.ofFn F)
    rw [hAB, List.flatten_append, List.flatten_cons] at h hn
    have hd := List.nodup_append.mp hn
    have h1 : [x, z] <+ F i ++ B.flatten := sublist_right_of_not_mem h (by
      intro a ha haA
      have ha' : a ∈ F i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hx
        · exact hz
      exact hd.2.2 a haA a (List.mem_append_left _ ha') rfl)
    have hd' := List.nodup_append.mp hd.2.1
    exact sublist_left_of_not_mem h1 (by
      intro a ha haB
      have ha' : a ∈ F i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hx
        · exact hz
      exact hd'.2.2 a ha' a haB rfl)

end Lists

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-! ### Arcs from rotations -/

section Arcs

lemma arc_eq_of_rotate' {xs : List D.Dart} (hn : xs.Nodup) {n : ℕ} {M N O : List D.Dart}
    {x z : D.Dart} (h : xs.rotate n = M ++ x :: (N ++ z :: O)) : arc xs x z = N := by
  have h2 := rotate_add_length h
  exact arc_eq_of_rotate hn (L₂ := O ++ M) (by rw [h2]; simp)

lemma arc_eq_of_rotate_wrap {xs : List D.Dart} (hn : xs.Nodup) {n : ℕ} {N₁ N₂ O : List D.Dart}
    {x z : D.Dart} (h : xs.rotate n = N₂ ++ z :: (O ++ x :: N₁)) : arc xs x z = N₁ ++ N₂ := by
  have h2 := rotate_add_length (A := N₂ ++ z :: O) (B := x :: N₁) (by rw [h]; simp)
  exact arc_eq_of_rotate' hn (M := []) (O := O) (by rw [h2]; simp)

lemma arc_nodup (xs : List D.Dart) (hn : xs.Nodup) (u v : D.Dart) : (arc xs u v).Nodup :=
  ((List.takeWhile_sublist _).trans (List.drop_sublist _ _)).nodup (List.nodup_rotate.mpr hn)

variable {xs : List D.Dart} (hn : xs.Nodup) {u v : D.Dart} (hu : u ∈ xs) (hv : v ∈ xs)
  (huv : u ≠ v)
include hn hu hv huv

/-- After `x` on the arc from `u` to `v`. -/
lemma mem_arc_of_pair_sublist₁ {x y : D.Dart} (h : [x, y] <+ arc xs u v) : y ∈ arc xs x v := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨P₁, P₂, P₃, hP⟩ := exists_split_of_pair_sublist (arc_nodup xs hn u v) h
  rw [hP] at hr
  rw [arc_eq_of_rotate' hn (M := u :: P₁) (O := arc xs v u) (x := x) (z := v)
    (N := P₂ ++ y :: P₃) (by rw [hr]; simp)]
  simp

/-- Before `z` on the arc from `u` to `v`. -/
lemma mem_arc_of_pair_sublist₂ {y z : D.Dart} (h : [y, z] <+ arc xs u v) : y ∈ arc xs u z := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨P₁, P₂, P₃, hP⟩ := exists_split_of_pair_sublist (arc_nodup xs hn u v) h
  rw [hP] at hr
  rw [arc_eq_of_rotate' hn (M := []) (O := P₃ ++ v :: arc xs v u) (x := u) (z := z)
    (N := P₁ ++ y :: P₂) (by rw [hr]; simp)]
  simp

/-- Between `x` and `z` on the arc from `u` to `v`. -/
lemma mem_arc_of_pair_sublist₃ {x y z : D.Dart} (h : [x, y] <+ arc xs u v)
    (h' : [y, z] <+ arc xs u v) : y ∈ arc xs x z := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  have hnA := arc_nodup xs hn u v
  obtain ⟨P₁, P₂, P₃, hP⟩ := exists_split_of_pair_sublist hnA h
  have hz : z ∈ P₃ := by
    rw [hP] at h' hnA
    have e : P₁ ++ x :: (P₂ ++ y :: P₃) = (P₁ ++ x :: P₂) ++ y :: P₃ := by simp
    rw [e] at h' hnA
    exact mem_right_of_pair_sublist hnA h'
  obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hz
  rw [hP] at hr
  rw [arc_eq_of_rotate' hn (M := u :: P₁) (O := Q₂ ++ v :: arc xs v u) (x := x) (z := z)
    (N := P₂ ++ y :: Q₁) (by rw [hr]; simp)]
  simp

/-- After `z` on the arc from `u` to `v`, read from `z` back to `u`. -/
lemma mem_arc_of_pair_sublist₄ {z w : D.Dart} (h : [z, w] <+ arc xs u v) : w ∈ arc xs z u := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨P₁, P₂, P₃, hP⟩ := exists_split_of_pair_sublist (arc_nodup xs hn u v) h
  rw [hP] at hr
  rw [arc_eq_of_rotate_wrap hn (N₂ := []) (O := P₁) (x := z) (z := u)
    (N₁ := P₂ ++ w :: P₃ ++ v :: arc xs v u) (by rw [hr]; simp)]
  simp

/-- With `x` before `z` on the arc from `u` to `v`: a dart after `z` lies on the arc from `z` to
`x`. -/
lemma mem_arc_of_pair_sublist₅ {x z w : D.Dart} (h : [x, z] <+ arc xs u v)
    (h' : [z, w] <+ arc xs u v) : w ∈ arc xs z x := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  have hnA := arc_nodup xs hn u v
  obtain ⟨P₁, P₂, P₃, hP⟩ := exists_split_of_pair_sublist hnA h
  have hw : w ∈ P₃ := by
    rw [hP] at h' hnA
    have e : P₁ ++ x :: (P₂ ++ z :: P₃) = (P₁ ++ x :: P₂) ++ z :: P₃ := by simp
    rw [e] at h' hnA
    exact mem_right_of_pair_sublist hnA h'
  rw [hP] at hr
  rw [arc_eq_of_rotate_wrap hn (N₂ := u :: P₁) (O := P₂) (x := z) (z := x)
    (N₁ := P₃ ++ v :: arc xs v u) (by rw [hr]; simp)]
  simp [hw]

/-- With `x` before `z` on the arc from `u` to `v`: `v` lies on the arc from `z` to `x`. -/
lemma mem_arc_of_pair_sublist₆ {x z : D.Dart} (h : [x, z] <+ arc xs u v) : v ∈ arc xs z x := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨P₁, P₂, P₃, hP⟩ := exists_split_of_pair_sublist (arc_nodup xs hn u v) h
  rw [hP] at hr
  rw [arc_eq_of_rotate_wrap hn (N₂ := u :: P₁) (O := P₂) (x := z) (z := x)
    (N₁ := P₃ ++ v :: arc xs v u) (by rw [hr]; simp)]
  simp

end Arcs

/-! ### Faces -/

section Faces

variable (D) in
/-- The darts of a face: of a cell (`some c`), or of the exterior face (`none`). -/
def faceDarts : Option D.Cell → List D.Dart
  | none => D.outside
  | some c => D.cellDarts c

@[simp] lemma faceDarts_none : D.faceDarts none = D.outside := rfl

@[simp] lemma faceDarts_some (c : D.Cell) : D.faceDarts (some c) = D.cellDarts c := rfl

lemma faceDarts_isBoundary (f : Option D.Cell) : IsBoundary D.pairing.face (D.faceDarts f) := by
  cases f with
  | none => exact D.boundary
  | some c => exact D.cellDarts_isBoundary c

lemma faceDarts_eq_of_mem {f f' : Option D.Cell} {x : D.Dart} (h : x ∈ D.faceDarts f)
    (h' : x ∈ D.faceDarts f') : f = f' := by
  cases f with
  | none =>
    cases f' with
    | none => rfl
    | some c => exact absurd h (D.not_mem_outside c x h')
  | some c =>
    cases f' with
    | none => exact absurd h' (D.not_mem_outside c x h)
    | some c' => rw [D.cell_eq_of_mem c c' x h h']

lemma faceDarts_eq_of_sameCycle {f f' : Option D.Cell} {x z : D.Dart}
    (hx : x ∈ D.faceDarts f) (hz : z ∈ D.faceDarts f') (h : D.pairing.face.SameCycle x z) :
    f = f' :=
  faceDarts_eq_of_mem ((faceDarts_isBoundary f).mem_of_sameCycle hx h) hz

variable (D) in
/-- A cycle of faces: distinct faces (cells or the exterior face) `face i` and darts `g i` of
`face i` with `edge (g i)` in the next face, no dart `g i` being the reverse of a dart `g j`. -/
structure IsFaceCycle (k : ℕ) (face : Fin k → Option D.Cell) (g : Fin k → D.Dart) : Prop where
  pos : 0 < k
  mem : ∀ i, g i ∈ D.faceDarts (face i)
  mem_edge : ∀ i, D.pairing.edge (g i) ∈ D.faceDarts (face (finRotate k i))
  injective : Function.Injective face
  edge_ne : ∀ i j, D.pairing.edge (g i) ≠ g j

variable {k : ℕ} {face : Fin k → Option D.Cell} {g : Fin k → D.Dart}

/-- A cycle of faces is a simple closed path in the dual map. -/
theorem IsFaceCycle.dualPath (hF : D.IsFaceCycle k face g) :
    SimpleClosedPath (dual D.pairing) k g where
  pos := hF.pos
  step := by
    intro i
    rw [dual_vertex]
    exact (faceDarts_isBoundary _).sameCycle (hF.mem_edge i) (hF.mem _)
  simple := by
    intro i j h
    rw [dual_vertex] at h
    exact hF.injective (faceDarts_eq_of_sameCycle (hF.mem i) (hF.mem j) h)
  edge_ne := hF.edge_ne

/-- A cycle of cells is a cycle of faces. -/
theorem IsCellCycle.toFaceCycle {cell : Fin k → D.Cell} (hC : D.IsCellCycle k cell g) :
    D.IsFaceCycle k (fun i => some (cell i)) g :=
  ⟨hC.pos, hC.mem, hC.mem_edge, fun _ _ h => hC.injective (Option.some.inj h), hC.edge_ne⟩

lemma IsFaceCycle.mem_inDart (hF : D.IsFaceCycle k face g) (i : Fin k) :
    inDart D g i ∈ D.faceDarts (face i) := by
  have h := hF.mem_edge ((finRotate k).symm i)
  rwa [Equiv.apply_symm_apply] at h

variable (D) in
/-- The darts of the `i`-th face of a cycle on its side `s`: from the incoming to the outgoing dart
for `s = false`, from the outgoing to the incoming dart for `s = true`. -/
def faceArc (face : Fin k → Option D.Cell) (g : Fin k → D.Dart) (s : Bool) (i : Fin k) :
    List D.Dart :=
  bif s then arc (D.faceDarts (face i)) (g i) (inDart D g i)
  else arc (D.faceDarts (face i)) (inDart D g i) (g i)

@[simp] lemma faceArc_false (i : Fin k) :
    faceArc D face g false i = arc (D.faceDarts (face i)) (inDart D g i) (g i) := rfl

@[simp] lemma faceArc_true (i : Fin k) :
    faceArc D face g true i = arc (D.faceDarts (face i)) (g i) (inDart D g i) := rfl

/-- A dart of a face of the cycle other than its two darts on the cycle is not on the cycle. -/
lemma IsFaceCycle.not_path (hF : D.IsFaceCycle k face g) {i : Fin k} {x : D.Dart}
    (hx : x ∈ D.faceDarts (face i)) (hxu : x ≠ inDart D g i) (hxv : x ≠ g i) :
    (∀ j, g j ≠ x) ∧ ∀ j, D.pairing.edge (g j) ≠ x := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hji := hF.injective (faceDarts_eq_of_mem (hj ▸ hF.mem j) hx)
    subst hji
    exact hxv hj.symm
  · have hji := hF.injective (faceDarts_eq_of_mem (hj ▸ hF.mem_edge j) hx)
    apply hxu
    rw [← hj, inDart, ← hji, Equiv.symm_apply_apply]

/-- The darts of a face off the cycle are not on the cycle. -/
lemma IsFaceCycle.not_path_of_not_mem (hF : D.IsFaceCycle k face g) {f : Option D.Cell}
    (hf : ∀ i, face i ≠ f) {x : D.Dart} (hx : x ∈ D.faceDarts f) :
    (∀ j, g j ≠ x) ∧ ∀ j, D.pairing.edge (g j) ≠ x :=
  ⟨fun j hj => hf j (faceDarts_eq_of_mem (hj ▸ hF.mem j) hx),
    fun j hj => hf _ (faceDarts_eq_of_mem (hj ▸ hF.mem_edge j) hx)⟩

/-- Away from the cycle, crossing an edge keeps the side. -/
lemma IsFaceCycle.components_edge (hF : D.IsFaceCycle k face g) {x : D.Dart}
    (hg : ∀ j, g j ≠ x) (he : ∀ j, D.pairing.edge (g j) ≠ x) :
    (cut hF.dualPath).components (Sum.inl x) (Sum.inl (D.pairing.edge x)) :=
  cut_components_edge_other hF.dualPath (M := dual D.pairing) hg he

/-- A face off the cycle lies on one side of it. -/
lemma IsFaceCycle.components_of_not_mem (hF : D.IsFaceCycle k face g) {f : Option D.Cell}
    (hf : ∀ i, face i ≠ f) {x z : D.Dart} (hx : x ∈ D.faceDarts f) (hz : z ∈ D.faceDarts f) :
    (cut hF.dualPath).components (Sum.inl x) (Sum.inl z) := by
  have hoff : ∀ j, ¬ (dual D.pairing).vertex.SameCycle x (g j) := by
    intro j h
    rw [dual_vertex] at h
    exact hf j (faceDarts_eq_of_sameCycle (hF.mem j) hx h.symm)
  exact cut_components_of_sameCycle hF.dualPath hoff (by
    rw [dual_vertex]
    exact (faceDarts_isBoundary f).sameCycle hx hz)

/-- **The sides of a cycle of faces.** The darts of the `i`-th face from the incoming to the
outgoing dart lie on side `false`, those from the outgoing to the incoming dart on side `true`. -/
theorem IsFaceCycle.side_faceArc (hF : D.IsFaceCycle k face g) (s : Bool) (i : Fin k)
    {x : D.Dart} (hx : x ∈ faceArc D face g s i) : Side hF.dualPath s (Sum.inl x) := by
  have hb0 := faceDarts_isBoundary (D := D) (face i)
  have hn := hb0.nodup
  have hu := hF.mem_inDart i
  have hv := hF.mem i
  have huv : inDart D g i ≠ g i := hF.edge_ne _ _
  have hmove : ∀ s z, z ∈ D.faceDarts (face i) → z ≠ inDart D g i → z ≠ g i →
      Side hF.dualPath s (Sum.inl (D.pairing.face z)) → Side hF.dualPath s (Sum.inl z) := by
    intro s z hz hzu hzv h
    obtain ⟨hg, he⟩ := hF.not_path hz hzu hzv
    have h1 : (cut hF.dualPath).components (Sum.inl z) (Sum.inl (D.pairing.face z)) := by
      have h2 : (cut hF.dualPath).vertex (Sum.inl z) = Sum.inl (D.pairing.face z) := by
        rw [cut_vertex, Perm.mul_apply, perm_inl_other (M := dual D.pairing) hg he]
        change Sum.inl ((dual D.pairing).vertex z) = _
        rw [dual_vertex]
      have h3 := (cut hF.dualPath).vertex_le_components
        (SameCycle.rfl (x := (Sum.inl z : D.Dart ⊕ Bool × Fin k))).apply_right
      rwa [h2] at h3
    exact (side_iff_of_components _ h1).mpr h
  cases s
  · have hb : IsBoundary D.pairing.face ([inDart D g i] ++
        arc (D.faceDarts (face i)) (inDart D g i) (g i) ++
          g i :: arc (D.faceDarts (face i)) (g i) (inDart D g i)) := by
      have h := hb0.rotate ((D.faceDarts (face i)).idxOf (inDart D g i))
      rw [rotate_idxOf_eq_arc hn hu hv huv] at h
      simpa using h
    have hgs : Side hF.dualPath false (Sum.inl (g i)) :=
      (side_iff_of_components _ (cut_components_g hF.dualPath i)).mpr
        ((side_inr_iff _ dual_genusZero' _ _ _).mpr rfl)
    refine forall_of_chain (p := fun z => Side hF.dualPath false (Sum.inl z)) hgs _ _ hb ?_ x hx
    intro z hz
    obtain ⟨hzm, hzu, hzv⟩ := mem_arc hu hn hz
    exact hmove false z hzm hzu hzv
  · have hb : IsBoundary D.pairing.face ([g i] ++
        arc (D.faceDarts (face i)) (g i) (inDart D g i) ++
          inDart D g i :: arc (D.faceDarts (face i)) (inDart D g i) (g i)) := by
      have h := hb0.rotate ((D.faceDarts (face i)).idxOf (g i))
      rw [rotate_idxOf_eq_arc hn hv hu huv.symm] at h
      simpa using h
    have hus : Side hF.dualPath true (Sum.inl (inDart D g i)) :=
      (side_iff_of_components _ (cut_components_edge hF.dualPath ((finRotate k).symm i))).mpr
        ((side_inr_iff _ dual_genusZero' _ _ _).mpr rfl)
    refine forall_of_chain (p := fun z => Side hF.dualPath true (Sum.inl z)) hus _ _ hb ?_ x hx
    intro z hz
    obtain ⟨hzm, hzv, hzu⟩ := mem_arc hv hn hz
    exact hmove true z hzm hzu hzv

/-- **A band off a cycle of faces lies on one side.** If no cell of a band is a face of the cycle
and its first dart `y 0` is off the cycle and on side `s`, all its cells and darts `y r` lie on
side `s`. -/
theorem IsFaceCycle.band_side (hF : D.IsFaceCycle k face g) {Z : Set X} {m : ℕ}
    {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart} (hB : D.IsBand Z m cell y)
    (hoff : ∀ i r, face i ≠ some (cell r)) {s : Bool}
    (h0 : Side hF.dualPath s (Sum.inl (y 0))) (hg0 : ∀ j, g j ≠ y 0)
    (he0 : ∀ j, D.pairing.edge (g j) ≠ y 0) :
    (∀ r, ∀ x ∈ D.cellDarts (cell r), Side hF.dualPath s (Sum.inl x)) ∧
      ∀ r, Side hF.dualPath s (Sum.inl (y r)) := by
  have hnp : ∀ (r : ℕ) (hr : r ≤ m), (∀ j, g j ≠ y ⟨r, by omega⟩) ∧
      ∀ j, D.pairing.edge (g j) ≠ y ⟨r, by omega⟩ := by
    intro r hr
    cases r with
    | zero => exact ⟨hg0, he0⟩
    | succ r =>
      have hst := hB.step ⟨r, by omega⟩
      exact hF.not_path_of_not_mem (f := some (cell ⟨r, by omega⟩)) (fun i => hoff i _) hst.mem'
  have key : ∀ (r : ℕ) (hr : r ≤ m), Side hF.dualPath s (Sum.inl (y ⟨r, by omega⟩)) := by
    intro r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      obtain ⟨hg, he⟩ := hnp r (by omega)
      have h2 := (side_iff_of_components _ (hF.components_edge hg he)).mp h1
      have hst := hB.step ⟨r, by omega⟩
      exact (side_iff_of_components _ (hF.components_of_not_mem (f := some (cell ⟨r, by omega⟩))
        (fun i => hoff i _) hst.mem hst.mem')).mp h2
  refine ⟨fun r x hx => ?_, fun r => key r.val (by omega)⟩
  have h1 := key (r.val + 1) (by omega)
  have hst := hB.step r
  exact (side_iff_of_components _ (hF.components_of_not_mem (f := some (cell r))
    (fun i => hoff i _) hst.mem' hx)).mp h1

end Faces

end Diagram

end

end BurnsideDehn
