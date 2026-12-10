/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompFace
import BurnsideDehn.SDiagram.AnnuliReduced

/-!
# The θ-bands of a trapezium

Let `D` be a dipole-free diagram over `M(S)` with the contour of a trapezium (`TrapeziumBoundary`).
Every side of a cell of the q-bands `Q₁` (left) and `Q₂` (right) carries exactly one θ-dart:
`leftT i` on the bottom of the `i`-th cell of `Q₁`, `rightT j` on the top of the `j`-th cell of
`Q₂`. Their edges are the θ-darts of the contour (`TrapeziumBoundary.outside_t`).

A `CBand` is a θ-band with at least one cell that starts and ends on the contour; by W25
Lemma 7.1 every θ-dart off the contour lies on one (`exists_cband`). This file shows:

* `TrapeziumBoundary.tband hD j`: the θ-band ending at `rightT j`; it starts at the edge of
  `leftT (sigma hD j)` (`tband_start`), and `sigma` is a bijection (`sigma_injective`,
  `sigma_surjective`).
* Distinct bands `tband hD j` have no common cell (`tband_disjoint`), and every cell lies on one
  of them (`exists_tband_cell`).
* `Diagram.IsBand.agree`: two bands crossing an edge in the same direction and ending on the
  contour agree from that edge on; `Diagram.IsBand.faceCycle`: a band from the contour to the
  contour, closed up by the exterior face, is a cycle of faces.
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

section General

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w} {Z : Set X}

/-- **Bands are determined by an edge.** Two bands that cross a common edge in the same direction
and end on the contour agree from that edge on: the same number of remaining cells, the same
cells and the same last edge. -/
theorem IsBand.agree {m m' : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    {cell' : Fin m' → D.Cell} {y' : Fin (m' + 1) → D.Dart} (hB : D.IsBand Z m cell y)
    (hB' : D.IsBand Z m' cell' y') (he : D.pairing.edge (y (Fin.last m)) ∈ D.outside)
    (he' : D.pairing.edge (y' (Fin.last m')) ∈ D.outside) :
    ∀ (n : ℕ) (a : Fin (m + 1)) (b : Fin (m' + 1)), m - a.val = n → y a = y' b →
      m + b.val = m' + a.val ∧ y (Fin.last m) = y' (Fin.last m') ∧
        ∀ k (hk : a.val + k < m) (hk' : b.val + k < m'),
          cell ⟨a.val + k, hk⟩ = cell' ⟨b.val + k, hk'⟩ := by
  intro n
  induction n with
  | zero =>
    intro a b hn hab
    have ha : a = Fin.last m := Fin.ext (by simp; omega)
    subst ha
    by_cases hbm : b = Fin.last m'
    · subst hbm
      exact ⟨by simp [Nat.add_comm], hab, fun k hk _ => absurd hk (by simp)⟩
    · exfalso
      have hb : b.val < m' := Fin.val_lt_last hbm
      have hs : D.BandStep Z (cell' ⟨b.val, hb⟩) (y' b) (y' ⟨b.val + 1, by omega⟩) :=
        hB'.step ⟨b.val, hb⟩
      rw [← hab] at hs
      exact D.not_mem_outside _ _ hs.mem he
  | succ n ih =>
    intro a b hn hab
    have ham : a.val < m := by omega
    have hs : D.BandStep Z (cell ⟨a.val, ham⟩) (y a) (y ⟨a.val + 1, by omega⟩) :=
      hB.step ⟨a.val, ham⟩
    have hbm : b.val < m' := by
      by_contra hbm
      have hb : b = Fin.last m' := Fin.ext (by simp; omega)
      subst hb
      rw [hab] at hs
      exact D.not_mem_outside _ _ hs.mem he'
    have hs' : D.BandStep Z (cell' ⟨b.val, hbm⟩) (y' b) (y' ⟨b.val + 1, by omega⟩) :=
      hB'.step ⟨b.val, hbm⟩
    rw [← hab] at hs'
    have hc : cell ⟨a.val, ham⟩ = cell' ⟨b.val, hbm⟩ := D.cell_eq_of_mem _ _ _ hs.mem hs'.mem
    have hnext := BandStep.unique_right hs hs'
    obtain ⟨h1, h2, h3⟩ := ih ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by simp; omega) hnext
    refine ⟨by simp at h1; omega, h2, fun k hk hk' => ?_⟩
    cases k with
    | zero => exact hc
    | succ k =>
      have := h3 k (by simp; omega) (by simp; omega)
      simp only [Nat.add_assoc, Nat.add_comm 1 k] at this ⊢
      exact this

variable (D) in
/-- The faces of a band closed up by the exterior face: the exterior face, then the cells. -/
def bandFaces {m : ℕ} (cell : Fin (m + 1) → D.Cell) : Fin (m + 2) → Option D.Cell :=
  Fin.cons none fun r => some (cell r)

@[simp] lemma bandFaces_zero {m : ℕ} (cell : Fin (m + 1) → D.Cell) : bandFaces D cell 0 = none :=
  rfl

@[simp] lemma bandFaces_succ {m : ℕ} (cell : Fin (m + 1) → D.Cell) (r : Fin (m + 1)) :
    bandFaces D cell r.succ = some (cell r) := rfl

/-- A band with at least one cell from the contour to the contour, closed up through the exterior
face, is a cycle of faces. -/
theorem IsBand.faceCycle {m : ℕ} {cell : Fin (m + 1) → D.Cell} {y : Fin (m + 2) → D.Dart}
    (hB : D.IsBand Z (m + 1) cell y) (h0 : y 0 ∈ D.outside)
    (hl : D.pairing.edge (y (Fin.last (m + 1))) ∈ D.outside) :
    D.IsFaceCycle (m + 2) (bandFaces D cell) y where
  pos := by omega
  mem i := by
    cases i using Fin.cases with
    | zero => simpa using h0
    | succ r => simpa using (hB.step r).mem'
  mem_edge i := by
    cases i using Fin.lastCases with
    | last => rw [finRotate_last]; simpa using hl
    | cast r =>
      have hr : finRotate (m + 2) r.castSucc = r.succ := Fin.ext (by
        rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last r).ne]; simp)
      rw [hr]
      simpa using (hB.step r).mem
  injective i j h := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simp at h
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        simp only [bandFaces_succ, Option.some.injEq] at h
        rw [hB.injective h]
  edge_ne := hB.edge_ne

lemma inDart_zero {k : ℕ} (g : Fin (k + 1) → D.Dart) :
    inDart D g 0 = D.pairing.edge (g (Fin.last k)) := by
  have h : (finRotate (k + 1)).symm 0 = Fin.last k := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  rw [inDart, h]

/-! ### Arcs of a rotation -/

section RotArc

variable {xs : List D.Dart} (hn : xs.Nodup) {k : ℕ} {a b c : D.Dart}
include hn

lemma mem_arc_of_rotate₁ (h₁ : [a, b] <+ xs.rotate k) (h₂ : [b, c] <+ xs.rotate k) :
    b ∈ arc xs a c := by
  have hnr : (xs.rotate k).Nodup := List.nodup_rotate.mpr hn
  obtain ⟨R₁, R₂, R₃, hR⟩ := exists_split_of_pair_sublist hnr h₁
  have hc : c ∈ R₃ := by
    rw [hR] at h₂ hnr
    have e : R₁ ++ a :: (R₂ ++ b :: R₃) = (R₁ ++ a :: R₂) ++ b :: R₃ := by simp
    rw [e] at h₂ hnr
    exact mem_right_of_pair_sublist hnr h₂
  obtain ⟨R₄, R₅, rfl⟩ := List.append_of_mem hc
  rw [arc_eq_of_rotate' hn (n := k) (M := R₁) (N := R₂ ++ b :: R₄) (O := R₅) (by rw [hR]; simp)]
  simp

lemma mem_arc_of_rotate₂ (h₁ : [c, a] <+ xs.rotate k) (h₂ : [a, b] <+ xs.rotate k) :
    b ∈ arc xs a c := by
  have hnr : (xs.rotate k).Nodup := List.nodup_rotate.mpr hn
  obtain ⟨R₁, R₂, R₃, hR⟩ := exists_split_of_pair_sublist hnr h₁
  have hb : b ∈ R₃ := by
    rw [hR] at h₂ hnr
    have e : R₁ ++ c :: (R₂ ++ a :: R₃) = (R₁ ++ c :: R₂) ++ a :: R₃ := by simp
    rw [e] at h₂ hnr
    exact mem_right_of_pair_sublist hnr h₂
  obtain ⟨R₄, R₅, rfl⟩ := List.append_of_mem hb
  rw [arc_eq_of_rotate_wrap hn (n := k) (N₂ := R₁) (O := R₂) (N₁ := R₄ ++ b :: R₅)
    (by rw [hR])]
  simp

lemma mem_arc_of_rotate₃ (h₁ : [b, c] <+ xs.rotate k) (h₂ : [c, a] <+ xs.rotate k) :
    b ∈ arc xs a c := by
  have hnr : (xs.rotate k).Nodup := List.nodup_rotate.mpr hn
  obtain ⟨R₁, R₂, R₃, hR⟩ := exists_split_of_pair_sublist hnr h₁
  have ha : a ∈ R₃ := by
    rw [hR] at h₂ hnr
    have e : R₁ ++ b :: (R₂ ++ c :: R₃) = (R₁ ++ b :: R₂) ++ c :: R₃ := by simp
    rw [e] at h₂ hnr
    exact mem_right_of_pair_sublist hnr h₂
  obtain ⟨R₄, R₅, rfl⟩ := List.append_of_mem ha
  rw [arc_eq_of_rotate_wrap hn (n := k) (N₂ := R₁ ++ b :: R₂) (O := R₄) (N₁ := R₅)
    (by rw [hR]; simp)]
  simp

end RotArc

end General

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-! ### The outer sides of bands -/

section Outer

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

lemma mem_outerBot_iff {x : D.Dart} :
    x ∈ outerBot D cell y ↔ ∃ i, ∃ z ∈ sideArc D cell y false i, D.pairing.edge z = x := by
  simp only [outerBot, List.mem_reverse, List.mem_map, mem_flatten_ofFn, sideArc_false]
  constructor
  · rintro ⟨z, ⟨i, hz⟩, rfl⟩
    exact ⟨i, z, hz, rfl⟩
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨z, ⟨i, hz⟩, rfl⟩

lemma mem_outerTop_iff {x : D.Dart} :
    x ∈ outerTop D cell y ↔ ∃ i, ∃ z ∈ sideArc D cell y true i, D.pairing.edge z = x := by
  simp only [outerTop, mem_flatten_ofFn, List.mem_reverse, List.mem_map, sideArc_true]

/-- Along `outerBot`, later cells come first. -/
lemma pair_sublist_outerBot {i i' : Fin m} (h : i < i') {z z' : D.Dart}
    (hz : z ∈ sideArc D cell y false i) (hz' : z' ∈ sideArc D cell y false i') :
    [D.pairing.edge z', D.pairing.edge z] <+ outerBot D cell y := by
  have h1 := pair_sublist_ofFn_flatten (fun i : Fin m =>
    arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ)) h hz hz'
  have h2 := (List.Sublist.map (⇑D.pairing.edge) h1).reverse
  simpa [outerBot] using h2

/-- Along `outerTop`, earlier cells come first. -/
lemma pair_sublist_outerTop {i i' : Fin m} (h : i < i') {z z' : D.Dart}
    (hz : z ∈ sideArc D cell y true i) (hz' : z' ∈ sideArc D cell y true i') :
    [D.pairing.edge z, D.pairing.edge z'] <+ outerTop D cell y :=
  pair_sublist_ofFn_flatten (fun i : Fin m => ((arc (D.cellDarts (cell i)) (y i.succ)
    (D.pairing.edge (y i.castSucc))).map D.pairing.edge).reverse) h
    (List.mem_reverse.mpr (List.mem_map_of_mem hz)) (List.mem_reverse.mpr (List.mem_map_of_mem hz'))

end Outer

lemma mem_of_mem_trimBy {α : Type*} {p : α → Bool} {l : List α} {x : α} (h : x ∈ trimBy p l) :
    x ∈ l := by
  unfold trimBy at h
  rw [List.mem_reverse] at h
  have h1 := (List.dropWhile_sublist _).subset h
  rw [List.mem_reverse] at h1
  exact (List.dropWhile_sublist _).subset h1

/-! ### Bands from the contour to the contour -/

variable (S) in
/-- A θ-band with at least one cell that starts and ends on the contour. -/
structure CBand (D : Diagram (mPres S) w) where
  /-- The band has `len + 1` cells. -/
  len : ℕ
  /-- The cells. -/
  cell : Fin (len + 1) → D.Cell
  /-- The θ-darts. -/
  y : Fin (len + 2) → D.Dart
  band : IsTBand D (len + 1) cell y
  start : y 0 ∈ D.outside
  stop : D.pairing.edge (y (Fin.last (len + 1))) ∈ D.outside

namespace CBand

variable (T T' : CBand S D)

lemma y_mem (r : Fin (T.len + 1)) : T.y r.succ ∈ D.cellDarts (T.cell r) := (T.band.step r).mem'

lemma edge_y_mem (r : Fin (T.len + 1)) : D.pairing.edge (T.y r.castSucc) ∈ D.cellDarts (T.cell r) :=
  (T.band.step r).mem

lemma y_not_mem_outside {i : Fin (T.len + 2)} (hi : i ≠ 0) : T.y i ∉ D.outside := by
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi
  exact D.not_mem_outside _ _ (T.y_mem r)

lemma edge_y_not_mem_outside {i : Fin (T.len + 2)} (hi : i ≠ Fin.last _) :
    D.pairing.edge (T.y i) ∉ D.outside := by
  obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  exact D.not_mem_outside _ _ (T.edge_y_mem r)

/-- The same band, read backwards. -/
def reverse : CBand S D where
  len := T.len
  cell i := T.cell i.rev
  y i := D.pairing.edge (T.y i.rev)
  band := T.band.reverse
  start := by simp only [Fin.rev_zero]; exact T.stop
  stop := by simp only [Fin.rev_last, D.pairing.edge_edge]; exact T.start

@[simp] lemma reverse_len : T.reverse.len = T.len := rfl

lemma reverse_y (i : Fin (T.len + 2)) : T.reverse.y i = D.pairing.edge (T.y i.rev) := rfl

lemma reverse_cell (i : Fin (T.len + 1)) : T.reverse.cell i = T.cell i.rev := rfl

/-- Two bands through a common edge in the same direction have the same last edge. -/
lemma last_eq_of_y_eq {a : Fin (T.len + 2)} {b : Fin (T'.len + 2)} (h : T.y a = T'.y b) :
    T.y (Fin.last _) = T'.y (Fin.last _) :=
  (T.band.agree T'.band T.stop T'.stop _ a b rfl h).2.1

/-- Two bands with the same first edge have the same cells. -/
lemma cell_eq_of_start_eq (h : T.y 0 = T'.y 0) (r : Fin (T.len + 1)) :
    ∃ r', T.cell r = T'.cell r' := by
  obtain ⟨h1, -, h3⟩ := T.band.agree T'.band T.stop T'.stop _ 0 0 rfl h
  simp only [Fin.val_zero, zero_add] at h1 h3
  exact ⟨⟨r.val, by omega⟩, h3 r.val r.isLt (by omega)⟩

/-- Two bands with the same last edge have the same first edge. -/
lemma start_eq_of_last_eq (h : T.y (Fin.last _) = T'.y (Fin.last _)) : T.y 0 = T'.y 0 := by
  have h0 : T.reverse.y 0 = T'.reverse.y 0 := by
    show D.pairing.edge (T.y (Fin.rev 0)) = D.pairing.edge (T'.y (Fin.rev 0))
    rw [Fin.rev_zero, Fin.rev_zero, h]
  have h1 := T.reverse.last_eq_of_y_eq T'.reverse h0
  change D.pairing.edge (T.y (Fin.rev (Fin.last _))) =
    D.pairing.edge (T'.y (Fin.rev (Fin.last _))) at h1
  rw [Fin.rev_last, Fin.rev_last] at h1
  exact D.pairing.edge.injective h1

lemma cell_eq_of_last_eq (h : T.y (Fin.last _) = T'.y (Fin.last _)) (r : Fin (T.len + 1)) :
    ∃ r', T.cell r = T'.cell r' :=
  T.cell_eq_of_start_eq T' (T.start_eq_of_last_eq T' h) r

lemma cell_eq_of_start_eq_reverse (h : T.y 0 = T'.reverse.y 0) (r : Fin (T.len + 1)) :
    ∃ r', T.cell r = T'.cell r' := by
  obtain ⟨r', hr'⟩ := T.cell_eq_of_start_eq T'.reverse h r
  exact ⟨r'.rev, hr'⟩

end CBand

/-- **θ-bands through a θ-dart** (W25 Lemma 7.1): in a dipole-free diagram, a θ-dart that is not on
the contour, or whose edge is not on the contour, lies on a band from the contour to the
contour. -/
theorem exists_cband (hD : D.DipoleFree) {x : D.Dart} (hx : D.IsZDart (tLetters S) x)
    (hc : x ∉ D.outside ∨ D.pairing.edge x ∉ D.outside) :
    ∃ (T : CBand S D) (i : Fin (T.len + 2)), T.y i = x := by
  obtain ⟨m, cell, y, i, hmax, hi, h0, hl⟩ := exists_maximal_tBand_of_dipoleFree hD hx
  cases m with
  | zero =>
    exfalso
    have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
    have hl0 : Fin.last 0 = (0 : Fin 1) := rfl
    subst hi0
    rw [hl0, hi] at hl
    rw [hi] at h0
    rcases hc with hc | hc
    · exact hc h0
    · exact hc hl
  | succ n => exact ⟨⟨n, cell, y, hmax.1, h0, hl⟩, i, hi⟩

/-- A band from the contour to the contour whose two ends are on the same side of a q-band
crosses it twice. -/
theorem CBand.not_ends_sideArc (hD : D.DipoleFree) (T : CBand S D) {m : ℕ}
    {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart} (hQ : IsQBand D m cell y) {s : Bool}
    {a b : Fin m} (ha : D.pairing.edge (T.y 0) ∈ sideArc D cell y s a)
    (hb : T.y (Fin.last _) ∈ sideArc D cell y s b) : False := by
  have hca : T.cell 0 = cell a :=
    D.cell_eq_of_mem _ _ _ (by simpa using T.edge_y_mem 0) (hQ.mem_sideArc ha).1
  have hcb : T.cell (Fin.last _) = cell b :=
    D.cell_eq_of_mem _ _ _ (by simpa using T.y_mem (Fin.last _)) (hQ.mem_sideArc hb).1
  have h0 := tBand_qBand_cross_at_most_once_of_dipoleFree hD T.band hQ hca hcb
  rw [← h0, hca] at hcb
  have hab := hQ.injective hcb
  subst hab
  have he := OneOf.eq_of_mem (IsQBand.oneOf_t hQ s a) ha hb
    (isZDart_edge.mpr (T.band.isZ 0)) (T.band.isZ _)
  have hne := (T.band.step 0).ne
  have e1 : T.y (Fin.castSucc 0) = T.y 0 := by simp
  have e2 : T.y (Fin.succ 0) = T.y (Fin.last _) := by rw [h0, Fin.succ_last]
  rw [e1, e2] at hne
  exact hne he

/-! ### The θ-bands of a trapezium -/

namespace TrapeziumBoundary

variable (B : TrapeziumBoundary S D)

/-- The θ-dart on the bottom of the `i`-th cell of `Q₁`; its edge lies on `p₁`. -/
def leftT (i : Fin B.m₁) : D.Dart := (OneOf.exists_mem (B.band₁.oneOf_t false i)).choose

lemma leftT_mem (i : Fin B.m₁) : B.leftT i ∈ sideArc D B.cell₁ B.y₁ false i :=
  (OneOf.exists_mem (B.band₁.oneOf_t false i)).choose_spec.1

lemma leftT_isZ (i : Fin B.m₁) : D.IsZDart (tLetters S) (B.leftT i) :=
  (OneOf.exists_mem (B.band₁.oneOf_t false i)).choose_spec.2

lemma eq_leftT {i : Fin B.m₁} {z : D.Dart} (hz : z ∈ sideArc D B.cell₁ B.y₁ false i)
    (ht : D.IsZDart (tLetters S) z) : z = B.leftT i :=
  OneOf.eq_of_mem (B.band₁.oneOf_t false i) hz (B.leftT_mem i) ht (B.leftT_isZ i)

lemma leftT_mem_cell (i : Fin B.m₁) : B.leftT i ∈ D.cellDarts (B.cell₁ i) :=
  (B.band₁.mem_sideArc (B.leftT_mem i)).1

lemma leftT_injective : Function.Injective B.leftT := fun i i' h =>
  B.band₁.injective (D.cell_eq_of_mem _ _ _ (B.leftT_mem_cell i) (h ▸ B.leftT_mem_cell i'))

/-- The θ-dart on the top of the `j`-th cell of `Q₂`; its edge lies on `p₂`. -/
def rightT (j : Fin B.m₃) : D.Dart := (OneOf.exists_mem (B.band₃.oneOf_t true j)).choose

lemma rightT_mem (j : Fin B.m₃) : B.rightT j ∈ sideArc D B.cell₃ B.y₃ true j :=
  (OneOf.exists_mem (B.band₃.oneOf_t true j)).choose_spec.1

lemma rightT_isZ (j : Fin B.m₃) : D.IsZDart (tLetters S) (B.rightT j) :=
  (OneOf.exists_mem (B.band₃.oneOf_t true j)).choose_spec.2

lemma eq_rightT {j : Fin B.m₃} {z : D.Dart} (hz : z ∈ sideArc D B.cell₃ B.y₃ true j)
    (ht : D.IsZDart (tLetters S) z) : z = B.rightT j :=
  OneOf.eq_of_mem (B.band₃.oneOf_t true j) hz (B.rightT_mem j) ht (B.rightT_isZ j)

lemma rightT_mem_cell (j : Fin B.m₃) : B.rightT j ∈ D.cellDarts (B.cell₃ j) :=
  (B.band₃.mem_sideArc (B.rightT_mem j)).1

lemma rightT_injective : Function.Injective B.rightT := fun j j' h =>
  B.band₃.injective (D.cell_eq_of_mem _ _ _ (B.rightT_mem_cell j) (h ▸ B.rightT_mem_cell j'))

/-- The contour, as a rotation of the exterior face. -/
lemma exists_rot : ∃ k, D.outside.rotate k = outerBot D B.cell₁ B.y₁ ++
    (trimQD S D (outerTop D B.cell₂ B.y₂) ++
      (outerTop D B.cell₃ B.y₃ ++ trimQD S D (outerBot D B.cell₄ B.y₄))) := by
  obtain ⟨k, hk⟩ := B.contour
  exact ⟨k, by rw [hk]; simp only [List.append_assoc]⟩

/-- The rotation of the exterior face reading the contour from `p₁`. -/
def rot : ℕ := B.exists_rot.choose

lemma rot_spec : D.outside.rotate B.rot = outerBot D B.cell₁ B.y₁ ++
    (trimQD S D (outerTop D B.cell₂ B.y₂) ++
      (outerTop D B.cell₃ B.y₃ ++ trimQD S D (outerBot D B.cell₄ B.y₄))) :=
  B.exists_rot.choose_spec

lemma edge_leftT_mem (i : Fin B.m₁) :
    D.pairing.edge (B.leftT i) ∈ outerBot D B.cell₁ B.y₁ :=
  mem_outerBot_iff.mpr ⟨i, _, B.leftT_mem i, rfl⟩

lemma edge_rightT_mem (j : Fin B.m₃) :
    D.pairing.edge (B.rightT j) ∈ outerTop D B.cell₃ B.y₃ :=
  mem_outerTop_iff.mpr ⟨j, _, B.rightT_mem j, rfl⟩

lemma mem_outside_of_mem_rot {x : D.Dart} (h : x ∈ D.outside.rotate B.rot) : x ∈ D.outside :=
  List.mem_rotate.mp h

lemma edge_leftT_mem_outside (i : Fin B.m₁) : D.pairing.edge (B.leftT i) ∈ D.outside := by
  apply B.mem_outside_of_mem_rot
  rw [B.rot_spec]
  exact List.mem_append_left _ (B.edge_leftT_mem i)

lemma edge_rightT_mem_outside (j : Fin B.m₃) : D.pairing.edge (B.rightT j) ∈ D.outside := by
  apply B.mem_outside_of_mem_rot
  rw [B.rot_spec]
  exact List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (B.edge_rightT_mem j)))

lemma rot_nodup : (D.outside.rotate B.rot).Nodup := List.nodup_rotate.mpr D.boundary.nodup

/-- `p₁` and `p₂` have no common dart. -/
lemma edge_leftT_ne_edge_rightT (i : Fin B.m₁) (j : Fin B.m₃) :
    D.pairing.edge (B.leftT i) ≠ D.pairing.edge (B.rightT j) := by
  have hn := B.rot_nodup
  rw [B.rot_spec, List.nodup_append] at hn
  exact hn.2.2 _ (B.edge_leftT_mem i) _
    (List.mem_append_right _ (List.mem_append_left _ (B.edge_rightT_mem j)))

lemma leftT_ne_rightT (i : Fin B.m₁) (j : Fin B.m₃) : B.leftT i ≠ B.rightT j := fun h =>
  B.edge_leftT_ne_edge_rightT i j (by rw [h])

/-- In the contour, `p₁` comes before `p₂`. -/
lemma pair_sublist_rot {x z : D.Dart} (hx : x ∈ outerBot D B.cell₁ B.y₁)
    (hz : z ∈ outerTop D B.cell₃ B.y₃) : [x, z] <+ D.outside.rotate B.rot := by
  rw [B.rot_spec]
  exact (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr
    (List.mem_append_right _ (List.mem_append_left _ hz)))

lemma pair_sublist_rot_left {x z : D.Dart} (h : [x, z] <+ outerBot D B.cell₁ B.y₁) :
    [x, z] <+ D.outside.rotate B.rot := by
  rw [B.rot_spec]
  exact h.trans (List.sublist_append_left _ _)

lemma pair_sublist_rot_right {x z : D.Dart} (h : [x, z] <+ outerTop D B.cell₃ B.y₃) :
    [x, z] <+ D.outside.rotate B.rot := by
  rw [B.rot_spec]
  exact ((h.trans (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)).trans
    (List.sublist_append_right _ _)

/-- The θ-darts on the contour are the edges of the darts `leftT i` and `rightT j`. -/
theorem outside_t {x : D.Dart} (hx : x ∈ D.outside) (ht : D.IsZDart (tLetters S) x) :
    (∃ i, D.pairing.edge (B.leftT i) = x) ∨ ∃ j, D.pairing.edge (B.rightT j) = x := by
  have hx' : x ∈ D.outside.rotate B.rot := List.mem_rotate.mpr hx
  rw [B.rot_spec] at hx'
  have ht' : ∀ z, D.pairing.edge z = x → D.IsZDart (tLetters S) z := fun z hz => by
    rw [← isZDart_edge, hz]
    exact ht
  simp only [List.mem_append] at hx'
  rcases hx' with h | h | h | h
  · obtain ⟨i, z, hz, rfl⟩ := mem_outerBot_iff.mp h
    exact Or.inl ⟨i, by rw [B.eq_leftT hz (ht' z rfl)]⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_outerTop_iff.mp (mem_of_mem_trimBy h)
    exact absurd (ht' z rfl) (B.band₂.not_isZDart_of_mem_sideArc hz)
  · obtain ⟨j, z, hz, rfl⟩ := mem_outerTop_iff.mp h
    exact Or.inr ⟨j, by rw [B.eq_rightT hz (ht' z rfl)]⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_outerBot_iff.mp (mem_of_mem_trimBy h)
    exact absurd (ht' z rfl) (B.band₄.not_isZDart_of_mem_sideArc hz)

variable {B}

/-- The θ-band ending at `rightT j`. -/
theorem exists_tband (hD : D.DipoleFree) (j : Fin B.m₃) :
    ∃ T : CBand S D, T.y (Fin.last _) = B.rightT j := by
  obtain ⟨T, i, hi⟩ := exists_cband hD (B.rightT_isZ j)
    (Or.inl (D.not_mem_outside _ _ (B.rightT_mem_cell j)))
  by_cases hil : i = Fin.last _
  · subst hil
    exact ⟨T, hi⟩
  · exact absurd (hi ▸ B.edge_rightT_mem_outside j) (T.edge_y_not_mem_outside hil)

variable (B) in
/-- The `j`-th θ-band of the trapezium: the band ending at `rightT j`. -/
def tband (hD : D.DipoleFree) (j : Fin B.m₃) : CBand S D := (exists_tband hD j).choose

lemma tband_last (hD : D.DipoleFree) (j : Fin B.m₃) :
    (B.tband hD j).y (Fin.last _) = B.rightT j :=
  (exists_tband hD j).choose_spec

/-- The `j`-th θ-band starts at the edge of some `leftT i`. -/
theorem exists_tband_start (hD : D.DipoleFree) (j : Fin B.m₃) :
    ∃ i, (B.tband hD j).y 0 = D.pairing.edge (B.leftT i) := by
  set T := B.tband hD j
  rcases B.outside_t T.start (T.band.isZ 0) with ⟨i, hi⟩ | ⟨j', hj'⟩
  · exact ⟨i, hi.symm⟩
  · exfalso
    apply T.not_ends_sideArc hD B.band₃ (s := true) (a := j') (b := j)
    · rw [← hj', D.pairing.edge_edge]
      exact B.rightT_mem j'
    · rw [B.tband_last hD j]
      exact B.rightT_mem j

variable (B) in
/-- The index of the cell of `Q₁` where the `j`-th θ-band starts. -/
def sigma (hD : D.DipoleFree) (j : Fin B.m₃) : Fin B.m₁ := (exists_tband_start hD j).choose

lemma tband_start (hD : D.DipoleFree) (j : Fin B.m₃) :
    (B.tband hD j).y 0 = D.pairing.edge (B.leftT (B.sigma hD j)) :=
  (exists_tband_start hD j).choose_spec

theorem sigma_injective (hD : D.DipoleFree) : Function.Injective (B.sigma hD) := by
  intro j j' h
  have h0 : (B.tband hD j).y 0 = (B.tband hD j').y 0 := by
    rw [tband_start, tband_start, h]
  have hl := (B.tband hD j).last_eq_of_y_eq (B.tband hD j') h0
  rw [tband_last, tband_last] at hl
  exact B.rightT_injective hl

variable (B) in
/-- A band from the contour to the contour ends at some `rightT j` or starts at the edge of some
`rightT j`. -/
theorem cband_ends (hD : D.DipoleFree) (T : CBand S D) :
    (∃ j, T.y (Fin.last _) = B.rightT j) ∨ ∃ j, T.y 0 = D.pairing.edge (B.rightT j) := by
  rcases B.outside_t T.start (T.band.isZ 0) with ⟨i, hi⟩ | ⟨j, hj⟩
  · rcases B.outside_t T.stop (isZDart_edge.mpr (T.band.isZ _)) with ⟨i', hi'⟩ | ⟨j, hj⟩
    · exfalso
      apply T.not_ends_sideArc hD B.band₁ (s := false) (a := i) (b := i')
      · rw [← hi, D.pairing.edge_edge]
        exact B.leftT_mem i
      · rw [← D.pairing.edge.injective hi']
        exact B.leftT_mem i'
    · exact Or.inl ⟨j, (D.pairing.edge.injective hj).symm⟩
  · exact Or.inr ⟨j, hj.symm⟩

theorem sigma_surjective (hD : D.DipoleFree) : Function.Surjective (B.sigma hD) := by
  intro i
  obtain ⟨T, a, ha⟩ := exists_cband hD (isZDart_edge.mpr (B.leftT_isZ i))
    (Or.inr (by rw [D.pairing.edge_edge]; exact D.not_mem_outside _ _ (B.leftT_mem_cell i)))
  have ha0 : a = 0 := by
    by_contra h
    exact T.y_not_mem_outside h (ha ▸ B.edge_leftT_mem_outside i)
  subst ha0
  rcases B.cband_ends hD T with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨j, B.leftT_injective (D.pairing.edge.injective ?_)⟩
    rw [← tband_start, ← ha]
    exact (B.tband hD j).start_eq_of_last_eq T (by rw [tband_last, hj])
  · exact absurd (ha.symm.trans hj) (B.edge_leftT_ne_edge_rightT i j)

/-- **Distinct θ-bands of a trapezium have no common cell.** -/
theorem tband_disjoint (hD : D.DipoleFree) {j j' : Fin B.m₃} {r : Fin ((B.tband hD j).len + 1)}
    {r' : Fin ((B.tband hD j').len + 1)}
    (h : (B.tband hD j).cell r = (B.tband hD j').cell r') : j = j' := by
  have hm : (B.tband hD j').y r'.succ ∈ D.cellDarts ((B.tband hD j).cell r) := by
    rw [h]
    exact (B.tband hD j').y_mem r'
  rcases ((B.tband hD j).band.step r).only _ hm ((B.tband hD j').band.isZ _) with h1 | h1
  · exfalso
    have h2 : (B.tband hD j).reverse.y r.castSucc.rev = (B.tband hD j').y r'.succ := by
      show D.pairing.edge ((B.tband hD j).y r.castSucc.rev.rev) = _
      rw [Fin.rev_rev, h1]
    have h3 := (B.tband hD j).reverse.last_eq_of_y_eq (B.tband hD j') h2
    change D.pairing.edge ((B.tband hD j).y (Fin.rev (Fin.last _))) = _ at h3
    rw [Fin.rev_last, tband_start, D.pairing.edge_edge] at h3
    exact B.leftT_ne_rightT _ _ (h3.trans (tband_last hD j'))
  · have h3 := (B.tband hD j).last_eq_of_y_eq (B.tband hD j') h1.symm
    rw [tband_last, tband_last] at h3
    exact B.rightT_injective h3

/-- **Every cell lies on a θ-band of the trapezium.** -/
theorem exists_tband_cell (hD : D.DipoleFree) (c : D.Cell) :
    ∃ j r, (B.tband hD j).cell r = c := by
  have hb : D.IsBandCell (tLetters S) c := isBandCell_of_twoOf (mRels_twoOf_t S (D.relator_mem c))
  obtain ⟨x, hx, -, -, -, hxZ, -⟩ := hb
  obtain ⟨T, i, hi⟩ := exists_cband hD hxZ (Or.inl (D.not_mem_outside _ _ hx))
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact D.not_mem_outside _ _ hx (hi ▸ T.start)
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi0
  have hc : T.cell r = c := D.cell_eq_of_mem _ _ _ (T.y_mem r) (hi ▸ hx)
  subst hc
  rcases B.cband_ends hD T with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨r', hr'⟩ := T.cell_eq_of_last_eq (B.tband hD j) (by rw [hj, tband_last]) r
    exact ⟨j, r', hr'.symm⟩
  · obtain ⟨r', hr'⟩ := T.cell_eq_of_start_eq_reverse (B.tband hD j) (by
      rw [hj]
      show _ = D.pairing.edge ((B.tband hD j).y (Fin.rev 0))
      rw [Fin.rev_zero, tband_last]) r
    exact ⟨j, r', hr'.symm⟩

end TrapeziumBoundary

end SDiagram

end

end BurnsideDehn
