/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.MapCut

/-!
# Subdiagrams bounded by simple closed paths

A simple closed path `g 0, …, g (k-1)` in a van Kampen diagram (W20 §2.1) cuts the diagram into
two sides (`BurnsideDehn.MapCut.cut_not_components`). The side `s` of the path not containing the
exterior face is a subdiagram: its cells are the cells on side `s`, its contour is the new face
created on that side, and its contour label is the label of the path (`s = true`) or its inverse
(`s = false`).

Sides are named by the new faces of `BurnsideDehn.MapCut.cut`: side `false` contains the faces of
the darts `g i`, side `true` the faces of the opposite darts `edge (g i)`.

## Main definitions

* `BurnsideDehn.Diagram.pathLabel`: the label of a closed path.
* `BurnsideDehn.Diagram.OnSide`: a dart of the cut lies on side `s` of the path.
* `BurnsideDehn.Diagram.CellOnSide`: a cell lies on side `s` of the path.
* `BurnsideDehn.Diagram.subdiagram`: the subdiagram on side `s`, when the exterior face is not on
  side `s`.

## Main results

* `BurnsideDehn.Diagram.exists_side_outside`: the combinatorial Jordan curve theorem for diagrams:
  if the path lies in the component of the exterior face, the exterior face lies on exactly one
  side.
* `BurnsideDehn.Diagram.cellOnSide_or`, `BurnsideDehn.Diagram.not_cellOnSide_both`: every cell in
  the component of the path lies on exactly one side.
* `BurnsideDehn.Diagram.sideWord_true`, `BurnsideDehn.Diagram.sideWord_false`: the contour label of
  the subdiagram.
* `BurnsideDehn.Diagram.area_subdiagram_add`: the area of the inside plus the area of the rest is
  the area of the diagram.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

noncomputable section

namespace MapCut

/-- The index of the `i`-th dart of the new face on side `s`, read along the face permutation:
the new face `true` is read forwards, the new face `false` backwards. -/
def sideIndex {k : ℕ} (s : Bool) (i : Fin k) : Fin k := if s then i else Fin.rev i

lemma sideIndex_sideIndex {k : ℕ} (s : Bool) (i : Fin k) : sideIndex s (sideIndex s i) = i := by
  cases s <;> simp [sideIndex]

lemma sideIndex_injective {k : ℕ} (s : Bool) : Function.Injective (sideIndex (k := k) s) :=
  fun i j h => by rw [← sideIndex_sideIndex s i, h, sideIndex_sideIndex]

/-- The `i`-th dart of the new face on side `s`. -/
def sideDart {k : ℕ} (s : Bool) (i : Fin k) : Bool × Fin k := (s, sideIndex s i)

/-- The `i`-th dart of the new face on the other side, read backwards. -/
def holeDart {k : ℕ} (s : Bool) (i : Fin k) : Bool × Fin k := (!s, sideIndex s i)

lemma finRotate_rev {k : ℕ} (i : Fin k) :
    finRotate k (Fin.rev (finRotate k i)) = Fin.rev i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [Fin.val_rev, val_finRotate]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h' : (i : ℕ) + 1 = k := by omega
    rw [h', Nat.mod_self, show k - (0 + 1) + 1 = k by omega, Nat.mod_self]
    omega

lemma turn_sideDart {k : ℕ} (s : Bool) (i : Fin k) :
    PolygonSphere.turn (finRotate k) (sideDart s i) = sideDart s (finRotate k i) := by
  cases s
  · simp only [PolygonSphere.turn, sideDart, sideIndex, Bool.false_eq_true, ite_false,
      Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    rw [Perm.inv_def, Equiv.symm_apply_eq, finRotate_rev]
  · rfl

lemma turn_holeDart {k : ℕ} (s : Bool) (i : Fin k) :
    PolygonSphere.turn (finRotate k) (holeDart s (finRotate k i)) = holeDart s i := by
  cases s
  · simp only [PolygonSphere.turn, holeDart, sideIndex, Bool.false_eq_true, ite_false,
      Bool.not_false, ite_true, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    exact finRotate_rev i
  · simp only [PolygonSphere.turn, holeDart, sideIndex, ite_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    rw [Perm.inv_def, Equiv.symm_apply_apply]

end MapCut

namespace Diagram

open MapCut

variable {P : Presentation X} {w : Word X} (D : Diagram P w) {k : ℕ} (g : Fin k → D.Dart)

/-- The labels of the darts of the cut along `g`: the new darts on side `true` carry the labels of
the path, those on side `false` their inverses. -/
def cutLabel : D.Dart ⊕ Bool × Fin k → X × Bool
  | Sum.inl x => D.label x
  | Sum.inr (b, i) => if b then D.label (g i) else invLetter (D.label (g i))

@[simp] lemma cutLabel_inl (x : D.Dart) : D.cutLabel g (Sum.inl x) = D.label x := rfl

/-- The label of the closed path `g 0, …, g (k-1)`. -/
def pathLabel : Word X := (List.finRange k).map fun i => D.label (g i)

/-- The darts of the contour of the side `s` of the path. -/
def sideList (s : Bool) : List (D.Dart ⊕ Bool × Fin k) :=
  (List.finRange k).map fun i => Sum.inr (sideDart s i)

/-- The contour label of the side `s` of the path. -/
def sideWord (s : Bool) : Word X := (D.sideList (k := k) s).map (D.cutLabel g)

lemma length_sideWord (s : Bool) : (D.sideWord g s).length = k := by
  simp [sideWord, sideList]

/-- The contour label of side `true` is the label of the path. -/
lemma sideWord_true : D.sideWord g true = D.pathLabel g := by
  simp only [sideWord, sideList, pathLabel, List.map_map]
  rfl

/-- The contour label of side `false` is the inverse of the label of the path. -/
lemma sideWord_false : D.sideWord g false = FreeGroup.invRev (D.pathLabel g) := by
  simp only [sideWord, sideList, pathLabel, FreeGroup.invRev, List.map_map, ← List.map_reverse,
    List.finRange_reverse]
  rfl

lemma cutLabel_holeDart (s : Bool) (i : Fin k) :
    D.cutLabel g (Sum.inr (holeDart s i)) = invLetter (D.cutLabel g (Sum.inr (sideDart s i))) := by
  cases s <;> simp [cutLabel, holeDart, sideDart]

variable {D g} (hγ : SimpleClosedPath D.pairing k g)

lemma cutLabel_edge (z : D.Dart ⊕ Bool × Fin k) :
    D.cutLabel g ((cut hγ).edge z) = invLetter (D.cutLabel g z) := by
  rcases z with y | ⟨b, i⟩
  · rcases dart_cases (M := D.pairing) (g := g) y with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hg, he⟩
    · rw [cut_edge, cutEdge_inl_g hγ]
      rfl
    · rw [cut_edge, cutEdge_inl_edge hγ]
      simp [cutLabel, D.paired]
    · rw [cut_edge, cutEdge_inl_other hg he]
      exact D.paired y
  · cases b
    · rw [cut_edge, cutEdge_inr_false hγ]
      simp [cutLabel]
    · rw [cut_edge, cutEdge_inr_true hγ]
      simp [cutLabel, D.paired]

/-- The dart `z` of the cut lies on side `s` of the path. -/
def OnSide (s : Bool) (z : D.Dart ⊕ Bool × Fin k) : Prop :=
  (cut hγ).components z (Sum.inr (s, ⟨0, hγ.pos⟩))

instance (s : Bool) : DecidablePred (OnSide hγ s) := Classical.decPred _

lemma onSide_iff_of_components {s : Bool} {z z' : D.Dart ⊕ Bool × Fin k}
    (h : (cut hγ).components z z') : OnSide hγ s z ↔ OnSide hγ s z' :=
  ⟨fun hz => (cut hγ).components.trans' ((cut hγ).components.symm' h) hz,
    fun hz => (cut hγ).components.trans' h hz⟩

lemma onSide_face (s : Bool) (z : D.Dart ⊕ Bool × Fin k) :
    OnSide hγ s ((cut hγ).face z) ↔ OnSide hγ s z :=
  (onSide_iff_of_components hγ ((cut hγ).face_le_components SameCycle.rfl.apply_right)).symm

lemma onSide_edge (s : Bool) (z : D.Dart ⊕ Bool × Fin k) :
    OnSide hγ s ((cut hγ).edge z) ↔ OnSide hγ s z :=
  (onSide_iff_of_components hγ ((cut hγ).edge_le_components SameCycle.rfl.apply_right)).symm

lemma onSide_inr (b : Bool) (i : Fin k) : OnSide hγ b (Sum.inr (b, i)) :=
  cut_components_inr hγ b i _

/-- A new dart lies on side `s` exactly if it belongs to the new face `s`. -/
lemma onSide_inr_iff (s b : Bool) (i : Fin k) : OnSide hγ s (Sum.inr (b, i)) ↔ b = s := by
  constructor
  · intro h
    by_contra hbs
    have hD := D.genusZero
    cases s <;> cases b
    · exact hbs rfl
    · exact cut_not_components hγ hD i ⟨0, hγ.pos⟩ h
    · exact cut_not_components hγ hD ⟨0, hγ.pos⟩ i ((cut hγ).components.symm' h)
    · exact hbs rfl
  · rintro rfl
    exact onSide_inr hγ b i

/-- The cell `c` lies on side `s` of the path. -/
def CellOnSide (s : Bool) (c : D.Cell) : Prop := ∀ x ∈ D.cellDarts c, OnSide hγ s (Sum.inl x)

instance (s : Bool) : DecidablePred (CellOnSide hγ s) := Classical.decPred _

lemma components_inl_of_mem {c : D.Cell} {x y : D.Dart} (hx : x ∈ D.cellDarts c)
    (hy : y ∈ D.cellDarts c) : (cut hγ).components (Sum.inl x) (Sum.inl y) := by
  apply (cut hγ).face_le_components
  rw [cut_face]
  exact sameCycle_sumCongr_inl.mpr ⟨y, rfl, (D.cellDarts_isBoundary c).sameCycle hx hy⟩

lemma cellOnSide_of_mem {s : Bool} {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (h : OnSide hγ s (Sum.inl x)) : CellOnSide hγ s c :=
  fun _ hy => (onSide_iff_of_components hγ (components_inl_of_mem hγ hx hy)).mp h

/-- Every cell in the component of the path lies on one of the two sides. -/
theorem cellOnSide_or {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c) {i : Fin k}
    (hc : D.pairing.components x (g i)) : CellOnSide hγ true c ∨ CellOnSide hγ false c := by
  rcases cut_components_of_components hγ hc ⟨0, hγ.pos⟩ with h | h
  · exact Or.inl (cellOnSide_of_mem hγ hx h)
  · exact Or.inr (cellOnSide_of_mem hγ hx h)

/-- No cell lies on both sides of the path. -/
theorem not_cellOnSide_both (c : D.Cell) : ¬ (CellOnSide hγ true c ∧ CellOnSide hγ false c) := by
  rintro ⟨h1, h2⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (D.cellDarts_ne_nil c)
  exact cut_not_components hγ D.genusZero ⟨0, hγ.pos⟩ ⟨0, hγ.pos⟩
    ((cut hγ).components.trans' ((cut hγ).components.symm' (h1 x hx)) (h2 x hx))

/-- **Combinatorial Jordan curve theorem for diagrams.** If a simple closed path lies in the
component of the exterior face, the exterior face lies on exactly one side `s` of the path. -/
theorem exists_side_outside {x₀ : D.Dart} (hx₀ : x₀ ∈ D.outside) {i : Fin k}
    (hc : D.pairing.components x₀ (g i)) :
    ∃ s, (∀ x ∈ D.outside, OnSide hγ s (Sum.inl x)) ∧
      ∀ x ∈ D.outside, ¬ OnSide hγ (!s) (Sum.inl x) := by
  have hall : ∀ s, OnSide hγ s (Sum.inl x₀) → ∀ x ∈ D.outside, OnSide hγ s (Sum.inl x) := by
    intro s hs x hx
    refine (onSide_iff_of_components hγ ?_).mp hs
    apply (cut hγ).face_le_components
    rw [cut_face]
    exact sameCycle_sumCongr_inl.mpr ⟨x, rfl, D.boundary.sameCycle hx₀ hx⟩
  have hnot : ∀ s x, OnSide hγ s (Sum.inl x) → ¬ OnSide hγ (!s) (Sum.inl x) := by
    intro s x h1 h2
    have h := (cut hγ).components.trans' ((cut hγ).components.symm' h1) h2
    cases s
    · exact cut_not_components hγ D.genusZero _ _ ((cut hγ).components.symm' h)
    · exact cut_not_components hγ D.genusZero _ _ h
  rcases cut_components_of_components hγ hc ⟨0, hγ.pos⟩ with h | h
  · exact ⟨true, hall true h, fun x hx => hnot true x (hall true h x hx)⟩
  · exact ⟨false, hall false h, fun x hx => hnot false x (hall false h x hx)⟩

section Subdiagram

variable (s : Bool)

lemma sideList_boundary : IsBoundary (cut hγ).face (D.sideList s) :=
  (finRange_boundary k).map (fun i => Sum.inr (sideDart s i))
    (fun i j h => sideIndex_injective s (congrArg Prod.snd (Sum.inr.inj h)))
    (fun i => by rw [cut_face, Equiv.sumCongr_apply, Sum.map_inr, turn_sideDart])

lemma onSide_of_mem_sideList {z : D.Dart ⊕ Bool × Fin k} (hz : z ∈ D.sideList s) :
    OnSide hγ s z := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
  exact onSide_inr hγ s _

lemma onSide_cellDarts {c : D.Cell} (hc : CellOnSide hγ s c) :
    ∀ z ∈ (D.cellDarts c).map Sum.inl, OnSide hγ s z := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact hc x hx

/-- The faces of the restriction to side `s`. -/
lemma restrict_boundary {zs : List (D.Dart ⊕ Bool × Fin k)} (hz : ∀ z ∈ zs, OnSide hγ s z)
    (hb : IsBoundary (cut hγ).face zs) :
    IsBoundary ((cut hγ).restrict (OnSide hγ s) (onSide_face hγ s) (onSide_edge hγ s)).face
      (zs.attachWith (OnSide hγ s) hz) :=
  hb.lift hz _ (fun _ _ => rfl)

lemma cellDarts_boundary (c : D.Cell) :
    IsBoundary (cut hγ).face ((D.cellDarts c).map Sum.inl) :=
  (D.cellDarts_isBoundary c).map Sum.inl Sum.inl_injective (fun _ => rfl)

variable (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x))
include hext

lemma exists_cell_of_onSide (z : {z // OnSide hγ s z})
    (hz : z ∉ (D.sideList s).attachWith (OnSide hγ s) (fun _ => onSide_of_mem_sideList hγ s)) :
    ∃ c : {c : D.Cell // CellOnSide hγ s c},
      z ∈ ((D.cellDarts c.1).map Sum.inl).attachWith (OnSide hγ s) (onSide_cellDarts hγ s c.2) := by
  obtain ⟨z, hzs⟩ := z
  rcases z with x | ⟨b, i⟩
  · have hxo : x ∉ D.outside := fun hm => hext x hm hzs
    obtain ⟨c, hc⟩ := D.exists_cell x hxo
    refine ⟨⟨c, cellOnSide_of_mem hγ hc hzs⟩, ?_⟩
    rw [List.mem_attachWith]
    exact List.mem_map.mpr ⟨x, hc, rfl⟩
  · exfalso
    apply hz
    rw [List.mem_attachWith]
    have hb : b = s := (onSide_inr_iff hγ s b i).mp hzs
    subst hb
    refine List.mem_map.mpr ⟨sideIndex b i, List.mem_finRange _, ?_⟩
    simp only [sideDart, sideIndex_sideIndex]

/-- The subdiagram on side `s` of a simple closed path, when the exterior face is not on side `s`:
its darts are the darts of the cut on side `s`, its contour is the new face `s`, its cells are the
cells on side `s`. Its contour label is `sideWord D g s`. -/
def subdiagram : Diagram P (D.sideWord g s) where
  Dart := {z // OnSide hγ s z}
  pairing := (cut hγ).restrict (OnSide hγ s) (onSide_face hγ s) (onSide_edge hγ s)
  genusZero := by
    convert (cut hγ).restrict_genusZero (OnSide hγ s) (cut_genusZero hγ D.genusZero)
      (onSide_face hγ s) (onSide_edge hγ s)
  label := D.cutLabel g ∘ Subtype.val
  paired := fun z => cutLabel_edge hγ z.val
  outside := (D.sideList s).attachWith (OnSide hγ s) (fun _ => onSide_of_mem_sideList hγ s)
  boundary := restrict_boundary hγ s _ (sideList_boundary hγ s)
  word := List.attachWith_map_val _
  interior := interior_of_cells (P := P)
    (fun c : {c : D.Cell // CellOnSide hγ s c} =>
      ((D.cellDarts c.1).map Sum.inl).attachWith (OnSide hγ s) (onSide_cellDarts hγ s c.2))
    (fun c => restrict_boundary hγ s _ (cellDarts_boundary hγ c.1))
    (exists_cell_of_onSide hγ s hext)
    (fun c => D.relator c.1) (fun c => D.relator_mem c.1) (fun c => D.inverted c.1)
    (fun c => by
      simpa only [Function.comp_def, List.attachWith_map_val, List.map_map, cutLabel_inl] using
        D.cellLabel_eq' c.1)
  Cell := {c : D.Cell // CellOnSide hγ s c}
  cellDarts := fun c =>
    ((D.cellDarts c.1).map Sum.inl).attachWith (OnSide hγ s) (onSide_cellDarts hγ s c.2)
  cellDarts_isBoundary := fun c => restrict_boundary hγ s _ (cellDarts_boundary hγ c.1)
  cellDarts_ne_nil := fun c hc => by
    apply D.cellDarts_ne_nil c.1
    have h' := congrArg List.length hc
    simp only [List.length_attachWith, List.length_map, List.length_nil] at h'
    exact List.eq_nil_of_length_eq_zero h'
  not_mem_outside := fun c z hz ho => by
    rw [List.mem_attachWith] at hz ho
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hz
    obtain ⟨i, -, hi⟩ := List.mem_map.mp ho
    rw [← hx] at hi
    exact Sum.inr_ne_inl hi
  exists_cell := exists_cell_of_onSide hγ s hext
  cell_eq_of_mem := fun c c' z hz hz' => by
    rw [List.mem_attachWith] at hz hz'
    obtain ⟨x, hx, hxz⟩ := List.mem_map.mp hz
    obtain ⟨x', hx', hxz'⟩ := List.mem_map.mp hz'
    rw [← hxz'] at hxz
    cases Sum.inl.inj hxz
    exact Subtype.ext (D.cell_eq_of_mem c.1 c'.1 x hx hx')
  relator := fun c => D.relator c.1
  relator_mem := fun c => D.relator_mem c.1
  inverted := fun c => D.inverted c.1
  cellLabel_eq' := fun c => by
    simpa only [Function.comp_def, List.attachWith_map_val, List.map_map, cutLabel_inl] using
      D.cellLabel_eq' c.1

lemma area_subdiagram : (subdiagram hγ s hext).area = Fintype.card {c : D.Cell // CellOnSide hγ s c} :=
  rfl

/-- The area of the subdiagram plus the number of cells not on its side is the area of the
diagram. -/
theorem area_subdiagram_add :
    (subdiagram hγ s hext).area + Fintype.card {c : D.Cell // ¬ CellOnSide hγ s c} = D.area := by
  rw [area_subdiagram, Fintype.card_subtype_compl, area]
  have := Fintype.card_subtype_le (CellOnSide hγ s)
  omega

end Subdiagram

end Diagram

end

end BurnsideDehn
