/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Basic
import OAI.Geometry.HyperbolicGroups.WordPictureLiteral

/-!
# Building van Kampen diagrams

The constructions of openai/math's `WordPicture` layer (one relator disk, mirror image, rotation of
the contour, connected sum at exterior corners, a thickened edge, folding two adjacent contour
edges with mutually inverse labels), lifted to `Diagram` so that the cells, their relators and
their orientations are carried along, with the number of cells tracked.

## Main results

* `BurnsideDehn.Diagram.polygon`: one cell, with contour label a nonempty relator.
* `BurnsideDehn.Diagram.append`, `BurnsideDehn.Diagram.conjugate`: contour labels `u v` and
  `q u q⁻¹`, with at most the sum of the areas, resp. the same area bound.
* `BurnsideDehn.Diagram.exists_of_free_eq`: if `w` and `v` are equal in `F(X)`, a diagram with
  contour label `w` gives one with contour label `v` and no more cells.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

noncomputable section

namespace Diagram
variable {P : Presentation X}

/-- Transport a diagram along an equality of contour labels. -/
def cast {w w' : Word X} (D : Diagram P w) (h : w = w') : Diagram P w' := h ▸ D

@[simp] lemma area_cast {w w' : Word X} (D : Diagram P w) (h : w = w') :
    (D.cast h).area = D.area := by
  subst h
  rfl

/-- The diagram with no darts and no cells; its contour label is the empty word. -/
def empty (P : Presentation X) : Diagram P [] where
  toWordPicture := WordPicture.empty P.rels
  Cell := Empty
  cellDarts := fun c => c.elim
  cellDarts_isBoundary := fun c => c.elim
  cellDarts_ne_nil := fun c => c.elim
  not_mem_outside := fun c => c.elim
  exists_cell := fun x => PEmpty.elim x
  cell_eq_of_mem := fun c => c.elim
  relator := fun c => c.elim
  relator_mem := fun c => c.elim
  inverted := fun c => c.elim
  cellLabel_eq' := fun c => c.elim

@[simp] lemma area_empty (P : Presentation X) : (empty P).area = 0 := Fintype.card_empty

lemma finRange_reverse_map_ne_nil {r : Word X} (hne : r ≠ []) :
    (List.finRange r.length).reverse.map (fun i => (false, i)) ≠ [] := by
  have h : 0 < r.length := List.length_pos_iff.mpr hne
  intro he
  have h' := congrArg List.length he
  simp only [List.length_map, List.length_reverse, List.length_finRange, List.length_nil] at h'
  omega

/-- A single cell bounded by the relator `r ≠ []` (openai/math's `WordPicture.polygon`); the
contour label is `r` and the cell's label is `r` read from the first letter. -/
def polygon {r : Word X} (hr : r ∈ P.rels) (hne : r ≠ []) : Diagram P r where
  toWordPicture := WordPicture.polygon hr hne
  Cell := Unit
  cellDarts := fun _ => (List.finRange r.length).reverse.map (fun i => (false, i))
  cellDarts_isBoundary := fun _ =>
    (finRange_boundary _).reverse.map (fun i => (false, i))
      (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  cellDarts_ne_nil := fun _ => finRange_reverse_map_ne_nil hne
  not_mem_outside := by
    intro _ x hx ho
    change x ∈ (List.finRange r.length).map (fun i => (true, i)) at ho
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, hj⟩ := List.mem_map.mp ho
    cases congrArg Prod.fst hj
  exists_cell := by
    rintro ⟨b, i⟩ hx
    refine ⟨(), ?_⟩
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    | false => exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  cell_eq_of_mem := fun _ _ _ _ _ => rfl
  relator := fun _ => r
  relator_mem := fun _ => hr
  inverted := fun _ => false
  cellLabel_eq' := fun _ => by
    have he : List.map (fun x : Bool × Fin r.length => if x.1 then r[x.2.val] else invLetter r[x.2.val])
        ((List.finRange r.length).reverse.map (fun i => (false, i))) = FreeGroup.invRev r := by
      simp only [List.map_map, Function.comp_def, Bool.false_eq_true, ite_false, List.map_reverse]
      change ((List.finRange r.length).map (invLetter ∘ fun i => r[i.val])).reverse = _
      rw [← List.map_map, List.map_getElem_finRange]
      rfl
    change FreeGroup.invRev (List.map (fun x : Bool × Fin r.length =>
      if x.1 then r[x.2.val] else invLetter r[x.2.val])
        ((List.finRange r.length).reverse.map (fun i => (false, i)))) = r
    rw [he, FreeGroup.invRev_invRev]

@[simp] lemma area_polygon {r : Word X} (hr : r ∈ P.rels) (hne : r ≠ []) :
    (polygon hr hne).area = 1 := Fintype.card_unit

section Mirror
variable {w : Word X} (D : Diagram P w)

/-- The mirror image: reverses the orientation of every face; the contour label becomes `w⁻¹`
and every cell changes orientation. -/
def mirror : Diagram P (FreeGroup.invRev w) where
  toWordPicture := D.toWordPicture.mirror
  Cell := D.Cell
  cellDarts := fun c => (D.cellDarts c).reverse
  cellDarts_isBoundary := fun c => (D.cellDarts_isBoundary c).reverse
  cellDarts_ne_nil := fun c h => D.cellDarts_ne_nil c (List.reverse_eq_nil_iff.mp h)
  not_mem_outside := fun c x hx ho =>
    D.not_mem_outside c x (List.mem_reverse.mp hx) (List.mem_reverse.mp ho)
  exists_cell := fun x hx => by
    obtain ⟨c, hc⟩ := D.exists_cell x (fun h => hx (List.mem_reverse.mpr h))
    exact ⟨c, List.mem_reverse.mpr hc⟩
  cell_eq_of_mem := fun c c' x h h' =>
    D.cell_eq_of_mem c c' x (List.mem_reverse.mp h) (List.mem_reverse.mp h')
  relator := D.relator
  relator_mem := D.relator_mem
  inverted := fun c => !D.inverted c
  cellLabel_eq' := fun c => by
    change FreeGroup.invRev (List.map (invLetter ∘ D.label) (D.cellDarts c).reverse) = _
    have h1 : FreeGroup.invRev (List.map (invLetter ∘ D.label) (D.cellDarts c).reverse) =
        (D.cellDarts c).map D.label := by
      simp [FreeGroup.invRev, List.map_reverse, Function.comp_def, invLetter]
    rw [h1, D.cellDarts_label]

@[simp] lemma area_mirror : D.mirror.area = D.area := rfl

/-- Rotation of the contour: the same map, with the contour read from another starting dart. -/
def rotate (n : ℕ) : Diagram P (w.rotate n) where
  toWordPicture := D.toWordPicture.rotate n
  Cell := D.Cell
  cellDarts := D.cellDarts
  cellDarts_isBoundary := D.cellDarts_isBoundary
  cellDarts_ne_nil := D.cellDarts_ne_nil
  not_mem_outside := fun c x hx ho => D.not_mem_outside c x hx (List.mem_rotate.mp ho)
  exists_cell := fun x hx => D.exists_cell x (fun h => hx (List.mem_rotate.mpr h))
  cell_eq_of_mem := D.cell_eq_of_mem
  relator := D.relator
  relator_mem := D.relator_mem
  inverted := D.inverted
  cellLabel_eq' := D.cellLabel_eq'

@[simp] lemma area_rotate (n : ℕ) : (D.rotate n).area = D.area := rfl

end Mirror

/-- A single edge with both sides on the exterior face (openai/math's `freePair`): contour label
`a a⁻¹`, no cells. -/
def freePair (P : Presentation X) (a : X × Bool) : Diagram P [a, invLetter a] where
  toWordPicture := WordPicture.freePair P.rels a
  Cell := Empty
  cellDarts := fun c => c.elim
  cellDarts_isBoundary := fun c => c.elim
  cellDarts_ne_nil := fun c => c.elim
  not_mem_outside := fun c => c.elim
  exists_cell := fun x hx => absurd ((by decide : ∀ y : Bool, y ∈ [false, true]) x) hx
  cell_eq_of_mem := fun c => c.elim
  relator := fun c => c.elim
  relator_mem := fun c => c.elim
  inverted := fun c => c.elim
  cellLabel_eq' := fun c => c.elim

@[simp] lemma area_freePair (P : Presentation X) (a : X × Bool) : (freePair P a).area = 0 :=
  Fintype.card_empty

section Append
variable {u v : Word X} (D : Diagram P u) (E : Diagram P v)

/-- Concatenation of contour labels by a connected sum at exterior corners (openai/math's
`appendNonempty`); the cells are those of both diagrams. -/
def appendNonempty (hd : D.outside ≠ []) (he : E.outside ≠ []) : Diagram P (u ++ v) where
  toWordPicture := D.toWordPicture.appendNonempty E.toWordPicture hd he
  Cell := D.Cell ⊕ E.Cell
  cellDarts := Sum.elim (fun c => (D.cellDarts c).map Sum.inl) (fun c => (E.cellDarts c).map Sum.inr)
  cellDarts_isBoundary := by
    intro c
    cases c with
    | inl c =>
      exact ((D.cellDarts_isBoundary c).map (Sum.inl (β := E.Dart)) Sum.inl_injective
        (fun _ => rfl)).splice_away
        (by
          simp only [List.mem_map]
          rintro ⟨y, hy, he'⟩
          exact D.not_mem_outside c y hy (Sum.inl.inj he' ▸ List.getLast_mem hd))
        (by simp)
    | inr c =>
      exact ((E.cellDarts_isBoundary c).map (Sum.inr (α := D.Dart)) Sum.inr_injective
        (fun _ => rfl)).splice_away
        (by simp)
        (by
          simp only [List.mem_map]
          rintro ⟨y, hy, he'⟩
          exact E.not_mem_outside c y hy (Sum.inr.inj he' ▸ List.getLast_mem he))
  cellDarts_ne_nil := by
    intro c
    cases c with
    | inl c => exact fun h => D.cellDarts_ne_nil c (List.map_eq_nil_iff.mp h)
    | inr c => exact fun h => E.cellDarts_ne_nil c (List.map_eq_nil_iff.mp h)
  not_mem_outside := by
    intro c x hx ho
    change x ∈ D.outside.map Sum.inl ++ E.outside.map Sum.inr at ho
    cases c with
    | inl c =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ho
        exact D.not_mem_outside c y hy (Sum.inl.inj hzy ▸ hz)
      · obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ho
        cases hzy
    | inr c =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ho
        cases hzy
      · obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ho
        exact E.not_mem_outside c y hy (Sum.inr.inj hzy ▸ hz)
  exists_cell := by
    intro x hx
    change x ∉ D.outside.map Sum.inl ++ E.outside.map Sum.inr at hx
    cases x with
    | inl y =>
      obtain ⟨c, hc⟩ := D.exists_cell y (fun h => hx (List.mem_append_left _ (List.mem_map_of_mem h)))
      exact ⟨Sum.inl c, List.mem_map_of_mem hc⟩
    | inr y =>
      obtain ⟨c, hc⟩ := E.exists_cell y (fun h => hx (List.mem_append_right _ (List.mem_map_of_mem h)))
      exact ⟨Sum.inr c, List.mem_map_of_mem hc⟩
  cell_eq_of_mem := by
    intro c c' x h h'
    cases c with
    | inl c =>
      cases c' with
      | inl c' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        obtain ⟨y', hy', he'⟩ := List.mem_map.mp h'
        cases he'
        rw [D.cell_eq_of_mem c c' y hy hy']
      | inr c' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        obtain ⟨y', hy', he'⟩ := List.mem_map.mp h'
        cases he'
    | inr c =>
      cases c' with
      | inl c' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        obtain ⟨y', hy', he'⟩ := List.mem_map.mp h'
        cases he'
      | inr c' =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        obtain ⟨y', hy', he'⟩ := List.mem_map.mp h'
        cases he'
        rw [E.cell_eq_of_mem c c' y hy hy']
  relator := Sum.elim D.relator E.relator
  relator_mem := by
    intro c
    cases c with
    | inl c => exact D.relator_mem c
    | inr c => exact E.relator_mem c
  inverted := Sum.elim D.inverted E.inverted
  cellLabel_eq' := by
    intro c
    cases c with
    | inl c =>
      change FreeGroup.invRev (List.map (Sum.elim D.label E.label) ((D.cellDarts c).map Sum.inl)) = _
      simpa only [List.map_map, Function.comp_def, Sum.elim_inl] using D.cellLabel_eq' c
    | inr c =>
      change FreeGroup.invRev (List.map (Sum.elim D.label E.label) ((E.cellDarts c).map Sum.inr)) = _
      simpa only [List.map_map, Function.comp_def, Sum.elim_inr] using E.cellLabel_eq' c

@[simp] lemma area_appendNonempty (hd : D.outside ≠ []) (he : E.outside ≠ []) :
    (D.appendNonempty E hd he).area = D.area + E.area := Fintype.card_sum

lemma eq_nil_of_outside_eq_nil {w : Word X} (D : Diagram P w) (h : D.outside = []) : w = [] := by
  rw [← D.contour_label, h, List.map_nil]

/-- Concatenation of contour labels. If one contour is empty, the other diagram is used as it is
(dropping the cells of the diagram with empty contour). -/
def append : Diagram P (u ++ v) := by
  classical
  exact if hd : D.outside = [] then
      E.cast (by rw [eq_nil_of_outside_eq_nil D hd, List.nil_append])
    else if he : E.outside = [] then
      D.cast (by rw [eq_nil_of_outside_eq_nil E he, List.append_nil])
    else D.appendNonempty E hd he

lemma area_append_le : (D.append E).area ≤ D.area + E.area := by
  classical
  unfold append
  by_cases hd : D.outside = []
  · rw [dite_eq_left hd, area_cast]
    omega
  · rw [dite_eq_right hd]
    by_cases he : E.outside = []
    · rw [dite_eq_left he, area_cast]
      omega
    · rw [dite_eq_right he, area_appendNonempty]

end Append

section Conjugate
variable {w : Word X} (D : Diagram P w)

/-- Contour label `a w a⁻¹`: attach a thickened edge at an exterior corner and rotate. -/
def conjugateLetter (a : X × Bool) : Diagram P (a :: (w ++ [invLetter a])) :=
  ((D.append (freePair P (invLetter a))).rotate (w.length + 1)).cast (by
    rw [invLetter_invLetter]
    have hh := List.rotate_append_length_eq (w ++ [invLetter a]) [a]
    simpa only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] using hh)

lemma area_conjugateLetter_le (a : X × Bool) : (D.conjugateLetter a).area ≤ D.area := by
  have h := area_append_le D (freePair P (invLetter a))
  simp only [area_freePair, add_zero] at h
  simpa [conjugateLetter] using h

/-- Contour label `q w q⁻¹`. -/
def conjugate : (q : Word X) → Diagram P (q ++ w ++ FreeGroup.invRev q)
  | [] => D.cast (by simp)
  | a :: q => ((conjugate q).conjugateLetter a).cast (by
      rw [FreeGroup.invRev_cons, show FreeGroup.invRev [a] = [invLetter a] from rfl]
      simp only [List.cons_append, List.append_assoc])

lemma area_conjugate_le : ∀ q : Word X, (D.conjugate q).area ≤ D.area
  | [] => by simp only [conjugate]; exact (area_cast _ _).le
  | a :: q => by
    have h := area_conjugate_le q
    have h' := area_conjugateLetter_le (D.conjugate q) a
    simp only [conjugate, area_cast]
    omega

end Conjugate

section Fold
variable {w : Word X} (D : Diagram P w)

lemma offPair_of_mem_cellDarts {l r : List D.Dart} {a b : D.Dart}
    (he : D.outside = l ++ a :: b :: r) (c : D.Cell) :
    ∀ y ∈ D.cellDarts c, OffPair a b y := by
  intro y hy
  have ha : a ∈ D.outside := by rw [he]; simp
  have hb : b ∈ D.outside := by rw [he]; simp
  exact ⟨fun h => D.not_mem_outside c y hy (h ▸ ha), fun h => D.not_mem_outside c y hy (h ▸ hb)⟩

/-- Folding two consecutive contour edges with mutually inverse labels (openai/math's
`WordPicture.foldAt`): the contour label loses the two letters, the cells are unchanged. -/
def foldAt {l r : List D.Dart} {a b : D.Dart} (he : D.outside = l ++ a :: b :: r)
    (hc : D.label a = invLetter (D.label b)) : Diagram P ((l ++ r).map D.label) where
  toWordPicture := D.toWordPicture.foldAt he hc
  Cell := D.Cell
  cellDarts := fun c => (D.cellDarts c).attachWith (OffPair a b) (D.offPair_of_mem_cellDarts he c)
  cellDarts_isBoundary := by
    intro c
    have hb : IsBoundary D.pairing.face (l ++ a :: b :: r) := he ▸ D.boundary
    have hab : a ≠ b := by
      have hn := (List.nodup_append.mp hb.nodup).2.1
      exact fun he' => (List.nodup_cons.mp hn).1 (by simp [he'])
    have ha : a ∈ D.outside := by rw [he]; simp
    exact (D.cellDarts_isBoundary c).lift (D.offPair_of_mem_cellDarts he c)
      (D.pairing.boundaryFold hab hb.middle_next).face (fun y hy =>
        D.pairing.boundaryFold_other_face hab hb.middle_next _
          (fun hf => D.not_mem_outside c y hy (D.boundary.mem_of_sameCycle ha hf)))
  cellDarts_ne_nil := by
    intro c h
    apply D.cellDarts_ne_nil c
    have h' := congrArg List.length h
    simp only [List.length_attachWith] at h'
    exact List.eq_nil_of_length_eq_zero h'
  not_mem_outside := by
    intro c x hx ho
    have hx' : x.val ∈ D.cellDarts c := (List.mem_attachWith _ x).mp hx
    have ho' : x.val ∈ l ++ r := (List.mem_attachWith _ x).mp ho
    apply D.not_mem_outside c x.val hx'
    rw [he]
    simp only [List.mem_append, List.mem_cons] at ho' ⊢
    tauto
  exists_cell := by
    intro x hx
    have hxo : x.val ∉ D.outside := by
      intro hm
      apply hx
      apply (List.mem_attachWith _ x).mpr
      rw [he] at hm
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with hm | hm | hm | hm
      · exact Or.inl hm
      · exact False.elim (x.property.1 hm)
      · exact False.elim (x.property.2 hm)
      · exact Or.inr hm
    obtain ⟨c, hc'⟩ := D.exists_cell x.val hxo
    exact ⟨c, (List.mem_attachWith _ x).mpr hc'⟩
  cell_eq_of_mem := by
    intro c c' x h h'
    exact D.cell_eq_of_mem c c' x.val ((List.mem_attachWith _ x).mp h)
      ((List.mem_attachWith _ x).mp h')
  relator := D.relator
  relator_mem := D.relator_mem
  inverted := D.inverted
  cellLabel_eq' := by
    intro c
    change FreeGroup.invRev (List.map (D.label ∘ Subtype.val)
      ((D.cellDarts c).attachWith (OffPair a b) (D.offPair_of_mem_cellDarts he c))) = _
    simpa only [Function.comp_def, List.attachWith_map_val] using D.cellLabel_eq' c

@[simp] lemma area_foldAt {l r : List D.Dart} {a b : D.Dart} (he : D.outside = l ++ a :: b :: r)
    (hc : D.label a = invLetter (D.label b)) : (D.foldAt he hc).area = D.area := rfl

/-- One step of free reduction of the contour label, with the same cells. -/
lemma exists_of_step {v : Word X} (h : FreeGroup.Red.Step w v) :
    ∃ E : Diagram P v, E.area = D.area := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls, rs, he, hl, hrs⟩ := List.map_eq_append_iff.mp D.contour_label
    obtain ⟨a, rs', hr, ha, hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b', rs'', hr', hb, hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : D.outside = ls ++ a :: b' :: rs'' := by rw [he, hr, hr']
    have hc : D.label a = invLetter (D.label b') := by rw [ha, hb]; simp [invLetter]
    have hw : (ls ++ rs'').map D.label = l ++ r := by rw [List.map_append, hl, hrs'']
    exact ⟨(D.foldAt hout hc).cast hw, by simp⟩

lemma exists_of_red {v : Word X} (h : FreeGroup.Red w v) : ∃ E : Diagram P v, E.area = D.area := by
  induction h with
  | refl => exact ⟨D, rfl⟩
  | tail _ h' ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨E', hE'⟩ := E.exists_of_step h'
    exact ⟨E', hE'.trans hE⟩

end Fold

section Insert

/-- Inserting a freely cancelling pair `a a⁻¹` into the contour label at any position: attach a
thickened edge at the corresponding exterior corner. -/
def insertAt {w : Word X} (D : Diagram P w) {l r : Word X} (he : w = l ++ r)
    (a : X × Bool) : Diagram P (l ++ a :: invLetter a :: r) :=
  let D' := (D.rotate l.length).cast (by rw [he, List.rotate_append_length_eq])
  ((D'.append (freePair P a)).rotate r.length).cast (by
    rw [List.append_assoc, List.rotate_append_length_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append])

lemma area_insertAt_le {w : Word X} (D : Diagram P w) {l r : Word X} (he : w = l ++ r)
    (a : X × Bool) : (D.insertAt he a).area ≤ D.area := by
  have h := area_append_le ((D.rotate l.length).cast (by rw [he, List.rotate_append_length_eq]))
    (freePair P a)
  simp only [area_freePair, add_zero, area_cast, area_rotate] at h
  simpa [insertAt] using h

lemma exists_of_reverse_step {w v : Word X} (D : Diagram P v) (h : FreeGroup.Red.Step w v) :
    ∃ E : Diagram P w, E.area ≤ D.area := by
  cases h with
  | @not l r x b => exact ⟨D.insertAt rfl (x, b), D.area_insertAt_le rfl (x, b)⟩

lemma exists_of_reverse_red {w v : Word X} (h : FreeGroup.Red w v) (D : Diagram P v) :
    ∃ E : Diagram P w, E.area ≤ D.area := by
  revert D
  induction h with
  | refl => exact fun D => ⟨D, le_rfl⟩
  | tail _ h' ih =>
    intro D
    obtain ⟨E, hE⟩ := D.exists_of_reverse_step h'
    obtain ⟨E', hE'⟩ := ih E
    exact ⟨E', hE'.trans hE⟩

/-- If `w = v` in `F(X)`, a diagram with contour label `w` gives one with contour label `v` and
at most as many cells. -/
theorem exists_of_free_eq {w v : Word X} (D : Diagram P w) (h : FreeGroup.mk w = FreeGroup.mk v) :
    ∃ E : Diagram P v, E.area ≤ D.area := by
  obtain ⟨z, hw, hv⟩ := FreeGroup.Red.exact.mp h
  obtain ⟨E, hE⟩ := D.exists_of_red hw
  obtain ⟨E', hE'⟩ := exists_of_reverse_red hv E
  exact ⟨E', hE'.trans hE.le⟩

end Insert

end Diagram

end

end BurnsideDehn
