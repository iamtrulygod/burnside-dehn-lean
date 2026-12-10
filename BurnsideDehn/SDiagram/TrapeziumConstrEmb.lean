/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumBuild

/-!
# Gluing diagrams with control over cells and edges

The constructions of `BurnsideDehn.Diagram.Constructions` (one cell, rotation, concatenation,
folding of two contour edges) build van Kampen diagrams; this file records what happens to the
cells and to the edges between cells under these constructions, so that a diagram built from
single cells can be described explicitly.

* `Diagram.Emb D E`: the cells of `D` reappear in `E`, with the same relators, orientations and
  boundary darts (up to a map of darts), and every edge between two cells of `D` is an edge of `E`.
* `Diagram.Rim D Ps`: the contour of `D` is the list of darts `edge p` for `p ∈ Ps`, and all the
  darts of `Ps` lie on cells. So `Ps` lists the darts of the cells along the contour, and the
  contour label is `Ps` read with inverted letters (`Rim.word`).

## Main results

* `Diagram.exists_oneCell`: one cell, with contour any rotation of `R^{±1}`.
* `Diagram.exists_rotate`, `Diagram.exists_append`: rotation and concatenation.
* `Diagram.exists_fold`: folding two consecutive contour edges with inverse labels; the two darts
  of the cells along them become the two sides of one edge.
* `Diagram.exists_red`: folding a part of the contour whose label freely reduces to the empty word.
* `Diagram.arc_eq_of_isRotated`: the arcs of a face given up to rotation.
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

/-- An embedding of the cells of `D` into `E`: a map of darts and an injective map of cells such
that each cell of `D` reappears in `E` with the image of its boundary darts, its relator and its
orientation, and every edge of `D` between two cells is an edge of `E`. -/
structure Emb {w v : Word X} (D : Diagram P w) (E : Diagram P v) where
  dart : D.Dart → E.Dart
  cell : D.Cell → E.Cell
  cell_injective : Function.Injective cell
  cellDarts_cell : ∀ c, E.cellDarts (cell c) = (D.cellDarts c).map dart
  relator_cell : ∀ c, E.relator (cell c) = D.relator c
  inverted_cell : ∀ c, E.inverted (cell c) = D.inverted c
  dart_inj : ∀ x y, x ∉ D.outside → y ∉ D.outside → dart x = dart y → x = y
  edge_dart : ∀ x, x ∉ D.outside → D.pairing.edge x ∉ D.outside →
    E.pairing.edge (dart x) = dart (D.pairing.edge x)

namespace Emb

variable {w v u : Word X} {D : Diagram P w} {E : Diagram P v} {F : Diagram P u}

/-- The identity embedding. -/
def refl (D : Diagram P w) : Emb D D where
  dart := id
  cell := id
  cell_injective := Function.injective_id
  cellDarts_cell := fun _ => (List.map_id _).symm
  relator_cell := fun _ => rfl
  inverted_cell := fun _ => rfl
  dart_inj := fun _ _ _ _ h => h
  edge_dart := fun _ _ _ => rfl

lemma mem_cellDarts (f : Emb D E) {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    f.dart x ∈ E.cellDarts (f.cell c) := by
  rw [f.cellDarts_cell]
  exact List.mem_map_of_mem hx

lemma not_mem_outside (f : Emb D E) {x : D.Dart} (hx : x ∉ D.outside) :
    f.dart x ∉ E.outside := by
  obtain ⟨c, hc⟩ := D.exists_cell x hx
  exact E.not_mem_outside _ _ (f.mem_cellDarts hc)

lemma label_dart (f : Emb D E) {x : D.Dart} (hx : x ∉ D.outside) :
    E.label (f.dart x) = D.label x := by
  obtain ⟨c, hc⟩ := D.exists_cell x hx
  have h := E.cellDarts_label (f.cell c)
  rw [f.cellDarts_cell, f.relator_cell, f.inverted_cell, ← D.cellDarts_label, List.map_map] at h
  exact List.map_inj_left.mp h x hc

/-- Composition of embeddings. -/
def trans (f : Emb D E) (g : Emb E F) : Emb D F where
  dart := g.dart ∘ f.dart
  cell := g.cell ∘ f.cell
  cell_injective := g.cell_injective.comp f.cell_injective
  cellDarts_cell := fun c => by
    simp only [Function.comp_apply, g.cellDarts_cell, f.cellDarts_cell, List.map_map]
  relator_cell := fun c => by simp only [Function.comp_apply, g.relator_cell, f.relator_cell]
  inverted_cell := fun c => by simp only [Function.comp_apply, g.inverted_cell, f.inverted_cell]
  dart_inj := fun x y hx hy h =>
    f.dart_inj x y hx hy (g.dart_inj _ _ (f.not_mem_outside hx) (f.not_mem_outside hy) h)
  edge_dart := fun x hx hex => by
    have h1 := f.edge_dart x hx hex
    show F.pairing.edge (g.dart (f.dart x)) = g.dart (f.dart (D.pairing.edge x))
    rw [g.edge_dart _ (f.not_mem_outside hx) (h1 ▸ f.not_mem_outside hex), h1]

@[simp] lemma trans_dart (f : Emb D E) (g : Emb E F) (x : D.Dart) :
    (f.trans g).dart x = g.dart (f.dart x) := rfl

@[simp] lemma trans_cell (f : Emb D E) (g : Emb E F) (c : D.Cell) :
    (f.trans g).cell c = g.cell (f.cell c) := rfl

end Emb

/-! ### Darts along the contour -/

section Rim

variable {w : Word X} (D : Diagram P w)

/-- `Ps` lists the darts of cells along the contour: the contour is `edge p` for `p ∈ Ps`, in
order, and no dart of `Ps` lies on the contour. -/
def Rim (Ps : List D.Dart) : Prop :=
  D.outside = Ps.map D.pairing.edge ∧ ∀ p ∈ Ps, p ∉ D.outside

variable {D}

lemma Rim.word {Ps : List D.Dart} (h : D.Rim Ps) : w = Ps.map fun x => invLetter (D.label x) := by
  have e := D.contour_label
  rw [h.1, List.map_map] at e
  calc w = Ps.map (D.label ∘ D.pairing.edge) := e.symm
    _ = _ := List.map_congr_left fun x _ => D.paired x

lemma Rim.nodup {Ps : List D.Dart} (h : D.Rim Ps) : Ps.Nodup := by
  have h1 := D.boundary.nodup
  rw [h.1] at h1
  exact List.Nodup.of_map _ h1

lemma Rim.not_mem {Ps : List D.Dart} (h : D.Rim Ps) {p : D.Dart} (hp : p ∈ Ps) :
    p ∉ D.outside := h.2 p hp

lemma Rim.edge_mem {Ps : List D.Dart} (h : D.Rim Ps) {p : D.Dart} (hp : p ∈ Ps) :
    D.pairing.edge p ∈ D.outside := by
  rw [h.1]
  exact List.mem_map_of_mem hp

lemma Rim.ne_nil {Ps : List D.Dart} (h : D.Rim Ps) (hne : Ps ≠ []) : D.outside ≠ [] := by
  rw [h.1]
  simpa using hne

end Rim

/-! ### The constructions -/

section Rotate

variable {w : Word X} (D : Diagram P w)

/-- Rotation does not change the map. -/
def rotateEmb (n : ℕ) : Emb D (D.rotate n) where
  dart := fun x => x
  cell := fun c => c
  cell_injective := fun _ _ h => h
  cellDarts_cell := fun _ => (List.map_id' _).symm
  relator_cell := fun _ => rfl
  inverted_cell := fun _ => rfl
  dart_inj := fun _ _ _ _ h => h
  edge_dart := fun _ _ _ => rfl

variable {D}

theorem exists_rotate {Ps : List D.Dart} (h : D.Rim Ps) (n : ℕ) :
    ∃ (v : Word X) (E : Diagram P v) (f : Emb D E), E.Rim ((Ps.rotate n).map f.dart) ∧
      E.area = D.area := by
  refine ⟨_, D.rotate n, D.rotateEmb n, ⟨?_, fun p hp ho => ?_⟩, rfl⟩
  · change D.outside.rotate n = ((Ps.rotate n).map fun x => x).map D.pairing.edge
    rw [List.map_id', h.1, List.map_rotate]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h.2 q (List.mem_rotate.mp hq) (List.mem_rotate.mp ho)

end Rotate

section Append

variable {u v : Word X} (D : Diagram P u) (E : Diagram P v)

/-- The left summand of a concatenation. -/
def inlEmb (hd : D.outside ≠ []) (he : E.outside ≠ []) : Emb D (D.appendNonempty E hd he) where
  dart := Sum.inl
  cell := Sum.inl
  cell_injective := Sum.inl_injective
  cellDarts_cell := fun _ => rfl
  relator_cell := fun _ => rfl
  inverted_cell := fun _ => rfl
  dart_inj := fun _ _ _ _ h => Sum.inl_injective h
  edge_dart := fun _ _ _ => rfl

/-- The right summand of a concatenation. -/
def inrEmb (hd : D.outside ≠ []) (he : E.outside ≠ []) : Emb E (D.appendNonempty E hd he) where
  dart := Sum.inr
  cell := Sum.inr
  cell_injective := Sum.inr_injective
  cellDarts_cell := fun _ => rfl
  relator_cell := fun _ => rfl
  inverted_cell := fun _ => rfl
  dart_inj := fun _ _ _ _ h => Sum.inr_injective h
  edge_dart := fun _ _ _ => rfl

variable {D E}

theorem exists_append {Ps : List D.Dart} {Qs : List E.Dart} (hD : D.Rim Ps) (hE : E.Rim Qs)
    (hPs : Ps ≠ []) (hQs : Qs ≠ []) :
    ∃ (w : Word X) (F : Diagram P w) (f : Emb D F) (g : Emb E F),
      F.Rim (Ps.map f.dart ++ Qs.map g.dart) ∧ F.area = D.area + E.area ∧
        ∀ c c', f.cell c ≠ g.cell c' := by
  have hd := hD.ne_nil hPs
  have he := hE.ne_nil hQs
  refine ⟨_, D.appendNonempty E hd he, inlEmb D E hd he, inrEmb D E hd he, ⟨?_, ?_⟩,
    area_appendNonempty _ _ _ _, fun c c' h => by cases h⟩
  · change D.outside.map Sum.inl ++ E.outside.map Sum.inr = _
    rw [hD.1, hE.1, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    rfl
  · intro p hp ho
    change p ∈ D.outside.map Sum.inl ++ E.outside.map Sum.inr at ho
    change p ∈ Ps.map Sum.inl ++ Qs.map Sum.inr at hp
    rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    · rcases List.mem_append.mp ho with ho | ho <;> obtain ⟨y, hy, hxy⟩ := List.mem_map.mp ho
      · exact hD.2 x hx (Sum.inl.inj hxy ▸ hy)
      · cases hxy
    · rcases List.mem_append.mp ho with ho | ho <;> obtain ⟨y, hy, hxy⟩ := List.mem_map.mp ho
      · cases hxy
      · exact hE.2 x hx (Sum.inr.inj hxy ▸ hy)

end Append

section Fold

variable {w : Word X} {D : Diagram P w}

lemma foldAt_edge_val {l r : List D.Dart} {a b : D.Dart} (he : D.outside = l ++ a :: b :: r)
    (hc : D.label a = invLetter (D.label b)) (x : (D.foldAt he hc).Dart) :
    ((D.foldAt he hc).pairing.edge x).val =
      (swap a (D.pairing.edge b) * D.pairing.edge * swap a (D.pairing.edge b)) x.val := rfl

lemma attachWith_eq_map {α : Type*} {q : α → Prop} (d : α → Subtype q)
    (hd : ∀ x, q x → (d x).val = x) :
    ∀ (l : List α) (hl : ∀ x ∈ l, q x), l.attachWith q hl = l.map d
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.attachWith_cons, List.map_cons, attachWith_eq_map d hd l]
    congr 1
    exact Subtype.ext (hd a (hl a List.mem_cons_self)).symm

/-- **Folding two consecutive contour edges.** If the contour passes along the cell darts `p` and
`p'` consecutively and their letters are mutually inverse, the two contour edges can be folded:
`p` and `p'` become the two sides of one edge, and all other edges between cells are kept. -/
theorem exists_fold {l r : List D.Dart} {p p' : D.Dart} (h : D.Rim (l ++ p :: p' :: r))
    (hc : D.label p = invLetter (D.label p')) :
    ∃ (v : Word X) (E : Diagram P v) (f : Emb D E), E.Rim ((l ++ r).map f.dart) ∧
      E.pairing.edge (f.dart p) = f.dart p' ∧ E.area = D.area := by
  classical
  have hn := h.nodup
  have hn' : (p :: p' :: (l ++ r)).Nodup :=
    (List.perm_middle.trans (List.Perm.cons _ List.perm_middle)).nodup_iff.mp hn
  have hpp' : p ≠ p' := fun e => (List.nodup_cons.mp hn').1 (by simp [e])
  have hp'lr : p' ∉ l ++ r := (List.nodup_cons.mp (List.nodup_cons.mp hn').2).1
  have hplr : p ∉ l ++ r := fun hm => (List.nodup_cons.mp hn').1 (List.mem_cons_of_mem _ hm)
  have he : D.outside = l.map D.pairing.edge ++ D.pairing.edge p :: D.pairing.edge p' ::
      r.map D.pairing.edge := by
    rw [h.1]; simp
  have hc' : D.label (D.pairing.edge p) = invLetter (D.label (D.pairing.edge p')) := by
    rw [D.paired, D.paired, hc]
  have hao : D.pairing.edge p ∈ D.outside := by rw [he]; simp
  have hbo : D.pairing.edge p' ∈ D.outside := by rw [he]; simp
  have hoff : ∀ x, x ∉ D.outside → OffPair (D.pairing.edge p) (D.pairing.edge p') x :=
    fun x hx => ⟨fun e => hx (by rw [e]; exact hao), fun e => hx (by rw [e]; exact hbo)⟩
  have hpo : p ∉ D.outside := h.2 p (by simp)
  have hp'o : p' ∉ D.outside := h.2 p' (by simp)
  have heb : D.pairing.edge (D.pairing.edge p') = p' := D.pairing.edge_edge p'
  let E := D.foldAt he hc'
  have hE : ∀ y : E.Dart, (E.pairing.edge y).val = (swap (D.pairing.edge p)
      (D.pairing.edge (D.pairing.edge p')) * D.pairing.edge *
        swap (D.pairing.edge p) (D.pairing.edge (D.pairing.edge p'))) y.val := fun y => rfl
  let dart : D.Dart → E.Dart := fun x =>
    if hx : OffPair (D.pairing.edge p) (D.pairing.edge p') x then ⟨x, hx⟩ else ⟨p, hoff p hpo⟩
  have hval : ∀ x, OffPair (D.pairing.edge p) (D.pairing.edge p') x → (dart x).val = x := by
    intro x hx
    simp [dart, hx]
  -- the edge of a dart other than `p`, `p'` and the two folded darts, after folding
  have hedge : ∀ x, OffPair (D.pairing.edge p) (D.pairing.edge p') x → x ≠ p → x ≠ p' →
      (E.pairing.edge (dart x)).val = D.pairing.edge x := by
    intro x hx hxp hxp'
    rw [hE, hval x hx, heb]
    simp only [Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hx.1 hxp']
    refine swap_apply_of_ne_of_ne (fun e => hxp (D.pairing.edge.injective e)) (fun e => hx.2 ?_)
    rw [← e, D.pairing.edge_edge]
  have hedge' : ∀ x, OffPair (D.pairing.edge p) (D.pairing.edge p') x → x ≠ p → x ≠ p' →
      OffPair (D.pairing.edge p) (D.pairing.edge p') (D.pairing.edge x) →
      E.pairing.edge (dart x) = dart (D.pairing.edge x) := by
    intro x hx hxp hxp' hex
    apply Subtype.ext
    rw [hedge x hx hxp hxp', hval _ hex]
  let f : Emb D E :=
    { dart := dart
      cell := fun c => c
      cell_injective := fun _ _ h => h
      cellDarts_cell := fun c => attachWith_eq_map dart hval _ _
      relator_cell := fun _ => rfl
      inverted_cell := fun _ => rfl
      dart_inj := fun x y hx hy hxy => by
        rw [← hval x (hoff x hx), ← hval y (hoff y hy), hxy]
      edge_dart := fun x hx hex => hedge' x (hoff x hx)
        (fun e => hex (by rw [e]; exact hao)) (fun e => hex (by rw [e]; exact hbo))
        (hoff _ hex) }
  have hout : E.outside = (l.map D.pairing.edge ++ r.map D.pairing.edge).map dart :=
    attachWith_eq_map dart hval _ _
  have hout' : E.outside = ((l ++ r).map D.pairing.edge).map dart := by
    have e : (l ++ r).map D.pairing.edge = l.map D.pairing.edge ++ r.map D.pairing.edge :=
      List.map_append
    rw [e]
    exact hout
  refine ⟨_, E, f, ⟨?_, ?_⟩, ?_, rfl⟩
  · rw [hout', List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hx' : x ∉ D.outside := h.2 x (by simp at hx ⊢; tauto)
    have hxp : x ≠ p := fun e => hplr (e ▸ hx)
    have hxp' : x ≠ p' := fun e => hp'lr (e ▸ hx)
    exact (hedge' x (hoff x hx') hxp hxp' ⟨fun e => hxp (D.pairing.edge.injective e),
      fun e => hxp' (D.pairing.edge.injective e)⟩).symm
  · intro y hy ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' : x ∉ D.outside := h.2 x (by simp at hx ⊢; tauto)
    rw [hout] at ho
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp ho
    have hz' : z ∈ D.outside := by
      rw [he]
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have hzo : OffPair (D.pairing.edge p) (D.pairing.edge p') z := by
      rcases List.mem_append.mp hz with hz | hz <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz <;>
        refine ⟨fun e => ?_, fun e => ?_⟩ <;> have e' := D.pairing.edge.injective e <;> subst e'
      · exact hplr (List.mem_append_left _ ht)
      · exact hp'lr (List.mem_append_left _ ht)
      · exact hplr (List.mem_append_right _ ht)
      · exact hp'lr (List.mem_append_right _ ht)
    have := congrArg Subtype.val hzx
    change (dart z).val = (dart x).val at this
    rw [hval z hzo, hval x (hoff x hx')] at this
    exact hx' (this ▸ hz')
  · apply Subtype.ext
    change (E.pairing.edge (dart p)).val = (dart p').val
    rw [hval p' (hoff p' hp'o), hE, hval p (hoff p hpo), heb]
    simp only [Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (fun e => hpo (by rw [e]; exact hao)) hpp', swap_apply_left]

/-- **Folding a freely trivial part of the contour.** If the darts `Z` of cells lie consecutively
along the contour and the label of this part of the contour freely reduces to the empty word,
the part can be folded away, keeping all edges between cells. -/
theorem exists_red : ∀ (n : ℕ) {w : Word X} (D : Diagram P w) (A Z B : List D.Dart),
    Z.length ≤ n → D.Rim (A ++ Z ++ B) →
    FreeGroup.Red (Z.map fun x => invLetter (D.label x)) [] →
    ∃ (v : Word X) (E : Diagram P v) (f : Emb D E), E.Rim ((A ++ B).map f.dart) ∧
      E.area = D.area
  | n, w, D, A, [], B, _, h, _ =>
    ⟨w, D, Emb.refl D, by
      rw [List.append_nil] at h
      change D.Rim ((A ++ B).map id)
      rw [List.map_id]
      exact h, rfl⟩
  | 0, _, _, _, _ :: _, _, hn, _, _ => absurd hn (by simp)
  | n + 1, w, D, A, z :: Z, B, hn, h, hr => by
    rcases Relation.ReflTransGen.cases_head hr with he | ⟨m, hs, hm⟩
    · simp at he
    · generalize hg : ((z :: Z).map fun x => invLetter (D.label x)) = M at hs
      cases hs with
      | not =>
        rename_i L₁ L₂ a b
        obtain ⟨Z₁, Z₂', hZ, h1, h2⟩ := List.map_eq_append_iff.mp hg
        obtain ⟨y, Z₂'', rfl, hy, h3⟩ := List.map_eq_cons_iff.mp h2
        obtain ⟨y', Z₂, rfl, hy', h4⟩ := List.map_eq_cons_iff.mp h3
        have hR : D.Rim ((A ++ Z₁) ++ y :: y' :: (Z₂ ++ B)) := by
          rw [hZ] at h; simpa using h
        have hc : D.label y = invLetter (D.label y') := by
          have e1 := congrArg invLetter hy
          rw [invLetter_invLetter] at e1
          rw [e1, hy']
          rfl
        obtain ⟨v₁, E₁, f₁, hR₁, -, ha₁⟩ := exists_fold hR hc
        have hR₁' : E₁.Rim (A.map f₁.dart ++ (Z₁ ++ Z₂).map f₁.dart ++ B.map f₁.dart) := by
          simpa using hR₁
        have hlen : ((Z₁ ++ Z₂).map f₁.dart).length ≤ n := by
          have := congrArg List.length hZ
          simp only [List.length_cons, List.length_append] at this hn ⊢
          rw [List.length_map, List.length_append]
          omega
        have hred : FreeGroup.Red (((Z₁ ++ Z₂).map f₁.dart).map
            fun x => invLetter (E₁.label x)) [] := by
          rw [List.map_map]
          have e : (Z₁ ++ Z₂).map ((fun x => invLetter (E₁.label x)) ∘ f₁.dart) =
              (Z₁ ++ Z₂).map fun x => invLetter (D.label x) := by
            refine List.map_congr_left fun x hx => ?_
            rw [Function.comp_apply, f₁.label_dart (h.2 x (by rw [hZ]; simp at hx ⊢; tauto))]
          rw [e, List.map_append, h1, h4]
          exact hm
        obtain ⟨v, E, f₂, hR₂, ha₂⟩ := exists_red n E₁ _ _ _ hlen hR₁' hred
        refine ⟨v, E, f₁.trans f₂, ?_, by rw [ha₂, ha₁]⟩
        have e : (f₁.trans f₂).dart = f₂.dart ∘ f₁.dart := rfl
        rw [e, ← List.map_map]
        simpa using hR₂

end Fold

section Cell

variable {R : Word X}

/-- The darts of a polygon, with their type. -/
def polyDart (hr : R ∈ P.rels) (hne : R ≠ []) (b : Bool) (i : Fin R.length) :
    (polygon hr hne).Dart := (b, i)

/-- The cell of a polygon. -/
def polyCell (hr : R ∈ P.rels) (hne : R ≠ []) : (polygon hr hne).Cell := ()

lemma polygon_outside (hr : R ∈ P.rels) (hne : R ≠ []) :
    (polygon hr hne).outside = (List.finRange R.length).map (polyDart hr hne true) := rfl

lemma polygon_cellDarts (hr : R ∈ P.rels) (hne : R ≠ []) :
    (polygon hr hne).cellDarts (polyCell hr hne) =
      ((List.finRange R.length).map (polyDart hr hne false)).reverse := by
  rw [← List.map_reverse]
  rfl

lemma rim_polygon (hr : R ∈ P.rels) (hne : R ≠ []) :
    (polygon hr hne).Rim ((List.finRange R.length).map (polyDart hr hne false)) := by
  refine ⟨?_, fun p hp ho => ?_⟩
  · rw [List.map_map]
    rfl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    rw [polygon_outside] at ho
    obtain ⟨j, -, hj⟩ := List.mem_map.mp ho
    cases congrArg Prod.fst hj

lemma rim_mirror {w : Word X} {D : Diagram P w} {Ps : List D.Dart} (h : D.Rim Ps) :
    D.mirror.Rim Ps.reverse := by
  refine ⟨?_, fun p hp ho => h.2 p (List.mem_reverse.mp hp) (List.mem_reverse.mp ho)⟩
  change D.outside.reverse = Ps.reverse.map D.pairing.edge
  rw [h.1, List.map_reverse]

lemma exists_cell_base (hr : R ∈ P.rels) (hne : R ≠ []) :
    ∀ inv : Bool, ∃ (v : Word X) (D : Diagram P v) (c : D.Cell) (Ps : List D.Dart), D.Rim Ps ∧
      Ps.map (fun x => invLetter (D.label x)) = signedWord R inv ∧ D.cellDarts c = Ps.reverse ∧
      D.relator c = R ∧ D.inverted c = inv ∧ D.area = 1
  | false => ⟨R, polygon hr hne, polyCell hr hne, _, rim_polygon hr hne,
      (rim_polygon hr hne).word.symm, polygon_cellDarts hr hne, rfl, rfl, area_polygon _ _⟩
  | true => by
    have hR := rim_mirror (rim_polygon hr hne)
    refine ⟨_, (polygon hr hne).mirror, polyCell hr hne, _, hR, hR.word.symm, ?_, rfl, rfl,
      by simp⟩
    show ((polygon hr hne).cellDarts (polyCell hr hne)).reverse = _
    rw [polygon_cellDarts]
    rfl

/-- **One cell.** For a relator `R`, an orientation and a splitting `R^{±1} = l₁ l₂`, a diagram
with one cell whose contour label is `l₂ l₁`; the darts of the cell along the contour are `Ps`,
and the boundary of the cell is `Ps` read backwards, up to rotation. -/
theorem exists_oneCell (hr : R ∈ P.rels) (hne : R ≠ []) (inv : Bool) {l₁ l₂ : Word X}
    (hs : signedWord R inv = l₁ ++ l₂) :
    ∃ (v : Word X) (D : Diagram P v) (c : D.Cell) (Ps : List D.Dart), D.Rim Ps ∧
      Ps.map (fun x => invLetter (D.label x)) = l₂ ++ l₁ ∧ D.cellDarts c ~r Ps.reverse ∧
      D.relator c = R ∧ D.inverted c = inv ∧ D.area = 1 := by
  obtain ⟨v, D, c, Ps, hR, hl, hc, hrel, hinv, ha⟩ := exists_cell_base hr hne inv
  obtain ⟨v', E, f, hE, haE⟩ := exists_rotate hR l₁.length
  refine ⟨v', E, f.cell c, (Ps.rotate l₁.length).map f.dart, hE, ?_, ?_,
    by rw [f.relator_cell, hrel], by rw [f.inverted_cell, hinv], by rw [haE, ha]⟩
  · rw [List.map_map]
    have e : (Ps.rotate l₁.length).map ((fun x => invLetter (E.label x)) ∘ f.dart) =
        (Ps.rotate l₁.length).map fun x => invLetter (D.label x) :=
      List.map_congr_left fun x hx => by
        rw [Function.comp_apply, f.label_dart (hR.2 x (List.mem_rotate.mp hx))]
    rw [e, List.map_rotate, hl, hs, List.rotate_append_length_eq]
  · rw [f.cellDarts_cell, hc, ← List.map_reverse]
    exact List.IsRotated.map (List.IsRotated.reverse (⟨l₁.length, rfl⟩ : Ps ~r _)) f.dart

end Cell

section Arc

variable {w : Word X} {D : Diagram P w}

lemma takeWhile_ne_append {L M : List D.Dart} {b : D.Dart} (hb : b ∉ L) :
    (L ++ b :: M).takeWhile (fun x => decide (x ≠ b)) = L := by
  rw [List.takeWhile_append_of_pos (fun a ha => by
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact hb ha),
    List.takeWhile_cons_of_neg (by simp), List.append_nil]

lemma arc_eq_of_isRotated' {xs : List D.Dart} {a b : D.Dart} {L M : List D.Dart}
    (hn : xs.Nodup) (h : xs ~r (a :: (L ++ b :: M))) : arc xs a b = L := by
  have hn' : (a :: (L ++ b :: M)).Nodup := h.nodup_iff.mp hn
  have hbL : b ∉ L := fun hb => by
    have := (List.nodup_cons.mp hn').2
    rw [List.nodup_append] at this
    exact this.2.2 b hb b (by simp) rfl
  have ha : a ∈ xs := h.mem_iff.mpr (by simp)
  obtain ⟨k, hk⟩ := h
  have hrot : xs.rotate (xs.idxOf a) = xs.rotate k := by
    refine rotate_eq_of_head?_eq_of_not_duplicate (List.nodup_iff_forall_not_duplicate.mp hn a)
      ?_ (by rw [hk]; rfl)
    rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr ha), List.getElem?_idxOf ha]
  unfold arc
  rw [hrot, hk, List.drop_one, List.tail_cons]
  exact takeWhile_ne_append hbL

/-- The two arcs of a face whose boundary is, up to rotation, `u B v T`. -/
lemma arc_eq_of_isRotated {xs : List D.Dart} {u v : D.Dart} {B T : List D.Dart}
    (hn : xs.Nodup) (h : xs ~r (u :: (B ++ v :: T))) : arc xs u v = B ∧ arc xs v u = T := by
  refine ⟨arc_eq_of_isRotated' hn h, arc_eq_of_isRotated' (M := B) hn (h.trans ?_)⟩
  simpa using List.isRotated_append (l := u :: B) (l' := v :: T)

end Arc

end Diagram

end

end BurnsideDehn
