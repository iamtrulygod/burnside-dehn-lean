/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrZip

/-!
# Mirror cells, and folds that record which edges they pair

Tools for showing that the diagrams built in `TrapeziumConstr*` are dipole-free.

* `Diagram.MirrorAt`, `Diagram.Mirror`: two distinct cells whose boundaries, read from two of
  their darts in opposite directions, carry mutually inverse letters. A dipole gives mirror cells
  (`Diagram.IsDipole.mirror`), and mirror cells along darts that are not on the contour pass back
  along embeddings (`Diagram.Emb.mirrorAt`). `Diagram.NoMirror` (no mirror cells across an edge)
  implies `Diagram.DipoleFree`.
* `Diagram.OPair`, `Diagram.RedPair`: two entries of a list with a freely trivial word between
  them.
* `Diagram.exists_red'`: `Diagram.exists_red` (folding a freely trivial part of the contour), with
  the pairing of the folded edges: every folded dart is glued to a dart of the same part, and the
  word between the two is freely trivial.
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

/-! ### Mirror cells -/

section Mirror

variable {w : Word X} (D : Diagram P w)

/-- The cells `c₁ ∋ d` and `c₂ ∋ e` are **mirror images**: they are distinct, and reading the
boundary of `c₂` backwards from `e` gives the inverses of the letters met reading the boundary of
`c₁` forwards from `d`. -/
def MirrorAt (c₁ c₂ : D.Cell) (d e : D.Dart) : Prop :=
  c₁ ≠ c₂ ∧ ∃ U₁ U₂ : List D.Dart, D.cellDarts c₁ ~r d :: U₁ ∧ D.cellDarts c₂ ~r e :: U₂ ∧
    U₂.reverse.map D.label = U₁.map fun x => invLetter (D.label x)

/-- The cells `c₁ ∋ d` and `c₂ ∋ edge d` are mirror images across the edge of `d`. -/
def Mirror (c₁ c₂ : D.Cell) (d : D.Dart) : Prop := D.MirrorAt c₁ c₂ d (D.pairing.edge d)

/-- No two cells are mirror images across an edge. -/
def NoMirror : Prop := ∀ c₁ c₂ d, ¬ D.Mirror c₁ c₂ d

variable {D}

/-- **A dipole consists of mirror cells.** -/
theorem IsDipole.mirror {c₁ c₂ : D.Cell} {d : D.Dart} (h : D.IsDipole c₁ c₂ d) :
    D.Mirror c₁ c₂ d := by
  classical
  obtain ⟨hne, hd, hd', hlen, hmir⟩ := h
  set A := D.cellDarts c₁ with hA
  set B := D.cellDarts c₂ with hB
  obtain ⟨T, hT⟩ : ∃ T, A.rotate (A.idxOf d) = d :: T := by
    have hh : (A.rotate (A.idxOf d)).head? = some d := by
      rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hd), List.getElem?_idxOf hd]
    cases hr : A.rotate (A.idxOf d) with
    | nil => rw [hr] at hh; simp at hh
    | cons a T =>
      rw [hr] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨T, by rw [hh]⟩
  obtain ⟨U, hU⟩ : ∃ U, B.reverse.rotate (B.reverse.idxOf (D.pairing.edge d)) =
      D.pairing.edge d :: U := by
    have hd'' : D.pairing.edge d ∈ B.reverse := List.mem_reverse.mpr hd'
    have hh : (B.reverse.rotate (B.reverse.idxOf (D.pairing.edge d))).head? =
        some (D.pairing.edge d) := by
      rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hd''), List.getElem?_idxOf hd'']
    cases hr : B.reverse.rotate (B.reverse.idxOf (D.pairing.edge d)) with
    | nil => rw [hr] at hh; simp at hh
    | cons a U =>
      rw [hr] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨U, by rw [hh]⟩
  have hbA : IsBoundary D.pairing.face (d :: T) := by
    rw [← hT]; exact (D.cellDarts_isBoundary c₁).rotate _
  have hbB : IsBoundary D.pairing.face⁻¹ (D.pairing.edge d :: U) := by
    rw [← hU]; exact (isBoundary_reverse (D.cellDarts_isBoundary c₂)).rotate _
  have hTU : T.length = U.length := by
    have h1 := congrArg List.length hT
    have h2 := congrArg List.length hU
    simp only [List.length_rotate, List.length_reverse, List.length_cons] at h1 h2
    omega
  refine ⟨hne, T, U.reverse, ⟨_, hT⟩, ?_, ?_⟩
  · have h1 : B.reverse ~r D.pairing.edge d :: U := ⟨_, hU⟩
    have h2 := h1.reverse
    rw [List.reverse_reverse, List.reverse_cons] at h2
    exact h2.trans (List.isRotated_concat _ _)
  · rw [List.reverse_reverse]
    refine List.ext_getElem (by simp [hTU]) fun k h1 h2 => ?_
    simp only [List.getElem_map]
    have hk1 : k + 1 < T.length + 1 := by simp at h2; omega
    have hk2 : k + 1 < U.length + 1 := by simp at h1; omega
    have e1 : (D.pairing.face ^ (k + 1)) d = T[k] := by
      have := isBoundary_pow_apply_getElem hbA 0 (by simp) (k + 1)
      simp only [List.getElem_cons_zero] at this
      rw [this]
      simp only [List.length_cons, Nat.zero_add, Nat.mod_eq_of_lt hk1, List.getElem_cons_succ]
    have e2 : (D.pairing.face⁻¹ ^ (k + 1)) (D.pairing.edge d) = U[k] := by
      have := isBoundary_pow_apply_getElem hbB 0 (by simp) (k + 1)
      simp only [List.getElem_cons_zero] at this
      rw [this]
      simp only [List.length_cons, Nat.zero_add, Nat.mod_eq_of_lt hk2, List.getElem_cons_succ]
    have := hmir (k + 1)
    rw [e1, e2] at this
    exact this

/-- Mirror cells across an edge, together with the absence of mirror cells, are absurd; so a
diagram without mirror cells is dipole-free. -/
theorem NoMirror.dipoleFree (h : D.NoMirror) : D.DipoleFree :=
  fun c₁ c₂ d hd => h c₁ c₂ d hd.mirror

lemma MirrorAt.mem_left {c₁ c₂ : D.Cell} {d e : D.Dart} (h : D.MirrorAt c₁ c₂ d e) :
    d ∈ D.cellDarts c₁ := by
  obtain ⟨-, U₁, -, h1, -⟩ := h
  exact h1.mem_iff.mpr List.mem_cons_self

lemma MirrorAt.mem_right {c₁ c₂ : D.Cell} {d e : D.Dart} (h : D.MirrorAt c₁ c₂ d e) :
    e ∈ D.cellDarts c₂ := by
  obtain ⟨-, U₁, U₂, -, h2, -⟩ := h
  exact h2.mem_iff.mpr List.mem_cons_self

/-- A rotation of a mapped list that starts with the image of an entry comes from a rotation of
the list starting with that entry. -/
lemma exists_isRotated_of_map {α β : Type*} {g : α → β} {L : List α} {x : α} {U : List β}
    (hx : x ∈ L) (hg : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b) (h : L.map g ~r g x :: U) :
    ∃ U', L ~r x :: U' ∧ U'.map g = U ∧ ∀ a ∈ U', a ∈ L := by
  obtain ⟨k, hk⟩ := h
  rw [← List.map_rotate] at hk
  obtain ⟨x', U', hx', h1, h2⟩ := List.map_eq_cons_iff.mp hk
  have hx'L : x' ∈ L := List.mem_rotate.mp (by rw [hx']; exact List.mem_cons_self)
  obtain rfl := hg _ hx'L _ hx h1
  refine ⟨U', ⟨k, hx'⟩, h2, fun a ha => ?_⟩
  have ha' : a ∈ L.rotate k := by rw [hx']; exact List.mem_cons_of_mem _ ha
  exact List.mem_rotate.mp ha'

variable {v : Word X} {E : Diagram P v}

/-- **Mirror cells pass back along an embedding.** -/
theorem Emb.mirrorAt (f : Emb D E) {c₁ c₂ : D.Cell} {x y : D.Dart} (hx : x ∈ D.cellDarts c₁)
    (hy : y ∈ D.cellDarts c₂) (h : E.MirrorAt (f.cell c₁) (f.cell c₂) (f.dart x) (f.dart y)) :
    D.MirrorAt c₁ c₂ x y := by
  obtain ⟨hne, U₁, U₂, h1, h2, h3⟩ := h
  have hinj : ∀ c, ∀ a ∈ D.cellDarts c, ∀ b ∈ D.cellDarts c, f.dart a = f.dart b → a = b :=
    fun c a ha b hb e => f.dart_inj a b (D.not_mem_outside c a ha) (D.not_mem_outside c b hb) e
  rw [f.cellDarts_cell] at h1 h2
  obtain ⟨V₁, hV₁, rfl, hV₁m⟩ := exists_isRotated_of_map hx (hinj c₁) h1
  obtain ⟨V₂, hV₂, rfl, hV₂m⟩ := exists_isRotated_of_map hy (hinj c₂) h2
  refine ⟨fun e => hne (by rw [e]), V₁, V₂, hV₁, hV₂, ?_⟩
  rw [← List.map_reverse, List.map_map, List.map_map] at h3
  have e1 : V₂.reverse.map D.label = V₂.reverse.map (E.label ∘ f.dart) :=
    List.map_congr_left fun a ha =>
      (f.label_dart (D.not_mem_outside c₂ a (hV₂m a (List.mem_reverse.mp ha)))).symm
  have e2 : V₁.map (fun x => invLetter (D.label x)) =
      V₁.map ((fun x => invLetter (E.label x)) ∘ f.dart) :=
    List.map_congr_left fun a ha => by
      simp only [Function.comp_apply]
      rw [f.label_dart (D.not_mem_outside c₁ a (hV₁m a ha))]
  rw [e1, e2]
  exact h3

/-- An embedding is onto the cells when the areas agree. -/
lemma Emb.cell_surjective (f : Emb D E) (h : E.area = D.area) : Function.Surjective f.cell :=
  ((Fintype.bijective_iff_injective_and_card f.cell).mpr ⟨f.cell_injective, h.symm⟩).2

/-- Two embeddings with disjoint images whose areas add up are onto the cells. -/
lemma Emb.cell_cases {u : Word X} {F : Diagram P u} (f : Emb D F) (g : Emb E F)
    (hd : ∀ c c', f.cell c ≠ g.cell c') (h : F.area = D.area + E.area) (c : F.Cell) :
    (∃ c', f.cell c' = c) ∨ ∃ c', g.cell c' = c := by
  have hi : Function.Injective (Sum.elim f.cell g.cell) := by
    rintro (a | a) (b | b) e
    · exact congrArg Sum.inl (f.cell_injective e)
    · exact absurd e (hd a b)
    · exact absurd e.symm (hd b a)
    · exact congrArg Sum.inr (g.cell_injective e)
  have hb := (Fintype.bijective_iff_injective_and_card (Sum.elim f.cell g.cell)).mpr
    ⟨hi, by rw [Fintype.card_sum]; exact h.symm⟩
  obtain ⟨a | a, ha⟩ := hb.2 c
  · exact Or.inl ⟨a, ha⟩
  · exact Or.inr ⟨a, ha⟩

/-- A cell dart of the target of an embedding onto the cells is the image of a cell dart. -/
lemma Emb.exists_dart (f : Emb D E) {c : D.Cell} {x : E.Dart}
    (hx : x ∈ E.cellDarts (f.cell c)) : ∃ y ∈ D.cellDarts c, f.dart y = x := by
  rw [f.cellDarts_cell] at hx
  exact List.mem_map.mp hx

/-- **No mirror cells, along an embedding onto the cells**: if every dart of the contour list of
`D` stays on the contour of `E`, mirror cells of `E` would come from mirror cells of `D`. -/
theorem Emb.noMirror (f : Emb D E) {Ps : List D.Dart} (hR : D.Rim Ps)
    (hP : ∀ p ∈ Ps, E.pairing.edge (f.dart p) ∈ E.outside) (hs : Function.Surjective f.cell)
    (hD : D.NoMirror) : E.NoMirror := by
  intro c₁ c₂ d h
  obtain ⟨c₁, rfl⟩ := hs c₁
  obtain ⟨c₂, rfl⟩ := hs c₂
  obtain ⟨x, hx, rfl⟩ := f.exists_dart h.mem_left
  obtain ⟨y, hy, hxy⟩ := f.exists_dart h.mem_right
  have hxo : x ∉ D.outside := D.not_mem_outside _ _ hx
  by_cases hex : D.pairing.edge x ∈ D.outside
  · have hxP : x ∈ Ps := by
      rw [hR.1] at hex
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hex
      rw [D.pairing.edge.injective hpx] at hp
      exact hp
    have h1 := hP x hxP
    rw [← hxy] at h1
    exact E.not_mem_outside _ _ (f.mem_cellDarts hy) h1
  · have he := f.edge_dart x hxo hex
    rw [he] at hxy
    have hyx : y = D.pairing.edge x := f.dart_inj _ _ (D.not_mem_outside _ _ hy) hex hxy
    subst hyx
    unfold Mirror at h
    rw [he] at h
    exact hD _ _ _ (f.mirrorAt hx hy h)

end Mirror

/-! ### Pairs with a freely trivial word between them -/

section Pairs

variable {α β : Type*}

/-- `x` comes before `y` in `Z` and the word between them is freely trivial. -/
def OPair (lab : α → X × Bool) (Z : List α) (x y : α) : Prop :=
  ∃ Z₁ Z₂ Z₃ : List α, Z = Z₁ ++ x :: (Z₂ ++ y :: Z₃) ∧ FreeGroup.mk (Z₂.map lab) = 1

/-- `x` and `y` occur in `Z`, in either order, with a freely trivial word between them. -/
def RedPair (lab : α → X × Bool) (Z : List α) (x y : α) : Prop :=
  OPair lab Z x y ∨ OPair lab Z y x

variable {lab : α → X × Bool}

lemma RedPair.symm {Z : List α} {x y : α} (h : RedPair lab Z x y) : RedPair lab Z y x :=
  Or.symm h

lemma OPair.mem_left {Z : List α} {x y : α} (h : OPair lab Z x y) : x ∈ Z := by
  obtain ⟨Z₁, Z₂, Z₃, rfl, -⟩ := h
  simp

lemma OPair.mem_right {Z : List α} {x y : α} (h : OPair lab Z x y) : y ∈ Z := by
  obtain ⟨Z₁, Z₂, Z₃, rfl, -⟩ := h
  simp

lemma RedPair.mem {Z : List α} {x y : α} (h : RedPair lab Z x y) : x ∈ Z ∧ y ∈ Z :=
  h.elim (fun h => ⟨h.mem_left, h.mem_right⟩) fun h => ⟨h.mem_right, h.mem_left⟩

lemma OPair.extend {Z : List α} {x y : α} (h : OPair lab Z x y) (A B : List α) :
    OPair lab (A ++ Z ++ B) x y := by
  obtain ⟨Z₁, Z₂, Z₃, rfl, hm⟩ := h
  exact ⟨A ++ Z₁, Z₂, Z₃ ++ B, by simp, hm⟩

lemma RedPair.extend {Z : List α} {x y : α} (h : RedPair lab Z x y) (A B : List α) :
    RedPair lab (A ++ Z ++ B) x y :=
  h.imp (fun h => h.extend A B) (fun h => h.extend A B)

/-- Reading a list backwards with inverted letters. -/
lemma OPair.reverse {Z : List α} {x y : α} (h : OPair lab Z x y) :
    OPair (fun a => invLetter (lab a)) Z.reverse y x := by
  obtain ⟨Z₁, Z₂, Z₃, rfl, hm⟩ := h
  refine ⟨Z₃.reverse, Z₂.reverse, Z₁.reverse, by simp, ?_⟩
  have e : Z₂.reverse.map (fun a => invLetter (lab a)) = FreeGroup.invRev (Z₂.map lab) := by
    simp [FreeGroup.invRev, List.map_reverse, Function.comp_def, invLetter]
  rw [e, ← FreeGroup.inv_mk, hm, inv_one]

lemma RedPair.reverse {Z : List α} {x y : α} (h : RedPair lab Z x y) :
    RedPair (fun a => invLetter (lab a)) Z.reverse x y :=
  h.elim (fun h => Or.inr h.reverse) (fun h => Or.inl h.reverse)

lemma OPair.congr {lab' : α → X × Bool} {Z : List α} {x y : α} (h : OPair lab Z x y)
    (hl : ∀ a ∈ Z, lab' a = lab a) : OPair lab' Z x y := by
  obtain ⟨Z₁, Z₂, Z₃, rfl, hm⟩ := h
  refine ⟨Z₁, Z₂, Z₃, rfl, ?_⟩
  rw [List.map_congr_left fun a ha => hl a (by simp [ha]), hm]

lemma RedPair.congr {lab' : α → X × Bool} {Z : List α} {x y : α} (h : RedPair lab Z x y)
    (hl : ∀ a ∈ Z, lab' a = lab a) : RedPair lab' Z x y :=
  h.imp (fun h => h.congr hl) (fun h => h.congr hl)

/-- Pushing a pair along a map. -/
lemma OPair.map {g : α → β} {lab' : β → X × Bool} {Z : List α} {x y : α} (h : OPair lab Z x y)
    (hl : ∀ a ∈ Z, lab' (g a) = lab a) : OPair lab' (Z.map g) (g x) (g y) := by
  obtain ⟨Z₁, Z₂, Z₃, rfl, hm⟩ := h
  refine ⟨Z₁.map g, Z₂.map g, Z₃.map g, by simp, ?_⟩
  rw [List.map_map, ← hm]
  congr 1
  exact List.map_congr_left fun a ha => hl a (by simp [ha])

lemma RedPair.map {g : α → β} {lab' : β → X × Bool} {Z : List α} {x y : α}
    (h : RedPair lab Z x y) (hl : ∀ a ∈ Z, lab' (g a) = lab a) :
    RedPair lab' (Z.map g) (g x) (g y) :=
  h.imp (fun h => h.map hl) (fun h => h.map hl)

/-- Pulling a pair back along a map that is injective on the list. -/
lemma OPair.of_map {g : α → β} {lab' : β → X × Bool} {Z : List α} {x y : α}
    (hg : ∀ a ∈ Z, ∀ b ∈ Z, g a = g b → a = b) (hl : ∀ a ∈ Z, lab' (g a) = lab a)
    (hx : x ∈ Z) (hy : y ∈ Z) (h : OPair lab' (Z.map g) (g x) (g y)) : OPair lab Z x y := by
  obtain ⟨W₁, W₂, W₃, he, hm⟩ := h
  obtain ⟨L₁, L', rfl, rfl, h2⟩ := List.map_eq_append_iff.mp he
  obtain ⟨x', L'', rfl, hx', h3⟩ := List.map_eq_cons_iff.mp h2
  obtain ⟨L₂, L''', rfl, rfl, h4⟩ := List.map_eq_append_iff.mp h3
  obtain ⟨y', L₃, rfl, hy', rfl⟩ := List.map_eq_cons_iff.mp h4
  obtain rfl := hg _ (by simp) _ hx hx'
  obtain rfl := hg _ (by simp) _ hy hy'
  refine ⟨L₁, L₂, L₃, rfl, ?_⟩
  rw [List.map_map] at hm
  rw [← hm]
  congr 1
  exact (List.map_congr_left fun a ha => hl a (by simp [ha])).symm

lemma RedPair.of_map {g : α → β} {lab' : β → X × Bool} {Z : List α} {x y : α}
    (hg : ∀ a ∈ Z, ∀ b ∈ Z, g a = g b → a = b) (hl : ∀ a ∈ Z, lab' (g a) = lab a)
    (hx : x ∈ Z) (hy : y ∈ Z) (h : RedPair lab' (Z.map g) (g x) (g y)) : RedPair lab Z x y :=
  h.imp (OPair.of_map hg hl hx hy) (OPair.of_map hg hl hy hx)

/-- Inserting a cancelling pair of letters keeps a pair. -/
lemma OPair.insert {L₁ L₂ : List α} {x y a b : α} (h : OPair lab (L₁ ++ L₂) x y)
    (hab : FreeGroup.mk [lab a, lab b] = 1) : OPair lab (L₁ ++ a :: b :: L₂) x y := by
  obtain ⟨Z₁, Z₂, Z₃, he, hm⟩ := h
  have hab' : ∀ A B : List α, FreeGroup.mk ((A ++ a :: b :: B).map lab) =
      FreeGroup.mk ((A ++ B).map lab) := by
    intro A B
    have e1 : (A ++ a :: b :: B).map lab = A.map lab ++ [lab a, lab b] ++ B.map lab := by simp
    rw [e1, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hab, mul_one, FreeGroup.mul_mk,
      List.map_append]
  rcases List.append_eq_append_iff.mp he with ⟨a', rfl, rfl⟩ | ⟨c', rfl, hc⟩
  · exact ⟨L₁ ++ a :: b :: a', Z₂, Z₃, by simp, hm⟩
  · rcases c' with _ | ⟨x', c''⟩
    · simp only [List.nil_append] at hc
      subst hc
      exact ⟨Z₁ ++ [a, b], Z₂, Z₃, by simp, hm⟩
    · simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      rcases List.append_eq_append_iff.mp hc with ⟨e', rfl, he'⟩ | ⟨g', rfl, rfl⟩
      · rcases e' with _ | ⟨y', e''⟩
        · simp only [List.nil_append] at he'
          subst he'
          refine ⟨Z₁, Z₂ ++ [a, b], Z₃, by simp, ?_⟩
          rw [show Z₂ ++ [a, b] = Z₂ ++ a :: b :: [] from rfl, hab', List.append_nil, hm]
        · simp only [List.cons_append, List.cons.injEq] at he'
          obtain ⟨rfl, rfl⟩ := he'
          exact ⟨Z₁, Z₂, e'' ++ a :: b :: L₂, by simp, hm⟩
      · refine ⟨Z₁, c'' ++ a :: b :: g', Z₃, by simp, ?_⟩
        rw [hab', hm]

lemma RedPair.insert {L₁ L₂ : List α} {x y a b : α} (h : RedPair lab (L₁ ++ L₂) x y)
    (hab : FreeGroup.mk [lab a, lab b] = 1) : RedPair lab (L₁ ++ a :: b :: L₂) x y :=
  h.imp (fun h => h.insert hab) (fun h => h.insert hab)

/-- A pair in `A ++ B` lies in `A`, in `B`, or has one entry in each. -/
lemma OPair.append_cases {A B : List α} {x y : α} (h : OPair lab (A ++ B) x y) :
    (x ∈ A ∧ y ∈ B) ∨ OPair lab A x y ∨ OPair lab B x y := by
  obtain ⟨Z₁, Z₂, Z₃, he, hm⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨a', rfl, rfl⟩ | ⟨c', rfl, hc⟩
  · exact Or.inr (Or.inr ⟨a', Z₂, Z₃, rfl, hm⟩)
  · rcases c' with _ | ⟨x', c''⟩
    · simp only [List.nil_append] at hc
      subst hc
      exact Or.inr (Or.inr ⟨[], Z₂, Z₃, rfl, hm⟩)
    · simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      rcases List.append_eq_append_iff.mp hc with ⟨e', rfl, he'⟩ | ⟨g', rfl, rfl⟩
      · rcases e' with _ | ⟨y', e''⟩
        · simp only [List.nil_append] at he'
          subst he'
          exact Or.inl ⟨by simp, by simp⟩
        · simp only [List.cons_append, List.cons.injEq] at he'
          obtain ⟨rfl, rfl⟩ := he'
          exact Or.inr (Or.inl ⟨Z₁, Z₂, e'', by simp, hm⟩)
      · exact Or.inl ⟨by simp, by simp⟩

lemma RedPair.append_cases {A B : List α} {x y : α} (h : RedPair lab (A ++ B) x y) :
    (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) ∨ RedPair lab A x y ∨ RedPair lab B x y := by
  rcases h with h | h
  · rcases h.append_cases with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases h.append_cases with h | h | h
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Pairs

/-! ### Folding with a record of the pairing -/

section Red

/-- **Folding a freely trivial part of the contour, with the pairing** (`exists_red` with a
record of the new edges): every dart of `Z` is glued to a dart of `Z`, and the part of the
contour between the two is freely trivial. -/
theorem exists_red' : ∀ (n : ℕ) {w : Word X} (D : Diagram P w) (A Z B : List D.Dart),
    Z.length ≤ n → D.Rim (A ++ Z ++ B) →
    FreeGroup.Red (Z.map fun x => invLetter (D.label x)) [] →
    ∃ (v : Word X) (E : Diagram P v) (f : Emb D E), E.Rim ((A ++ B).map f.dart) ∧
      E.area = D.area ∧ ∀ x ∈ Z, ∃ y ∈ Z, E.pairing.edge (f.dart x) = f.dart y ∧
        RedPair (fun x => invLetter (D.label x)) Z x y
  | n, w, D, A, [], B, _, h, _ =>
    ⟨w, D, Emb.refl D, by
      rw [List.append_nil] at h
      change D.Rim ((A ++ B).map id)
      rw [List.map_id]
      exact h, rfl, fun x hx => by simp at hx⟩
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
        obtain ⟨v₁, E₁, f₁, hR₁, hf₁, ha₁⟩ := exists_fold hR hc
        have hR₁' : E₁.Rim (A.map f₁.dart ++ (Z₁ ++ Z₂).map f₁.dart ++ B.map f₁.dart) := by
          simpa using hR₁
        have hlen : ((Z₁ ++ Z₂).map f₁.dart).length ≤ n := by
          have := congrArg List.length hZ
          simp only [List.length_cons, List.length_append] at this hn ⊢
          rw [List.length_map, List.length_append]
          omega
        have hin : ∀ x ∈ z :: Z, x ∉ D.outside := fun x hx =>
          h.2 x (List.mem_append_left _ (List.mem_append_right _ hx))
        have hZ12 : ∀ x ∈ Z₁ ++ Z₂, x ∈ z :: Z := fun x hx => by
          rw [hZ]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
        have hred : FreeGroup.Red (((Z₁ ++ Z₂).map f₁.dart).map
            fun x => invLetter (E₁.label x)) [] := by
          rw [List.map_map]
          have e : (Z₁ ++ Z₂).map ((fun x => invLetter (E₁.label x)) ∘ f₁.dart) =
              (Z₁ ++ Z₂).map fun x => invLetter (D.label x) := by
            refine List.map_congr_left fun x hx => ?_
            rw [Function.comp_apply, f₁.label_dart (hin x (hZ12 x hx))]
          rw [e, List.map_append, h1, h4]
          exact hm
        obtain ⟨v, E, f₂, hR₂, ha₂, hp₂⟩ := exists_red' n E₁ _ _ _ hlen hR₁' hred
        refine ⟨v, E, f₁.trans f₂, ?_, by rw [ha₂, ha₁], ?_⟩
        · have e : (f₁.trans f₂).dart = f₂.dart ∘ f₁.dart := rfl
          rw [e, ← List.map_map]
          simpa using hR₂
        · have hyo : y ∉ D.outside := hin y (by rw [hZ]; simp)
          have hy'o : y' ∉ D.outside := hin y' (by rw [hZ]; simp)
          have hab : FreeGroup.mk [invLetter (D.label y), invLetter (D.label y')] = 1 := by
            rw [hc, invLetter_invLetter]
            rw [show [D.label y', invLetter (D.label y')] = [D.label y'] ++
              FreeGroup.invRev [D.label y'] by simp [FreeGroup.invRev, invLetter]]
            rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]
          have hyy : E.pairing.edge (f₂.dart (f₁.dart y)) = f₂.dart (f₁.dart y') :=
            f₂.edge_eq (f₁.not_mem_outside hyo) (f₁.not_mem_outside hy'o) hf₁
          have key : ∀ x ∈ Z₁ ++ Z₂, ∃ t ∈ Z₁ ++ y :: y' :: Z₂,
              E.pairing.edge ((f₁.trans f₂).dart x) = (f₁.trans f₂).dart t ∧
              RedPair (fun x => invLetter (D.label x)) (Z₁ ++ y :: y' :: Z₂) x t := by
            intro x hx12
            obtain ⟨y'', hy'', he'', hp''⟩ := hp₂ (f₁.dart x) (List.mem_map_of_mem hx12)
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy''
            refine ⟨t, by simp only [List.mem_append, List.mem_cons] at ht ⊢; tauto, he'', ?_⟩
            have hp := RedPair.of_map (lab := fun x => invLetter (D.label x))
              (fun a ha b hb e => f₁.dart_inj a b (hin a (hZ12 a ha)) (hin b (hZ12 b hb)) e)
              (fun a ha => by rw [f₁.label_dart (hin a (hZ12 a ha))]) hx12 ht hp''
            exact hp.insert hab
          intro x hx
          rw [hZ] at hx ⊢
          have hx' : x ∈ Z₁ ∨ x = y ∨ x = y' ∨ x ∈ Z₂ := by
            simpa only [List.mem_append, List.mem_cons] using hx
          rcases hx' with hx' | hxe | hxe | hx'
          · exact key x (by simp [hx'])
          · rw [hxe]
            exact ⟨y', by simp, hyy, Or.inl ⟨Z₁, [], Z₂, by simp, rfl⟩⟩
          · rw [hxe]
            refine ⟨y, by simp, ?_, Or.inr ⟨Z₁, [], Z₂, by simp, rfl⟩⟩
            change E.pairing.edge (f₂.dart (f₁.dart y')) = f₂.dart (f₁.dart y)
            rw [← hyy]
            exact E.pairing.edge_edge _
          · exact key x (by simp [hx'])

end Red

end Diagram

end

end BurnsideDehn
