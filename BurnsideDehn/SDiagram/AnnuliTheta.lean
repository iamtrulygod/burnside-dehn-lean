/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Annuli

/-!
# No θ-annuli in minimal diagrams over `M(S)`

The first part of W25 Lemma 7.1 (Wagner, arXiv:2509.17841) and W20 Lemma 6.1 (Wagner,
arXiv:2010.05381): a minimal diagram over `M(S)` has no θ-annulus.

## The argument

By `Diagram.exists_innermost`, a θ-annulus can be chosen with no θ-edge on any cell inside it;
over `M(S)` every cell has θ-edges, so there are no cells inside at all. The sides of the cells of
the annulus that face the inside are then glued to each other: a dart `x` on the inner side of the
`i`-th cell is paired with a dart `edge x` on the inner side of some cell `j`
(`IsAnnulus.exists_sideArc_edge`). Pick for `x` the unique `q`-letter of the inner side of a
`(θ, q)`-cell of the annulus, or, if all its cells are `(θ, a)`-cells, the unique letter of the
inner side of the first cell. The cells `i` and `j` are distinct and have the same relator; if
they have the same orientation, their inner sides carry the same word, and `x`, `edge x` would
carry the same letter; so they have opposite orientations and form a dipole
(`IsAnnulus.not_dipoleFree`), which a minimal diagram does not have.

## Main definitions

* `BurnsideDehn.Diagram.sideArc`: the darts of the `i`-th cell of a band on its side `s` (the
  bottom for `s = false`, the top for `s = true`).
* `BurnsideDehn.OneOf`: a word with exactly one letter of a kind.

## Main results

* `BurnsideDehn.Diagram.IsAnnulus.side_sideArc`: the bottom of an annulus lies on side `false` of
  its dual path, the top on side `true`.
* `BurnsideDehn.Diagram.IsAnnulus.exists_sideArc_edge`: if no cell lies on the inner side `s` of
  an annulus, the darts of its `s`-side are paired among themselves.
* `BurnsideDehn.Diagram.isDipole_of_relator_eq`: two cells with the same relator and opposite
  orientations, glued along an edge whose letter occurs only once in the first cell, form a dipole.
* `BurnsideDehn.SDiagram.no_tAnnulus_of_dipoleFree`: no θ-annulus with no cells inside in a
  dipole-free diagram over `M(S)`.
* `BurnsideDehn.SDiagram.no_tAnnulus_of_isMinimal`: **no θ-annuli** in a minimal diagram over
  `M(S)`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

/-! ### Words with exactly one letter of a kind -/

section OneOf

variable {X : Type u} (κ : X → Bool)

/-- Exactly one letter of `r` is a `κ`-letter. -/
def OneOf (r : Word X) : Prop := ∃ ℓ : X × Bool, r.filter (fun p => κ p.1) = [ℓ]

variable {κ}

lemma OneOf.invRev {r : Word X} (h : OneOf κ r) : OneOf κ (FreeGroup.invRev r) := by
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨(ℓ.1, !ℓ.2), by rw [filter_invRev, hℓ]; rfl⟩

/-- Two `κ`-letters of a word with exactly one `κ`-letter are equal. -/
lemma OneOf.eq {r : Word X} (h : OneOf κ r) {a b : X × Bool} (ha : a ∈ r) (hb : b ∈ r)
    (hκa : κ a.1 = true) (hκb : κ b.1 = true) : a = b := by
  obtain ⟨ℓ, hℓ⟩ := h
  have ha' : a ∈ r.filter (fun p => κ p.1) := List.mem_filter.mpr ⟨ha, hκa⟩
  have hb' : b ∈ r.filter (fun p => κ p.1) := List.mem_filter.mpr ⟨hb, hκb⟩
  rw [hℓ, List.mem_singleton] at ha' hb'
  rw [ha', hb']

/-- A split word whose two marked letters have opposite signs stays so after inversion. -/
lemma Split.signedWord {r : Word X} {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (h : Split κ r z₁ P₁ z₂ P₂) (hz : z₁.2 ≠ z₂.2) (b : Bool) :
    ∃ z₁' P₁' z₂' P₂', Split κ (BurnsideDehn.signedWord r b) z₁' P₁' z₂' P₂' ∧ z₁'.2 ≠ z₂'.2 := by
  cases b
  · exact ⟨_, _, _, _, h, hz⟩
  · refine ⟨_, _, _, _, by rw [signedWord_true]; exact h.invRev, ?_⟩
    intro h'
    apply hz
    simpa using h'.symm

end OneOf

/-! ### Walking along a face -/

/-- If a property holds at `v` and passes backwards along the face from each dart of `A` to the
previous one, it holds on the whole segment `A` preceding `v`. -/
theorem forall_of_chain {α : Type*} [DecidableEq α] {f : Perm α} {p : α → Prop} {v : α}
    {r : List α} (hv : p v) :
    ∀ (A l : List α), IsBoundary f (l ++ A ++ v :: r) → (∀ x ∈ A, p (f x) → p x) →
      ∀ x ∈ A, p x := by
  intro A
  induction A with
  | nil => intro l _ _ x hx; simp at hx
  | cons a A ih =>
    intro l h hstep
    have h' : IsBoundary f ((l ++ [a]) ++ A ++ v :: r) := by simpa using h
    have ih' := ih (l ++ [a]) h' (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
    have hpa : p (f a) := by
      cases A with
      | nil =>
        have h2 : IsBoundary f (l ++ a :: v :: r) := by simpa using h
        rw [IsBoundary.middle_next h2]
        exact hv
      | cons b A =>
        have h2 : IsBoundary f (l ++ a :: b :: (A ++ v :: r)) := by simpa using h
        rw [IsBoundary.middle_next h2]
        exact ih' b List.mem_cons_self
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hstep _ List.mem_cons_self hpa
    · exact ih' x hx

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-- A dart of a face other than `u` and `v` lies on one of the two arcs between them. -/
lemma mem_arc_or {xs : List D.Dart} (hn : xs.Nodup) {u v z : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (hz : z ∈ xs) (hzu : z ≠ u) (hzv : z ≠ v) :
    z ∈ arc xs u v ∨ z ∈ arc xs v u := by
  have h := rotate_idxOf_eq_arc hn hu hv huv
  have hz' : z ∈ xs.rotate (xs.idxOf u) := List.mem_rotate.mpr hz
  rw [h] at hz'
  simp only [List.mem_cons, List.mem_append] at hz'
  rcases hz' with h | h | h | h
  · exact absurd h hzu
  · exact Or.inl h
  · exact absurd h hzv
  · exact Or.inr h

/-! ### Two cells forming a dipole -/

/-- **Mirror cells form a dipole.** Two distinct cells with the same relator and opposite
orientations, sharing an edge `x | edge x` whose letter occurs only at `x` in the first cell, form
a dipole. -/
theorem isDipole_of_relator_eq {c₁ c₂ : D.Cell} {x : D.Dart} (hne : c₁ ≠ c₂)
    (hx : x ∈ D.cellDarts c₁) (hx' : D.pairing.edge x ∈ D.cellDarts c₂)
    (hrel : D.relator c₁ = D.relator c₂) (hinv : D.inverted c₁ ≠ D.inverted c₂)
    (huniq : ∀ z ∈ D.cellDarts c₁, D.label z = D.label x → z = x) : D.IsDipole c₁ c₂ x := by
  have hW : (D.cellDarts c₂).map D.label =
      FreeGroup.invRev ((D.cellDarts c₁).map D.label) := by
    rw [D.cellDarts_label, D.cellDarts_label, hrel, invRev_signedWord]
    congr 1
    cases h1 : D.inverted c₁ <;> cases h2 : D.inverted c₂ <;> simp_all
  have hlen : (D.cellDarts c₁).length = (D.cellDarts c₂).length := by
    have := congrArg List.length hW
    simp only [List.length_map, FreeGroup.invRev_length] at this
    exact this.symm
  have hnd₁ := (D.cellDarts_isBoundary c₁).nodup
  have hb₂ := (D.cellDarts_isBoundary c₂).reverse
  have hL : (D.cellDarts c₂).reverse.map D.label =
      (D.cellDarts c₁).map (fun z => invLetter (D.label z)) := by
    rw [List.map_reverse, hW]
    simp [FreeGroup.invRev, invLetter, Function.comp_def]
  have hrev : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < (D.cellDarts c₁).length)
      (h₂ : k₂ < (D.cellDarts c₂).reverse.length), k₁ = k₂ →
      D.label (D.cellDarts c₂).reverse[k₂] = invLetter (D.label (D.cellDarts c₁)[k₁]) := by
    intro k₁ k₂ h₁ h₂ hk
    subst hk
    have := List.getElem_of_eq hL (by simpa using h₂)
    simpa only [List.getElem_map] using this
  have hidx : ∀ {l : List D.Dart} {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i = j →
      l[i] = l[j] := by
    intro l i j hi hj h
    subst h
    rfl
  obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hx
  obtain ⟨q, hq, hqx⟩ := List.getElem_of_mem hx'
  -- the position of `edge x` in the reversed second cell is the position of `x` in the first one
  have hk : (D.cellDarts c₁).length - 1 - q < (D.cellDarts c₂).reverse.length := by
    simp only [List.length_reverse]; omega
  have hmir : (D.cellDarts c₂).reverse[(D.cellDarts c₁).length - 1 - q] = D.pairing.edge x := by
    rw [List.getElem_reverse, ← hqx]
    exact hidx _ _ (by omega)
  have hpq : (D.cellDarts c₁).length - 1 - q = p := by
    have h1 := hrev _ _ (by omega) hk rfl
    rw [hmir, D.paired] at h1
    have h2 : D.label x = D.label (D.cellDarts c₁)[(D.cellDarts c₁).length - 1 - q] := by
      have := congrArg invLetter h1
      simpa only [invLetter_invLetter] using this
    have h3 := huniq _ (List.getElem_mem _) h2.symm
    rw [← hpx] at h3
    exact (List.Nodup.getElem_inj_iff hnd₁).mp h3
  have hmir' : (D.cellDarts c₂).reverse[p]'(by simp only [List.length_reverse]; omega) =
      D.pairing.edge x := by
    rw [← hmir]
    exact hidx _ _ hpq.symm
  refine ⟨hne, hx, hx', hlen, fun t => ?_⟩
  have e1 := isBoundary_pow_apply_getElem hb₂ p (by simp only [List.length_reverse]; omega) t
  have e2 := isBoundary_pow_apply_getElem (D.cellDarts_isBoundary c₁) p hp t
  rw [hmir'] at e1
  rw [hpx] at e2
  rw [e1, e2]
  exact hrev _ _ _ _ (by simp [hlen])

/-- In a cell with exactly two `κ`-letters, of opposite signs, a `κ`-letter occurs only once. -/
theorem eq_of_label_eq_of_twoOf {κ : X → Bool} {c : D.Cell}
    (h : TwoOf κ (signedWord (D.relator c) (!D.inverted c))) {x z : D.Dart}
    (hx : x ∈ D.cellDarts c) (hz : z ∈ D.cellDarts c) (hκ : κ (D.label x).1 = true)
    (hl : D.label z = D.label x) : z = x := by
  rw [← D.cellDarts_label c] at h
  obtain ⟨a, b, hab, hs⟩ := h
  have hds : ((D.cellDarts c).filter (fun d => κ (D.label d).1)).map D.label = [a, b] := by
    rw [← hab, List.filter_map]
    rfl
  obtain ⟨u, l₁, hl₁, hu, hl₁'⟩ := List.map_eq_cons_iff.mp hds
  obtain ⟨v, l₂, hl₂, hv, hl₂'⟩ := List.map_eq_cons_iff.mp hl₁'
  rw [List.map_eq_nil_iff] at hl₂'
  subst hl₂'
  have hxm : x ∈ (D.cellDarts c).filter (fun d => κ (D.label d).1) :=
    List.mem_filter.mpr ⟨hx, hκ⟩
  have hzm : z ∈ (D.cellDarts c).filter (fun d => κ (D.label d).1) :=
    List.mem_filter.mpr ⟨hz, by rw [hl]; exact hκ⟩
  rw [hl₁, hl₂] at hxm hzm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm hzm
  have hab' : D.label u ≠ D.label v := by
    rw [hu, hv]
    intro h
    exact hs (congrArg Prod.snd h)
  rcases hxm with rfl | rfl <;> rcases hzm with rfl | rfl
  · rfl
  · exact absurd hl.symm hab'
  · exact absurd hl hab'
  · rfl

/-! ### The sides of the cells of a band -/

variable {Z : Set X} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

variable (D) in
/-- The darts of the `i`-th cell of a band on its side `s`: the bottom arc (from the incoming to
the outgoing `Z`-dart, in face order) for `s = false`, the top arc for `s = true`. -/
def sideArc (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (s : Bool) (i : Fin m) :
    List D.Dart :=
  bif s then arc (D.cellDarts (cell i)) (y i.succ) (D.pairing.edge (y i.castSucc))
  else arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ)

@[simp] lemma sideArc_false (i : Fin m) : sideArc D cell y false i =
    arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ) := rfl

@[simp] lemma sideArc_true (i : Fin m) : sideArc D cell y true i =
    arc (D.cellDarts (cell i)) (y i.succ) (D.pairing.edge (y i.castSucc)) := rfl

lemma IsBand.mem_sideArc (hB : D.IsBand Z m cell y) {s : Bool} {i : Fin m} {x : D.Dart}
    (hx : x ∈ sideArc D cell y s i) :
    x ∈ D.cellDarts (cell i) ∧ x ≠ D.pairing.edge (y i.castSucc) ∧ x ≠ y i.succ := by
  have hst := hB.step i
  have hn := (D.cellDarts_isBoundary (cell i)).nodup
  cases s
  · exact mem_arc hst.mem hn hx
  · obtain ⟨h1, h2, h3⟩ := mem_arc hst.mem' hn hx
    exact ⟨h1, h3, h2⟩

lemma IsBand.not_isZDart_of_mem_sideArc (hB : D.IsBand Z m cell y) {s : Bool} {i : Fin m}
    {x : D.Dart} (hx : x ∈ sideArc D cell y s i) : ¬ D.IsZDart Z x := by
  obtain ⟨hxm, hxu, hxv⟩ := hB.mem_sideArc hx
  intro hZ
  rcases (hB.step i).only x hxm hZ with h | h
  · exact hxu h
  · exact hxv h

/-- If the relator of the `i`-th cell of a band splits at its two `Z`-letters into two words with
exactly one `κ'`-letter each, both sides of the cell carry exactly one `κ'`-letter. -/
lemma IsBand.oneOf_sideArc {κ κ' : X → Bool} (hB : D.IsBand {x | κ x = true} m cell y)
    (i : Fin m) {z₁ z₂ : X × Bool} {P₁ P₂ : Word X} (hs : Split κ (D.relator (cell i)) z₁ P₁ z₂ P₂)
    (h₁ : OneOf κ' P₁) (h₂ : OneOf κ' P₂) (s : Bool) :
    OneOf κ' ((sideArc D cell y s i).map D.label) := by
  rcases (hB.step i).arcs_cases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> cases s <;>
    simp only [sideArc_false, sideArc_true, e1, e2]
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁
  · exact h₁.invRev
  · exact h₂.invRev
  · exact h₂.invRev
  · exact h₁.invRev

/-- Two cells of a band with the same relator and the same orientation carry the same words on
their sides. -/
theorem IsBand.sideArc_label_eq {κ : X → Bool} (hB : D.IsBand {x | κ x = true} m cell y)
    {i j : Fin m} {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (hs : Split κ (signedWord (D.relator (cell i)) (!D.inverted (cell i))) z₁ P₁ z₂ P₂)
    (hz : z₁.2 ≠ z₂.2) (hrel : D.relator (cell i) = D.relator (cell j))
    (hinv : D.inverted (cell i) = D.inverted (cell j)) (s : Bool) :
    (sideArc D cell y s i).map D.label = (sideArc D cell y s j).map D.label := by
  have hs' : Split κ (signedWord (D.relator (cell j)) (!D.inverted (cell j))) z₁ P₁ z₂ P₂ := by
    rw [← hrel, ← hinv]
    exact hs
  have hsign : (D.label (y i.succ)).2 = (D.label (y j.succ)).2 := by
    rw [hB.sign_eq i.succ, hB.sign_eq j.succ]
  rcases (hB.step i).split_cases hs with ⟨-, hi1, hi2, hi3⟩ | ⟨-, hi1, hi2, hi3⟩ <;>
    rcases (hB.step j).split_cases hs' with ⟨-, hj1, hj2, hj3⟩ | ⟨-, hj1, hj2, hj3⟩
  · cases s
    · exact hi1.trans hj1.symm
    · exact hi3.trans hj3.symm
  · rw [hi2, hj2] at hsign
    exact absurd hsign.symm hz
  · rw [hi2, hj2] at hsign
    exact absurd hsign hz
  · cases s
    · exact hi1.trans hj1.symm
    · exact hi3.trans hj3.symm

/-! ### The sides of an annulus -/

/-- The edge entering the `i`-th cell of an annulus is the reverse of a dart of its dual path. -/
lemma IsAnnulus.edge_castSucc_eq (hA : D.IsAnnulus Z m cell y) (i : Fin m) :
    D.pairing.edge (y i.castSucc) = D.pairing.edge (y ((finRotate m).symm i).succ) := by
  rw [hA.y_succ_eq, Equiv.apply_symm_apply]

/-- A dart of a cell of an annulus other than its two `Z`-darts is not on the dual path. -/
lemma IsAnnulus.not_path (hA : D.IsAnnulus Z m cell y) {i : Fin m} {x : D.Dart}
    (hx : x ∈ D.cellDarts (cell i)) (hxu : x ≠ D.pairing.edge (y i.castSucc))
    (hxv : x ≠ y i.succ) : (∀ j : Fin m, y j.succ ≠ x) ∧ ∀ j : Fin m, D.pairing.edge (y j.succ) ≠ x := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hji := hA.1.injective (D.cell_eq_of_mem _ _ _ (hj ▸ (hA.1.step j).mem') hx)
    subst hji
    exact hxv hj.symm
  · have hm : D.pairing.edge (y j.succ) ∈ D.cellDarts (cell (finRotate m j)) := by
      rw [hA.y_succ_eq]
      exact (hA.1.step _).mem
    have hji := hA.1.injective (D.cell_eq_of_mem _ _ _ (hj ▸ hm) hx)
    apply hxu
    rw [← hj, hA.y_succ_eq, hji]

/-- **The sides of an annulus.** The bottom of an annulus lies on side `false` of its dual path,
the top on side `true`. -/
theorem IsAnnulus.side_sideArc (hA : D.IsAnnulus Z m cell y) (s : Bool) (i : Fin m)
    {x : D.Dart} (hx : x ∈ sideArc D cell y s i) : Side hA.dualPath s (Sum.inl x) := by
  have hst := hA.1.step i
  have hn := (D.cellDarts_isBoundary (cell i)).nodup
  -- moving along the face, off the path, stays on the same side
  have hmove : ∀ s z, z ∈ D.cellDarts (cell i) → z ≠ D.pairing.edge (y i.castSucc) →
      z ≠ y i.succ → Side hA.dualPath s (Sum.inl (D.pairing.face z)) →
        Side hA.dualPath s (Sum.inl z) := by
    intro s z hz hzu hzv h
    obtain ⟨hg, he⟩ := hA.not_path hz hzu hzv
    have h1 : (cut hA.dualPath).components (Sum.inl z) (Sum.inl (D.pairing.face z)) := by
      have h2 : (cut hA.dualPath).vertex (Sum.inl z) = Sum.inl (D.pairing.face z) := by
        rw [cut_vertex, Perm.mul_apply, perm_inl_other (M := dual D.pairing) hg he]
        change Sum.inl ((dual D.pairing).vertex z) = _
        rw [dual_vertex]
      have h3 := (cut hA.dualPath).vertex_le_components
        (SameCycle.rfl (x := (Sum.inl z : D.Dart ⊕ Bool × Fin m))).apply_right
      rwa [h2] at h3
    exact (side_iff_of_components _ h1).mpr h
  cases s
  · have hb : IsBoundary D.pairing.face ([D.pairing.edge (y i.castSucc)] ++
        arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ) ++
          y i.succ :: arc (D.cellDarts (cell i)) (y i.succ) (D.pairing.edge (y i.castSucc))) := by
      have h := (D.cellDarts_isBoundary (cell i)).rotate
        ((D.cellDarts (cell i)).idxOf (D.pairing.edge (y i.castSucc)))
      rw [rotate_idxOf_eq_arc hn hst.mem hst.mem' hst.ne] at h
      simpa using h
    have hv : Side hA.dualPath false (Sum.inl (y i.succ)) :=
      (side_iff_of_components _ (cut_components_g hA.dualPath i)).mpr
        ((side_inr_iff _ dual_genusZero' _ _ _).mpr rfl)
    refine forall_of_chain (p := fun z => Side hA.dualPath false (Sum.inl z)) hv _ _ hb ?_ x hx
    intro z hz
    obtain ⟨hzm, hzu, hzv⟩ := mem_arc hst.mem hn hz
    exact hmove false z hzm hzu hzv
  · have hb : IsBoundary D.pairing.face ([y i.succ] ++
        arc (D.cellDarts (cell i)) (y i.succ) (D.pairing.edge (y i.castSucc)) ++
          D.pairing.edge (y i.castSucc) ::
            arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ)) := by
      have h := (D.cellDarts_isBoundary (cell i)).rotate ((D.cellDarts (cell i)).idxOf (y i.succ))
      rw [rotate_idxOf_eq_arc hn hst.mem' hst.mem hst.ne.symm] at h
      simpa using h
    have hu : Side hA.dualPath true (Sum.inl (D.pairing.edge (y i.castSucc))) := by
      rw [hA.edge_castSucc_eq]
      exact (side_iff_of_components _ (cut_components_edge hA.dualPath _)).mpr
        ((side_inr_iff _ dual_genusZero' _ _ _).mpr rfl)
    refine forall_of_chain (p := fun z => Side hA.dualPath true (Sum.inl z)) hu _ _ hb ?_ x hx
    intro z hz
    obtain ⟨hzm, hzv, hzu⟩ := mem_arc hst.mem' hn hz
    exact hmove true z hzm hzu hzv

/-- **An annulus with nothing inside.** If no cell lies on the inner side `s` of an annulus, every
dart on the `s`-side of a cell of the annulus is paired with a dart on the `s`-side of a cell of
the annulus. -/
theorem IsAnnulus.exists_sideArc_edge (hA : D.IsAnnulus Z m cell y) {s : Bool}
    (hs : InnerSide hA s) (hnone : ∀ c, ¬ CellInside hA s c) {i : Fin m} {x : D.Dart}
    (hx : x ∈ sideArc D cell y s i) : ∃ j, D.pairing.edge x ∈ sideArc D cell y s j := by
  obtain ⟨hxm, hxu, hxv⟩ := hA.1.mem_sideArc hx
  obtain ⟨hg, he⟩ := hA.not_path hxm hxu hxv
  have hxZ := hA.1.not_isZDart_of_mem_sideArc hx
  have h1 := cut_components_edge_other hA.dualPath (M := dual D.pairing) hg he
  have h2 : Side hA.dualPath s (Sum.inl (D.pairing.edge x)) :=
    (side_iff_of_components _ h1).mp (hA.side_sideArc s i hx)
  have hno : D.pairing.edge x ∉ D.outside := fun hm => hs _ hm h2
  obtain ⟨c', hc'⟩ := D.exists_cell _ hno
  by_cases hcell : ∃ j, cell j = c'
  · obtain ⟨j, rfl⟩ := hcell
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
    exfalso
    apply hnone c'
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

/-- **A dipole on an empty annulus.** Let `x` be a dart on the side `s` of the `i`-th cell of an
annulus, paired with a dart on the side `s` of the `j`-th cell. Suppose the two cells have the same
relator, the `s`-side of the `i`-th cell carries exactly one `κ'`-letter, the letter of `x`, the
relator has exactly two `κ'`-letters, and it splits at its two `Z`-letters, which have opposite
signs. Then the diagram has a dipole. -/
theorem IsAnnulus.not_dipoleFree {κ κ' : X → Bool} (hA : D.IsAnnulus {x | κ x = true} m cell y)
    {s : Bool} {i j : Fin m} {x : D.Dart} (hx : x ∈ sideArc D cell y s i)
    (hx' : D.pairing.edge x ∈ sideArc D cell y s j) (hκ : κ' (D.label x).1 = true)
    (hone : OneOf κ' ((sideArc D cell y s i).map D.label))
    (hrel : D.relator (cell i) = D.relator (cell j))
    (hsplit : ∀ b, ∃ z₁ P₁ z₂ P₂, Split κ (signedWord (D.relator (cell i)) b) z₁ P₁ z₂ P₂ ∧
      z₁.2 ≠ z₂.2)
    (htwo : TwoOf κ' (D.relator (cell i))) : ¬ D.DipoleFree := by
  intro hD
  have hlab : D.label (D.pairing.edge x) = invLetter (D.label x) := D.paired x
  have hκ' : κ' (D.label (D.pairing.edge x)).1 = true := by rw [hlab]; exact hκ
  have hxm := (hA.1.mem_sideArc hx).1
  have hx'm := (hA.1.mem_sideArc hx').1
  have hlx : D.label x ∈ (sideArc D cell y s i).map D.label := List.mem_map_of_mem hx
  by_cases hinv : D.inverted (cell i) = D.inverted (cell j)
  · obtain ⟨z₁, P₁, z₂, P₂, hs, hz⟩ := hsplit (!D.inverted (cell i))
    have heq := hA.1.sideArc_label_eq hs hz hrel hinv s
    have hlx' : D.label (D.pairing.edge x) ∈ (sideArc D cell y s i).map D.label := by
      rw [heq]
      exact List.mem_map_of_mem hx'
    have h3 := hone.eq hlx hlx' hκ hκ'
    rw [hlab] at h3
    have h4 := congrArg Prod.snd h3
    simp [invLetter] at h4
  · have hne : i ≠ j := by
      rintro rfl
      exact hinv rfl
    exact hD (cell i) (cell j) x (isDipole_of_relator_eq (fun h => hne (hA.1.injective h)) hxm hx'm
      hrel hinv (fun z hz hl => eq_of_label_eq_of_twoOf (htwo.signedWord _) hxm hz hκ hl))

end Diagram

/-! ### θ-annuli over `M(S)` -/

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {P : Presentation S.Gen} {w : Word S.Gen} {D : Diagram P w}

lemma ruleOf_of_relator_eq_thetaQWord {c : D.Cell} {r : R} {k : Fin (S.N + 1)}
    (h : D.relator c = thetaQWord S r k) {z : D.Dart} (hz : z ∈ D.cellDarts c)
    (ht : D.IsZDart (tLetters S) z) : ruleOf S (D.label z).1 = some r := by
  obtain ⟨p, hp, hpz⟩ := exists_mem_relator hz
  rw [h] at hp
  rw [← hpz]
  change isT S (D.label z).1 = true at ht
  rw [← hpz] at ht
  simp only [thetaQWord, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | hp | rfl | hp | rfl
  · simp [qLetter, isT] at ht
  · rfl
  · exact absurd ht (by rw [noneOf_aWord_t S _ p hp]; simp)
  · simp [qLetter, isT] at ht
  · exact absurd ht (by rw [noneOf_aWord_t S _ p hp]; simp)
  · rfl

omit [DecidableEq Y] in
lemma ruleOf_of_relator_eq_thetaAWord {c : D.Cell} {r : R} {k : Fin (S.N + 1)} {a : Y}
    (h : D.relator c = thetaAWord S r k a) {z : D.Dart} (hz : z ∈ D.cellDarts c)
    (ht : D.IsZDart (tLetters S) z) : ruleOf S (D.label z).1 = some r := by
  obtain ⟨p, hp, hpz⟩ := exists_mem_relator hz
  rw [h] at hp
  rw [← hpz]
  change isT S (D.label z).1 = true at ht
  rw [← hpz] at ht
  simp only [thetaAWord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rfl
  · simp [aLetter, isT] at ht
  · rfl
  · simp [aLetter, isT] at ht

lemma partOf_of_relator_eq_thetaQWord {c : D.Cell} {r : R} {k : Fin (S.N + 1)}
    (h : D.relator c = thetaQWord S r k) {z : D.Dart} (hz : z ∈ D.cellDarts c)
    (hq : D.IsZDart (qLetters S) z) : partOf S (D.label z).1 = some k := by
  obtain ⟨p, hp, hpz⟩ := exists_mem_relator hz
  rw [h] at hp
  rw [← hpz]
  change isQ S (D.label z).1 = true at hq
  rw [← hpz] at hq
  simp only [thetaQWord, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | hp | rfl | hp | rfl
  · simp [qLetter, partOf, (S.rule r).part_src]
  · simp [tLetter, isQ] at hq
  · exact absurd hq (by rw [noneOf_aWord_q S _ p hp]; simp)
  · simp [qLetter, partOf, (S.rule r).part_tgt]
  · exact absurd hq (by rw [noneOf_aWord_q S _ p hp]; simp)
  · simp [tLetter, isQ] at hq

omit [DecidableEq Y] in
lemma gen_of_relator_eq_thetaAWord {c : D.Cell} {r : R} {k : Fin (S.N + 1)} {a : Y}
    (h : D.relator c = thetaAWord S r k a) {z : D.Dart} (hz : z ∈ D.cellDarts c)
    (ht : ¬ D.IsZDart (tLetters S) z) : (D.label z).1 = aGen S a := by
  obtain ⟨p, hp, hpz⟩ := exists_mem_relator hz
  rw [h] at hp
  rw [← hpz]
  change ¬ isT S (D.label z).1 = true at ht
  rw [← hpz] at ht
  simp only [thetaAWord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (ht rfl).elim
  · rfl
  · exact (ht rfl).elim
  · rfl

lemma oneOf_q_split_thetaQWord₁ (r : R) (k : Fin (S.N + 1)) :
    OneOf (isQ S) (aWord S ((S.rule r).α (k + 1))⁻¹ ++ qLetter S ((S.rule r).tgt k) false ::
      aWord S ((S.rule r).ω k)⁻¹) := by
  refine ⟨qLetter S ((S.rule r).tgt k) false, ?_⟩
  simp only [List.filter_append, List.filter_cons, (noneOf_aWord_q S _).filter_eq_nil]
  simp [qLetter, isQ]

omit [DecidableEq Y] in
lemma oneOf_q_split_thetaQWord₂ (r : R) (k : Fin (S.N + 1)) :
    OneOf (isQ S) [qLetter S ((S.rule r).src k) true] :=
  ⟨qLetter S ((S.rule r).src k) true, by simp [qLetter, isQ]⟩

lemma oneOf_aLetter (a : Y) (b : Bool) : OneOf (isLetter S a) [aLetter S a b] :=
  ⟨aLetter S a b, by simp [aLetter, isLetter]⟩

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- **No empty θ-annuli over `M(S)`.** In a dipole-free diagram over `M(S)`, no θ-annulus has an
inner side without cells. -/
theorem no_tAnnulus_of_dipoleFree {D : Diagram (mPres S) w} {m : ℕ} {cell : Fin m → D.Cell}
    {y : Fin (m + 1) → D.Dart} (hD : D.DipoleFree) (hA : IsTAnnulus D m cell y) {s : Bool}
    (hs : InnerSide hA s) (hnone : ∀ c, ¬ CellInside hA s c) : False := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  have hA' : D.IsAnnulus {x | isT S x = true} m cell y := hA
  -- the rule of all the θ-edges of the annulus
  have hrule : ∀ (i j : Fin m) (r r' : R),
      ruleOf S (D.label (y i.succ)).1 = some r → ruleOf S (D.label (y j.succ)).1 = some r' →
        r = r' := by
    intro i j r r' hr hr'
    have e := (IsTBand.rule_eq hP hA.1 i.succ).trans (IsTBand.rule_eq hP hA.1 j.succ).symm
    rw [hr, hr'] at e
    exact Option.some.inj e
  by_cases hq : ∃ i, IsTQCell D (cell i)
  · -- a `(θ, q)`-cell: its `s`-side has exactly one `q`-letter
    obtain ⟨i, r, k, hrk⟩ := hq
    have hsplit : Split (isT S) (D.relator (cell i)) (tLetter S r (k + 1) true)
        (aWord S ((S.rule r).α (k + 1))⁻¹ ++ qLetter S ((S.rule r).tgt k) false ::
          aWord S ((S.rule r).ω k)⁻¹) (tLetter S r k false) [qLetter S ((S.rule r).src k) true] := by
      rw [hrk]
      exact split_thetaQWord_t S r k
    have hone := hA'.1.oneOf_sideArc i hsplit (oneOf_q_split_thetaQWord₁ r k)
      (oneOf_q_split_thetaQWord₂ r k) s
    obtain ⟨ℓ, hℓ⟩ := hone
    have hℓm : ℓ ∈ ((sideArc D cell y s i).map D.label).filter (fun p => isQ S p.1) := by
      rw [hℓ]
      exact List.mem_singleton_self _
    rw [List.mem_filter] at hℓm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hℓm.1
    have hxq : isQ S (D.label x).1 = true := hℓm.2
    obtain ⟨j, hx'⟩ := hA.exists_sideArc_edge hs hnone hx
    have hxm := (hA.1.mem_sideArc hx).1
    have hx'm := (hA.1.mem_sideArc hx').1
    have hx'q : D.IsZDart (qLetters S) (D.pairing.edge x) := isZDart_edge.mpr hxq
    obtain ⟨r', k', hrk'⟩ := isTQCell_of_isZDart_q hP hx'm hx'q
    have hrr : r = r' := hrule i j r r'
      (ruleOf_of_relator_eq_thetaQWord hrk (hA.1.step i).mem' (hA.1.isZ _))
      (ruleOf_of_relator_eq_thetaQWord hrk' (hA.1.step j).mem' (hA.1.isZ _))
    have hkk : k = k' := by
      have h1 := partOf_of_relator_eq_thetaQWord hrk hxm hxq
      have h2 := partOf_of_relator_eq_thetaQWord hrk' hx'm hx'q
      rw [D.paired] at h2
      exact Option.some.inj (h1.symm.trans h2)
    subst hrr hkk
    refine hA'.not_dipoleFree (κ' := isQ S) hx hx' hxq ⟨_, hℓ⟩ (hrk.trans hrk'.symm) ?_ ?_ hD
    · exact (hsplit.signedWord (by simp [tLetter]))
    · rw [hrk]
      exact thetaQWord_twoOf_q S r k
  · -- all the cells are `(θ, a)`-cells: the `s`-side of a cell is one letter
    push Not at hq
    have hta : ∀ i, IsTACell D (cell i) := fun i =>
      ((isTQCell_or_isTACell_of_isZDart_t hP (hA.1.step i).mem' (hA.1.isZ _)).resolve_left
        (hq i))
    set i : Fin m := ⟨0, hA.2.1⟩
    obtain ⟨r, k, a, ha, hrk⟩ := hta i
    have hsplit : Split (isT S) (D.relator (cell i)) (tLetter S r k true) [aLetter S a true]
        (tLetter S r k false) [aLetter S a false] := by
      rw [hrk]
      exact split_thetaAWord_t S r k a
    have hone := hA'.1.oneOf_sideArc i hsplit (oneOf_aLetter a true) (oneOf_aLetter a false) s
    obtain ⟨ℓ, hℓ⟩ := hone
    have hℓm : ℓ ∈ ((sideArc D cell y s i).map D.label).filter (fun p => isLetter S a p.1) := by
      rw [hℓ]
      exact List.mem_singleton_self _
    rw [List.mem_filter] at hℓm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hℓm.1
    have hxa : isLetter S a (D.label x).1 = true := hℓm.2
    obtain ⟨j, hx'⟩ := hA.exists_sideArc_edge hs hnone hx
    have hx'm := (hA.1.mem_sideArc hx').1
    obtain ⟨r', k', a', ha', hrk'⟩ := hta j
    have hlab : (D.label (D.pairing.edge x)).1 = (D.label x).1 := by rw [D.paired]; rfl
    have haa : a = a' := by
      have h1 := gen_of_relator_eq_thetaAWord hrk' hx'm (hA.1.not_isZDart_of_mem_sideArc hx')
      rw [hlab] at h1
      rw [h1] at hxa
      exact (by simpa [aGen, isLetter] using hxa : a' = a).symm
    subst haa
    have hrr : r = r' := hrule i j r r'
      (ruleOf_of_relator_eq_thetaAWord hrk (hA.1.step i).mem' (hA.1.isZ _))
      (ruleOf_of_relator_eq_thetaAWord hrk' (hA.1.step j).mem' (hA.1.isZ _))
    have hkk : k = k' := by
      have h1 : S.sec a = k := ha.2
      have h2 : S.sec a = k' := ha'.2
      exact h1.symm.trans h2
    subst hrr hkk
    refine hA'.not_dipoleFree (κ' := isLetter S a) hx hx' hxa ⟨_, hℓ⟩ (hrk.trans hrk'.symm) ?_ ?_ hD
    · exact (hsplit.signedWord (by simp [tLetter]))
    · rw [hrk]
      exact thetaAWord_twoOf_a S r k a

/-- **No θ-annuli** (W25 Lemma 7.1, W20 Lemma 6.1): a minimal diagram over `M(S)` has no
θ-annulus. -/
theorem no_tAnnulus_of_isMinimal {D : Diagram (mPres S) w} (hD : D.IsMinimal) (m : ℕ)
    (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : ¬ IsTAnnulus D m cell y := by
  intro hA0
  by_cases ho : D.outside = []
  · have hw := Diagram.eq_nil_of_outside_eq_nil D ho
    subst hw
    have h0 := hD (Diagram.empty _)
    rw [Diagram.area_empty] at h0
    have h1 : Fintype.card D.Cell = 0 := Nat.le_zero.mp h0
    exact (Fintype.card_eq_zero_iff.mp h1).false (cell ⟨0, hA0.2.1⟩)
  · obtain ⟨m, cell, y, hA, s, hs, hfree⟩ := exists_innermost (hD.components ho) ho
      (forall_isBandCell_t (mRels_subset ∅)) ⟨m, cell, y, hA0⟩
    have hnone : ∀ c, ¬ CellInside hA s c := fun c hc => by
      obtain ⟨u, hu, -, -, -, huZ, -⟩ := isBandCell_t_of_mPres (S := S) c
      exact hfree c hc u hu huZ
    exact no_tAnnulus_of_dipoleFree hD.dipoleFree hA hs hnone

end SDiagram

end

end BurnsideDehn
