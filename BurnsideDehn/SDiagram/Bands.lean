/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Groups
import BurnsideDehn.Diagram.Annulus

/-!
# q-bands, θ-bands and a-bands

Bands in diagrams over the groups of an S-machine (W25 §7.2, W20 §6.2, where W25 is Wagner,
arXiv:2509.17841, and W20 is Wagner, arXiv:2010.05381), as `Z`-bands of the general layer
(`BurnsideDehn.Diagram.IsBand`):

* q-bands: `Z` is the set of all state letters. The papers take `Z = Q_i^{±1}` for one part
  `Q_i`; since both `q`-letters of a `(θ, q)`-relator lie in the same part, all the `q`-letters of
  a q-band lie in one part (`IsQBand.part_eq`), and the two choices give the same bands.
* θ-bands: `Z` is the set of all letters `θ_i`. The papers take the letters of one positive rule
  `θ`; both `θ`-letters of a relator belong to the same rule, so all the `θ`-letters of a θ-band do
  (`IsTBand.rule_eq`).
* a-bands: `Z = {a}` for a tape letter `a`, and, as in the papers, all cells are `(θ, a)`-cells.

## Letters of a kind in the relators

The papers use that a relator contains either no letters of the relevant kind or exactly two, of
opposite signs (W25 §7.1–7.2): this makes every cell with such an edge a band cell. Here:
`TwoOf κ r` (exactly two `κ`-letters, of opposite signs) and `NoneOf κ r`, for a Boolean predicate
`κ` on generators. Every `(θ, q)`- and `(θ, a)`-relator has exactly two `θ`-letters, every `a`-
relator and the hub none (`mΩRels_t`, `gΩRels_t`); every `(θ, q)`-relator has exactly two
`q`-letters, the other relators of `M_Ω(S)` none (`mΩRels_q`); a `(θ, a)`-relator `θ_i a θ_i⁻¹ a⁻¹`
has exactly two letters `a` and no other tape letter (`thetaAWord_twoOf_a`, `thetaAWord_noneOf_a`).
Hence (`Diagram.forall_isBandCell_of`) the hypothesis "every cell with a `Z`-edge is a band cell"
of `Diagram.exists_innermost`, `Diagram.exists_maximal` and `Diagram.IsMaximal.ends_on_contour`
holds for θ-letters in diagrams over `M(S)`, `M_Ω(S)`, `G(S)`, `G_Ω(S)`, and for q-letters in
diagrams over `M(S)`, `M_Ω(S)` (`forall_isBandCell_t`, `forall_isBandCell_q`).

## Cells of a band

For a cell of a band entered through `edge y` and left through `y'`, its word read from `edge y`
is `edge y`, the bottom arc, `y'`, the top arc (`Diagram.BandStep.label_rotate`). If the relator of
the cell is, up to a cyclic permutation, `z₁ P₁ z₂ P₂` with `z₁`, `z₂` its only `Z`-letters
(`Split`), the bottom and top arcs are `P₁` and `P₂` or `P₂` and `P₁`
(`Diagram.BandStep.split_cases`). The splits of the relators of `M(S)` are listed in
`split_thetaQWord_t`, `split_thetaQWord_q`, `split_thetaAWord_t`, `split_thetaAWord_a`.

## Labels

* `Diagram.IsBand.botLabel`, `Diagram.IsBand.topLabel`: the labels of the bottom and the top of a
  band, both read from `e₀` to `e_m` (the paths `q₁`, `q₂` of the standard factorization
  `e₀⁻¹ q₁ e_m q₂⁻¹`).
* `SDiagram.history`: the history of a q-band, the projection of the label of its bottom onto the
  positive rules (W25 §7.2); `history_length`: it has one letter per cell; `history_eq_top`: the
  top gives the same history.
* `SDiagram.base`: the base of a band, the projection (without reduction) of the label of its bottom
  onto the parts `Q_0, …, Q_N`; for a θ-band it has one letter per `(θ, q)`-cell
  (`base_length`).
* `SDiagram.tape`: the projection of a word onto the tape alphabet, e.g. the tape word read along
  a side of a θ-band.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

/-! ### Letters of a kind -/

section Kinds

variable {X : Type u} (κ : X → Bool)

/-- Exactly two letters of `r` are `κ`-letters (letters `x^{±1}` with `κ x`), and they have
opposite signs. -/
def TwoOf (r : Word X) : Prop :=
  ∃ x y : X × Bool, r.filter (fun p => κ p.1) = [x, y] ∧ x.2 ≠ y.2

/-- No letter of `r` is a `κ`-letter. -/
def NoneOf (r : Word X) : Prop := ∀ p ∈ r, κ p.1 = false

variable {κ}

lemma filter_invRev (r : Word X) :
    (FreeGroup.invRev r).filter (fun p => κ p.1) =
      FreeGroup.invRev (r.filter fun p => κ p.1) := by
  simp only [FreeGroup.invRev, List.filter_reverse, List.filter_map]
  rfl

lemma TwoOf.invRev {r : Word X} (h : TwoOf κ r) : TwoOf κ (FreeGroup.invRev r) := by
  obtain ⟨x, y, hxy, hs⟩ := h
  refine ⟨(y.1, !y.2), (x.1, !x.2), ?_, ?_⟩
  · rw [filter_invRev, hxy]
    rfl
  · intro h
    exact hs (by simpa using h.symm)

lemma NoneOf.invRev {r : Word X} (h : NoneOf κ r) : NoneOf κ (FreeGroup.invRev r) := by
  intro p hp
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

lemma TwoOf.signedWord {r : Word X} (h : TwoOf κ r) (b : Bool) :
    TwoOf κ (BurnsideDehn.signedWord r b) := by
  cases b
  · exact h
  · exact h.invRev

lemma NoneOf.signedWord {r : Word X} (h : NoneOf κ r) (b : Bool) :
    NoneOf κ (BurnsideDehn.signedWord r b) := by
  cases b
  · exact h
  · exact h.invRev

lemma NoneOf.append {r r' : Word X} (h : NoneOf κ r) (h' : NoneOf κ r') : NoneOf κ (r ++ r') := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp
  · exact h' p hp

lemma NoneOf.cons {r : Word X} {a : X × Bool} (ha : κ a.1 = false) (h : NoneOf κ r) :
    NoneOf κ (a :: r) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ha
  · exact h p hp

lemma NoneOf.filter_eq_nil {r : Word X} (h : NoneOf κ r) : r.filter (fun p => κ p.1) = [] :=
  List.filter_eq_nil_iff.mpr fun p hp => by simp [h p hp]

lemma NoneOf.countP_eq_zero {r : Word X} (h : NoneOf κ r) : r.countP (fun p => κ p.1) = 0 :=
  List.countP_eq_zero.mpr fun p hp => by simp [h p hp]

lemma countP_invRev (r : Word X) :
    (FreeGroup.invRev r).countP (fun p => κ p.1) = r.countP (fun p => κ p.1) := by
  simp only [FreeGroup.invRev, List.countP_reverse, List.countP_map]
  rfl

/-- A letter of `r^{±1}` has the generator of a letter of `r`. -/
lemma exists_mem_of_mem_signedWord {r : Word X} {b : Bool} {p : X × Bool}
    (hp : p ∈ BurnsideDehn.signedWord r b) : ∃ p' ∈ r, p'.1 = p.1 := by
  cases b
  · exact ⟨p, hp, rfl⟩
  · simp only [signedWord_true, FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, rfl⟩

end Kinds

/-! ### Splitting a cyclic word at its two letters of a kind -/

section Split

variable {X : Type u} (κ : X → Bool)

/-- The word `C` is a cyclic permutation of `z₁ P₁ z₂ P₂`, where `z₁` and `z₂` are `κ`-letters and
`P₁`, `P₂` contain no `κ`-letters. -/
structure Split (C : Word X) (z₁ : X × Bool) (P₁ : Word X) (z₂ : X × Bool) (P₂ : Word X) :
    Prop where
  rot : C ~r (z₁ :: (P₁ ++ z₂ :: P₂))
  k₁ : κ z₁.1 = true
  k₂ : κ z₂.1 = true
  f₁ : NoneOf κ P₁
  f₂ : NoneOf κ P₂

variable {κ}

lemma decomp_unique {z' z₀' : X × Bool} {P P' P₀ P₀' : Word X} (hP : NoneOf κ P)
    (hP₀ : NoneOf κ P₀) (hz' : κ z'.1 = true) (hz₀' : κ z₀'.1 = true)
    (h : P ++ z' :: P' = P₀ ++ z₀' :: P₀') : P = P₀ ∧ z' = z₀' ∧ P' = P₀' := by
  induction P generalizing P₀ with
  | nil =>
    cases P₀ with
    | nil => simpa using h
    | cons a P₀ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hP₀ a List.mem_cons_self
      rw [← h.1, hz'] at this
      exact absurd this (by simp)
  | cons a P ih =>
    cases P₀ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hP a List.mem_cons_self
      rw [h.1, hz₀'] at this
      exact absurd this (by simp)
    | cons b P₀ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih (fun p hp => hP p (List.mem_cons_of_mem _ hp))
        (fun p hp => hP₀ p (List.mem_cons_of_mem _ hp)) h
      exact ⟨by rw [h1], h2, h3⟩

lemma split_pos {z₁ z₂ : X × Bool} {P₁ P₂ : Word X} (hP₁ : NoneOf κ P₁) (hP₂ : NoneOf κ P₂)
    {t : ℕ} (ht : t < (z₁ :: (P₁ ++ z₂ :: P₂)).length)
    (hk : κ (z₁ :: (P₁ ++ z₂ :: P₂))[t].1 = true) : t = 0 ∨ t = P₁.length + 1 := by
  rcases t with _ | t
  · exact Or.inl rfl
  · right
    rw [List.getElem_cons_succ, List.getElem_append] at hk
    split_ifs at hk with h1
    · rw [hP₁ _ (List.getElem_mem _)] at hk
      exact absurd hk (by simp)
    · rw [List.getElem_cons] at hk
      split_ifs at hk with h2
      · omega
      · rw [hP₂ _ (List.getElem_mem _)] at hk
        exact absurd hk (by simp)

/-- A cyclic permutation of a split word that starts with a `κ`-letter is one of the two
cyclic permutations starting at `z₁` or at `z₂`. -/
theorem Split.cases {C : Word X} {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (h : Split κ C z₁ P₁ z₂ P₂) {m : ℕ} {z z' : X × Bool} {P P' : Word X}
    (hm : C.rotate m = z :: (P ++ z' :: P')) (hz : κ z.1 = true) (hz' : κ z'.1 = true)
    (hP : NoneOf κ P) :
    (z = z₁ ∧ P = P₁ ∧ z' = z₂ ∧ P' = P₂) ∨ (z = z₂ ∧ P = P₂ ∧ z' = z₁ ∧ P' = P₁) := by
  obtain ⟨j, hj⟩ := h.rot.symm
  set C₀ := z₁ :: (P₁ ++ z₂ :: P₂) with hC₀
  have hC : C₀.rotate (j + m) = z :: (P ++ z' :: P') := by
    rw [← List.rotate_rotate, hj, hm]
  have hlen : 0 < C₀.length := by simp [C₀]
  rw [← List.rotate_mod] at hC
  have ht : (j + m) % C₀.length < C₀.length := Nat.mod_lt _ hlen
  have hhead : C₀[(j + m) % C₀.length]? = some z := by
    rw [← List.head?_rotate ht, hC]
    rfl
  have hk : κ C₀[(j + m) % C₀.length].1 = true := by
    rw [List.getElem?_eq_getElem ht, Option.some.injEq] at hhead
    rw [hhead]
    exact hz
  rcases split_pos h.f₁ h.f₂ ht hk with h0 | h1
  · rw [h0, List.rotate_zero] at hC
    simp only [C₀, List.cons.injEq] at hC
    obtain ⟨rfl, hC⟩ := hC
    obtain ⟨e1, e2, e3⟩ := decomp_unique h.f₁ hP h.k₂ hz' hC
    exact Or.inl ⟨rfl, e1.symm, e2.symm, e3.symm⟩
  · rw [h1] at hC
    have e : C₀.rotate (P₁.length + 1) = z₂ :: (P₂ ++ z₁ :: P₁) := by
      simp [C₀]
    rw [e] at hC
    simp only [List.cons.injEq] at hC
    obtain ⟨rfl, hC⟩ := hC
    obtain ⟨e1, e2, e3⟩ := decomp_unique h.f₂ hP h.k₁ hz' hC
    exact Or.inr ⟨rfl, e1.symm, e2.symm, e3.symm⟩

lemma invRev_isRotated {C C' : Word X} (h : C ~r C') :
    FreeGroup.invRev C ~r FreeGroup.invRev C' :=
  (h.map _).reverse

/-- The inverse of a split word is split. -/
theorem Split.invRev {C : Word X} {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (h : Split κ C z₁ P₁ z₂ P₂) :
    Split κ (FreeGroup.invRev C) (z₂.1, !z₂.2) (FreeGroup.invRev P₁) (z₁.1, !z₁.2)
      (FreeGroup.invRev P₂) where
  rot := by
    refine (invRev_isRotated h.rot).trans ⟨(FreeGroup.invRev P₂).length, ?_⟩
    have e : FreeGroup.invRev (z₁ :: (P₁ ++ z₂ :: P₂)) = FreeGroup.invRev P₂ ++
        ((z₂.1, !z₂.2) :: (FreeGroup.invRev P₁ ++ [(z₁.1, !z₁.2)])) := by
      simp [FreeGroup.invRev]
    rw [e, List.rotate_append_length_eq]
    simp
  k₁ := h.k₂
  k₂ := h.k₁
  f₁ := h.f₁.invRev
  f₂ := h.f₂.invRev

end Split

/-! ### Cells with two letters of a kind -/

namespace Diagram

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-- A cell whose relator has exactly two `κ`-letters, of opposite signs, is a band cell for the
set of `κ`-letters. -/
theorem isBandCell_of_twoOf {κ : X → Bool} {c : D.Cell} (h : TwoOf κ (D.relator c)) :
    D.IsBandCell {x | κ x = true} c := by
  have hL := h.signedWord (!D.inverted c)
  rw [← D.cellDarts_label c] at hL
  obtain ⟨x, y, hxy, hs⟩ := hL
  have hnd : (D.cellDarts c).Nodup := (D.cellDarts_isBoundary c).nodup
  have hds : ((D.cellDarts c).filter (fun d => κ (D.label d).1)).map D.label = [x, y] := by
    rw [← hxy, List.filter_map]
    rfl
  obtain ⟨u, l₁, hl₁, hu, hl₁'⟩ := List.map_eq_cons_iff.mp hds
  obtain ⟨v, l₂, hl₂, hv, hl₂'⟩ := List.map_eq_cons_iff.mp hl₁'
  rw [List.map_eq_nil_iff] at hl₂'
  subst hl₂'
  have hnd' : ((D.cellDarts c).filter (fun d => κ (D.label d).1)).Nodup := hnd.filter _
  rw [hl₁, hl₂] at hnd'
  have hum : u ∈ (D.cellDarts c).filter (fun d => κ (D.label d).1) := by
    rw [hl₁]; exact List.mem_cons_self
  have hvm : v ∈ (D.cellDarts c).filter (fun d => κ (D.label d).1) := by
    rw [hl₁, hl₂]; exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [List.mem_filter] at hum hvm
  refine ⟨u, hum.1, v, hvm.1, ?_, hum.2, hvm.2, ?_, ?_⟩
  · intro he
    subst he
    simp at hnd'
  · rw [hu, hv]
    exact hs
  · intro z hz hzZ
    have hzm : z ∈ (D.cellDarts c).filter (fun d => κ (D.label d).1) :=
      List.mem_filter.mpr ⟨hz, hzZ⟩
    rw [hl₁, hl₂] at hzm
    simpa using hzm

/-- A cell whose relator has no `κ`-letters has no `κ`-edges. -/
theorem not_isZDart_of_noneOf {κ : X → Bool} {c : D.Cell} (h : NoneOf κ (D.relator c))
    {x : D.Dart} (hx : x ∈ D.cellDarts c) : ¬ D.IsZDart {x | κ x = true} x := by
  have h' := h.signedWord (!D.inverted c)
  rw [← D.cellDarts_label c] at h'
  intro hz
  have h1 := h' (D.label x) (List.mem_map_of_mem hx)
  change κ (D.label x).1 = true at hz
  rw [h1] at hz
  exact Bool.false_ne_true hz

/-- If every relator has either no `κ`-letters or exactly two, of opposite signs, then every cell
with a `κ`-edge is a band cell: the hypothesis of `exists_innermost`, `exists_maximal` and
`IsMaximal.ends_on_contour`. -/
theorem forall_isBandCell_of {κ : X → Bool} (h : ∀ r ∈ P.rels, TwoOf κ r ∨ NoneOf κ r) :
    ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart {x | κ x = true} x → D.IsBandCell {x | κ x = true} c := by
  intro c x hx hz
  rcases h _ (D.relator_mem c) with h2 | h0
  · exact isBandCell_of_twoOf h2
  · exact absurd hz (not_isZDart_of_noneOf h0 hx)

/-! ### The arcs of a cell -/

lemma rotate_eq_of_head?_eq {α : Type*} {l : List α} (hn : l.Nodup) {k k' : ℕ} {a : α}
    (hk : (l.rotate k).head? = some a) (hk' : (l.rotate k').head? = some a) :
    l.rotate k = l.rotate k' := by
  have hl : 0 < l.length := by
    rcases l with _ | ⟨b, l⟩
    · simp at hk
    · simp
  rw [← List.rotate_mod] at hk hk'
  rw [← List.rotate_mod l k, ← List.rotate_mod l k']
  rw [List.head?_rotate (Nat.mod_lt _ hl)] at hk
  rw [List.head?_rotate (Nat.mod_lt _ hl)] at hk'
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hl)] at hk hk'
  have := hk.trans hk'.symm
  rw [Option.some.injEq, List.Nodup.getElem_inj_iff hn] at this
  rw [this]

/-- The face of a cell, read from `u`, is `u`, the arc from `u` to `v`, `v`, the arc from `v` to
`u`. -/
theorem rotate_idxOf_eq_arc {xs : List D.Dart} (hn : xs.Nodup) {u v : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) :
    xs.rotate (xs.idxOf u) = u :: (arc xs u v ++ v :: arc xs v u) := by
  have hhead : (xs.rotate (xs.idxOf u)).head? = some u := by
    rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hu), List.getElem?_idxOf hu]
  obtain ⟨t, ht⟩ : ∃ t, xs.rotate (xs.idxOf u) = u :: t := by
    cases hr : xs.rotate (xs.idxOf u) with
    | nil => rw [hr] at hhead; simp at hhead
    | cons a t =>
      rw [hr] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨t, by rw [hhead]⟩
  have hnr : (u :: t).Nodup := by rw [← ht]; exact List.nodup_rotate.mpr hn
  have hvt : v ∈ t := by
    have : v ∈ u :: t := by rw [← ht]; exact List.mem_rotate.mpr hv
    rcases List.mem_cons.mp this with h | h
    · exact absurd h.symm huv
    · exact h
  obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hvt
  have hu₁ : u ∉ t₁ := fun h => (List.nodup_cons.mp hnr).1 (List.mem_append_left _ h)
  have hu₂ : u ∉ t₂ := fun h =>
    (List.nodup_cons.mp hnr).1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hnt := (List.nodup_cons.mp hnr).2
  have hv₁ : v ∉ t₁ := fun h => (List.nodup_append.mp hnt).2.2 v h v List.mem_cons_self rfl
  have hv₂ : v ∉ t₂ := (List.nodup_cons.mp (List.nodup_append.mp hnt).2.1).1
  -- the arc from `u` to `v`
  have harc₁ : arc xs u v = t₁ := by
    rw [arc, ht, List.drop_one, List.tail_cons, List.takeWhile_append_of_pos]
    · simp
    · intro a ha
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact hv₁ ha
  -- the rotation starting at `v`
  have hrv : xs.rotate (xs.idxOf v) = v :: (t₂ ++ u :: t₁) := by
    have e1 : (xs.rotate (xs.idxOf u)).rotate (u :: t₁).length = v :: (t₂ ++ u :: t₁) := by
      rw [ht, show u :: (t₁ ++ v :: t₂) = (u :: t₁) ++ (v :: t₂) by simp,
        List.rotate_append_length_eq]
      simp
    rw [List.rotate_rotate] at e1
    rw [← e1]
    apply rotate_eq_of_head?_eq hn (a := v)
    · rw [List.head?_rotate (List.idxOf_lt_length_iff.mpr hv), List.getElem?_idxOf hv]
    · rw [e1]
      rfl
  have harc₂ : arc xs v u = t₂ := by
    rw [arc, hrv, List.drop_one, List.tail_cons, List.takeWhile_append_of_pos]
    · simp
    · intro a ha
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact hu₂ ha
  rw [ht, harc₁, harc₂]

/-- The word of a cell of a band, read from the dart `edge y` by which the band enters it: the
letter of `edge y`, the bottom arc, the letter of `y'`, the top arc. -/
theorem BandStep.label_rotate {Z : Set X} {c : D.Cell} {y y' : D.Dart} (h : D.BandStep Z c y y') :
    ((D.cellDarts c).map D.label).rotate ((D.cellDarts c).idxOf (D.pairing.edge y)) =
      D.label (D.pairing.edge y) :: ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label ++
        D.label y' :: (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label) := by
  rw [← List.map_rotate,
    rotate_idxOf_eq_arc (D.cellDarts_isBoundary c).nodup h.mem h.mem' h.ne]
  simp

/-- If the relator of a cell of a band splits as `z₁ P₁ z₂ P₂` at its two `Z`-letters, then the
bottom and top arcs of the cell are labelled `P₁` and `P₂`, or `P₂` and `P₁`. -/
theorem BandStep.split_cases {κ : X → Bool} {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep {x | κ x = true} c y y') {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (hs : Split κ (signedWord (D.relator c) (!D.inverted c)) z₁ P₁ z₂ P₂) :
    (D.label (D.pairing.edge y) = z₁ ∧
        (arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = P₁ ∧ D.label y' = z₂ ∧
        (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label = P₂) ∨
      (D.label (D.pairing.edge y) = z₂ ∧
        (arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = P₂ ∧ D.label y' = z₁ ∧
        (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label = P₁) := by
  rw [← D.cellDarts_label c] at hs
  refine hs.cases h.label_rotate (isZDart_edge.mpr h.isZ) h.isZ' ?_
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hxm, hxu, hxv⟩ := mem_arc h.mem (D.cellDarts_isBoundary c).nodup hx
  by_contra hk
  have hk' : κ (D.label x).1 = true := by simpa using hk
  rcases h.only x hxm hk' with e | e
  · exact hxu e
  · exact hxv e

/-- The bottom and top arcs of a cell of a band whose relator splits as `z₁ P₁ z₂ P₂` are labelled
`P₁, P₂` or `P₂, P₁` (if the cell is read along its relator), or `P₁⁻¹, P₂⁻¹` or `P₂⁻¹, P₁⁻¹`
(if it is read along the inverse). -/
theorem BandStep.arcs_cases {κ : X → Bool} {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep {x | κ x = true} c y y') {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (hs : Split κ (D.relator c) z₁ P₁ z₂ P₂) :
    ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = P₁ ∧
        (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label = P₂) ∨
      ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = P₂ ∧
        (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label = P₁) ∨
      ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = FreeGroup.invRev P₁ ∧
        (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label = FreeGroup.invRev P₂) ∨
      ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label = FreeGroup.invRev P₂ ∧
        (arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label = FreeGroup.invRev P₁) := by
  cases hb : D.inverted c with
  | true =>
    have hs' : Split κ (signedWord (D.relator c) (!D.inverted c)) z₁ P₁ z₂ P₂ := by
      rw [hb, Bool.not_true, signedWord_false]
      exact hs
    rcases h.split_cases hs' with ⟨-, h1, -, h2⟩ | ⟨-, h1, -, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  | false =>
    have hs' : Split κ (signedWord (D.relator c) (!D.inverted c)) (z₂.1, !z₂.2)
        (FreeGroup.invRev P₁) (z₁.1, !z₁.2) (FreeGroup.invRev P₂) := by
      rw [hb, Bool.not_false, signedWord_true]
      exact hs.invRev
    rcases h.split_cases hs' with ⟨-, h1, -, h2⟩ | ⟨-, h1, -, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

/-- A projection `f` of words that commutes with inversion and takes the same value on `P₁` and
on `P₂⁻¹` takes the same value on the bottom arc of the cell and on the inverse of its top arc. -/
theorem BandStep.proj_arc_eq {κ : X → Bool} {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep {x | κ x = true} c y y') {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (hs : Split κ (D.relator c) z₁ P₁ z₂ P₂) {β : Type*} (f : Word X → List (β × Bool))
    (hf : ∀ W, f (FreeGroup.invRev W) = FreeGroup.invRev (f W))
    (h12 : f P₁ = f (FreeGroup.invRev P₂)) :
    f ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label) =
      f (FreeGroup.invRev ((arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label)) := by
  have h21 : f P₂ = f (FreeGroup.invRev P₁) := by
    rw [hf P₁, h12, hf, FreeGroup.invRev_invRev]
  rcases h.arcs_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact h12
  · exact h21
  · rw [FreeGroup.invRev_invRev, hf, h21, hf]
  · rw [FreeGroup.invRev_invRev, hf, h12, hf]

/-- A projection `f` of words that commutes with inversion and has length `n` on `P₁` and on `P₂`
has length `n` on the bottom and on the top arc of the cell. -/
theorem BandStep.proj_arc_length {κ : X → Bool} {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep {x | κ x = true} c y y') {z₁ z₂ : X × Bool} {P₁ P₂ : Word X}
    (hs : Split κ (D.relator c) z₁ P₁ z₂ P₂) {β : Type*} (f : Word X → List (β × Bool))
    (hf : ∀ W, f (FreeGroup.invRev W) = FreeGroup.invRev (f W)) {n : ℕ}
    (h₁ : (f P₁).length = n) (h₂ : (f P₂).length = n) :
    (f ((arc (D.cellDarts c) (D.pairing.edge y) y').map D.label)).length = n ∧
      (f ((arc (D.cellDarts c) y' (D.pairing.edge y)).map D.label)).length = n := by
  rcases h.arcs_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, hf, FreeGroup.invRev_length, h₁, h₂, and_self]

/-! ### Labels of the sides of a band -/

variable {Z : Set X} {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- The label of the bottom arc of the `i`-th cell of a band (from `e_i` to `e_{i+1}`). -/
def IsBand.botArc (_hB : D.IsBand Z m cell y) (i : Fin m) : Word X :=
  (arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ)).map D.label

/-- The label of the top arc of the `i`-th cell of a band, in the orientation of the cell (from
`e_{i+1}` to `e_i`). -/
def IsBand.topArc (_hB : D.IsBand Z m cell y) (i : Fin m) : Word X :=
  (arc (D.cellDarts (cell i)) (y i.succ) (D.pairing.edge (y i.castSucc))).map D.label

/-- The label of the bottom of a band, read from `e₀` to `e_m`. -/
def IsBand.botLabel (hB : D.IsBand Z m cell y) : Word X := (List.ofFn hB.botArc).flatten

/-- The label of the top of a band, read from `e₀` to `e_m` (each top arc is traversed against
the orientation of its cell). -/
def IsBand.topLabel (hB : D.IsBand Z m cell y) : Word X :=
  (List.ofFn fun i => FreeGroup.invRev (hB.topArc i)).flatten

lemma IsBand.botLabel_eq (hB : D.IsBand Z m cell y) : hB.botLabel = hB.bot.map D.label := by
  simp only [IsBand.botLabel, IsBand.bot, List.map_flatten, List.map_ofFn]
  rfl

/-- The projection of the label of a side of a band is the concatenation of the projections of
its arcs. -/
lemma filterMap_flatten_ofFn {β γ : Type*} (g : β → Option γ) (F : Fin m → List β) :
    (List.ofFn F).flatten.filterMap g = (List.ofFn fun i => (F i).filterMap g).flatten := by
  rw [List.filterMap_flatten, List.map_ofFn]
  rfl

lemma length_flatten_ofFn {β : Type*} (F : Fin m → List β) :
    (List.ofFn F).flatten.length = ∑ i, (F i).length := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

end Diagram

/-! ### Letters of the groups of an S-machine -/

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} (S : SMachine Q Y R)

/-- `q`-letters (state letters). -/
def isQ : S.Gen → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- `θ`-letters. -/
def isT : S.Gen → Bool
  | Sum.inr (Sum.inr _) => true
  | _ => false

/-- `a`-letters (tape letters). -/
def isTape : S.Gen → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

/-- The tape letter `a`. -/
def isLetter [DecidableEq Y] (a : Y) : S.Gen → Bool
  | Sum.inr (Sum.inl b) => decide (b = a)
  | _ => false

/-- The set `Z` of the q-bands: all state letters. -/
def qLetters : Set S.Gen := {x | isQ S x = true}

/-- The set `Z` of the θ-bands: all letters `θ_i`. -/
def tLetters : Set S.Gen := {x | isT S x = true}

/-- The set `Z = {a}` of the a-bands of the letter `a`. -/
def aLetters [DecidableEq Y] (a : Y) : Set S.Gen := {x | isLetter S a x = true}

lemma mem_aLetters [DecidableEq Y] {a : Y} {x : S.Gen} : x ∈ aLetters S a ↔ x = aGen S a := by
  rcases x with q | b | t
  · simp [aLetters, isLetter, aGen]
  · simp [aLetters, isLetter, aGen]
  · simp [aLetters, isLetter, aGen]

/-- The rule of a `θ`-letter. -/
def ruleOf : S.Gen → Option R
  | Sum.inr (Sum.inr t) => some t.1
  | _ => none

/-- The part of a `q`-letter. -/
def partOf : S.Gen → Option (Fin (S.N + 1))
  | Sum.inl q => some (S.part q)
  | _ => none

/-- The positive rule of a `θ`-letter, with the sign of the letter. -/
def thetaOf : S.Gen × Bool → Option (R × Bool)
  | (Sum.inr (Sum.inr t), b) => some (t.1, b)
  | _ => none

/-- The base letter `Q_i^{±1}` of a `q`-letter. -/
def baseOf : S.Gen × Bool → Option (Fin (S.N + 1) × Bool)
  | (Sum.inl q, b) => some (S.part q, b)
  | _ => none

/-- The tape letter `a^{±1}` of an `a`-letter. -/
def tapeOf : S.Gen × Bool → Option (Y × Bool)
  | (Sum.inr (Sum.inl a), b) => some (a, b)
  | _ => none

/-- The projection of a word onto `F(Θ⁺)`, without reduction. -/
def thetaProj (W : Word S.Gen) : List (R × Bool) := W.filterMap (thetaOf S)

/-- The base of a word: its projection onto the parts `Q_0, …, Q_N`, without reduction. -/
def baseProj (W : Word S.Gen) : List (Fin (S.N + 1) × Bool) := W.filterMap (baseOf S)

/-- The tape word of a word: its projection onto the tape alphabet, without reduction. -/
def tape (W : Word S.Gen) : List (Y × Bool) := W.filterMap (tapeOf S)

lemma length_thetaProj (W : Word S.Gen) :
    (thetaProj S W).length = W.countP (fun p => isT S p.1) := by
  rw [thetaProj, List.length_filterMap_eq_countP]
  congr 1
  funext p
  rcases p with ⟨q | a | t, b⟩ <;> rfl

lemma length_baseProj (W : Word S.Gen) :
    (baseProj S W).length = W.countP (fun p => isQ S p.1) := by
  rw [baseProj, List.length_filterMap_eq_countP]
  congr 1
  funext p
  rcases p with ⟨q | a | t, b⟩ <;> rfl

lemma thetaProj_invRev (W : Word S.Gen) :
    thetaProj S (FreeGroup.invRev W) = FreeGroup.invRev (thetaProj S W) := by
  simp only [thetaProj, FreeGroup.invRev, List.filterMap_reverse, List.filterMap_map,
    List.map_filterMap]
  congr 2
  funext p
  rcases p with ⟨q | a | t, b⟩ <;> rfl

lemma baseProj_invRev (W : Word S.Gen) :
    baseProj S (FreeGroup.invRev W) = FreeGroup.invRev (baseProj S W) := by
  simp only [baseProj, FreeGroup.invRev, List.filterMap_reverse, List.filterMap_map,
    List.map_filterMap]
  congr 2
  funext p
  rcases p with ⟨q | a | t, b⟩ <;> rfl

lemma tape_invRev (W : Word S.Gen) :
    tape S (FreeGroup.invRev W) = FreeGroup.invRev (tape S W) := by
  simp only [tape, FreeGroup.invRev, List.filterMap_reverse, List.filterMap_map,
    List.map_filterMap]
  congr 2
  funext p
  rcases p with ⟨q | a | t, b⟩ <;> rfl

lemma filterMap_thetaOf_aWordOf (L : List (Y × Bool)) :
    (aWordOf S L).filterMap (thetaOf S) = [] := by
  simp only [aWordOf, List.filterMap_map, List.filterMap_eq_nil_iff]
  intro _ _
  rfl

lemma filterMap_baseOf_aWordOf (L : List (Y × Bool)) :
    (aWordOf S L).filterMap (baseOf S) = [] := by
  simp only [aWordOf, List.filterMap_map, List.filterMap_eq_nil_iff]
  intro _ _
  rfl

/-! ### The letters of the relators -/

section Relators

variable [DecidableEq Y]

omit [DecidableEq Y] in
lemma noneOf_aWordOf_t (L : List (Y × Bool)) : NoneOf (isT S) (aWordOf S L) := by
  intro p hp
  obtain ⟨a, ha⟩ := mem_aWordOf S hp
  rw [ha]
  rfl

omit [DecidableEq Y] in
lemma noneOf_aWordOf_q (L : List (Y × Bool)) : NoneOf (isQ S) (aWordOf S L) := by
  intro p hp
  obtain ⟨a, ha⟩ := mem_aWordOf S hp
  rw [ha]
  rfl

lemma noneOf_aWord_t (x : FreeGroup Y) : NoneOf (isT S) (aWord S x) := noneOf_aWordOf_t S _

lemma noneOf_aWord_q (x : FreeGroup Y) : NoneOf (isQ S) (aWord S x) := noneOf_aWordOf_q S _

/-- A `(θ, q)`-relator has exactly two `θ`-letters, `θ_{i+1}` and `θ_i⁻¹`. -/
theorem thetaQWord_twoOf_t (r : R) (i : Fin (S.N + 1)) : TwoOf (isT S) (thetaQWord S r i) := by
  refine ⟨tLetter S r (i + 1) true, tLetter S r i false, ?_, by simp [tLetter]⟩
  simp only [thetaQWord, List.filter_cons, List.filter_append, (noneOf_aWord_t S _).filter_eq_nil]
  simp [qLetter, tLetter, isT]

/-- A `(θ, q)`-relator has exactly two `q`-letters, `q_i` and `q_i'⁻¹`. -/
theorem thetaQWord_twoOf_q (r : R) (i : Fin (S.N + 1)) : TwoOf (isQ S) (thetaQWord S r i) := by
  refine ⟨qLetter S ((S.rule r).src i) true, qLetter S ((S.rule r).tgt i) false, ?_,
    by simp [qLetter]⟩
  simp only [thetaQWord, List.filter_cons, List.filter_append, (noneOf_aWord_q S _).filter_eq_nil]
  simp [qLetter, tLetter, isQ]

omit [DecidableEq Y] in
/-- A `(θ, a)`-relator has exactly two `θ`-letters, `θ_i` and `θ_i⁻¹`. -/
theorem thetaAWord_twoOf_t (r : R) (i : Fin (S.N + 1)) (a : Y) :
    TwoOf (isT S) (thetaAWord S r i a) :=
  ⟨tLetter S r i true, tLetter S r i false, by simp [thetaAWord, tLetter, aLetter, isT],
    by simp [tLetter]⟩

omit [DecidableEq Y] in
/-- A `(θ, a)`-relator has no `q`-letters. -/
theorem thetaAWord_noneOf_q (r : R) (i : Fin (S.N + 1)) (a : Y) :
    NoneOf (isQ S) (thetaAWord S r i a) := by
  simp [NoneOf, thetaAWord, tLetter, aLetter, isQ]

/-- A `(θ, a)`-relator `θ_i a θ_i⁻¹ a⁻¹` has exactly two letters `a`, `a` and `a⁻¹`. -/
theorem thetaAWord_twoOf_a (r : R) (i : Fin (S.N + 1)) (a : Y) :
    TwoOf (isLetter S a) (thetaAWord S r i a) :=
  ⟨aLetter S a true, aLetter S a false, by simp [thetaAWord, tLetter, aLetter, isLetter],
    by simp [aLetter]⟩

/-- A `(θ, a)`-relator `θ_i a θ_i⁻¹ a⁻¹` has no letter `b ≠ a`. -/
theorem thetaAWord_noneOf_a (r : R) (i : Fin (S.N + 1)) {a b : Y} (hab : a ≠ b) :
    NoneOf (isLetter S b) (thetaAWord S r i a) := by
  simp [NoneOf, thetaAWord, tLetter, aLetter, isLetter, hab]

/-- An `a`-relator has no `θ`-letters. -/
theorem omegaWord_noneOf_t (x : FreeGroup Y) : NoneOf (isT S) (omegaWord S x) :=
  noneOf_aWordOf_t S _

/-- An `a`-relator has no `q`-letters. -/
theorem omegaWord_noneOf_q (x : FreeGroup Y) : NoneOf (isQ S) (omegaWord S x) :=
  noneOf_aWordOf_q S _

omit [DecidableEq Y] in
/-- The hub has no `θ`-letters. -/
theorem hubWord_noneOf_t (S : RecSMachine Q Y R) : NoneOf (isT S.toSMachine) (hubWord S) := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  rfl

/-- Every relator of `M(S)` has exactly two `θ`-letters, of opposite signs. -/
theorem mRels_twoOf_t {r : Word S.Gen} (hr : r ∈ mRels S) : TwoOf (isT S) r := by
  rcases hr with ⟨⟨r, i⟩, rfl⟩ | ⟨r, i, a, -, rfl⟩
  · exact thetaQWord_twoOf_t S r i
  · exact thetaAWord_twoOf_t S r i a

/-- Every relator of `M(S)` has no `q`-letters or exactly two, of opposite signs. -/
theorem mRels_q {r : Word S.Gen} (hr : r ∈ mRels S) : TwoOf (isQ S) r ∨ NoneOf (isQ S) r := by
  rcases hr with ⟨⟨r, i⟩, rfl⟩ | ⟨r, i, a, -, rfl⟩
  · exact Or.inl (thetaQWord_twoOf_q S r i)
  · exact Or.inr (thetaAWord_noneOf_q S r i a)

/-- Every relator of `M_Ω(S)` has no `θ`-letters or exactly two, of opposite signs. -/
theorem mΩRels_t {Ω : Set (FreeGroup Y)} {r : Word S.Gen} (hr : r ∈ mΩRels S Ω) :
    TwoOf (isT S) r ∨ NoneOf (isT S) r := by
  rcases hr with hr | ⟨x, -, rfl⟩
  · exact Or.inl (mRels_twoOf_t S hr)
  · exact Or.inr (omegaWord_noneOf_t S x)

/-- Every relator of `M_Ω(S)` has no `q`-letters or exactly two, of opposite signs. -/
theorem mΩRels_q {Ω : Set (FreeGroup Y)} {r : Word S.Gen} (hr : r ∈ mΩRels S Ω) :
    TwoOf (isQ S) r ∨ NoneOf (isQ S) r := by
  rcases hr with hr | ⟨x, -, rfl⟩
  · exact mRels_q S hr
  · exact Or.inr (omegaWord_noneOf_q S x)

/-- Every relator of `G_Ω(S)` has no `θ`-letters or exactly two, of opposite signs. -/
theorem gΩRels_t (S : RecSMachine Q Y R) {Ω : Set (FreeGroup Y)} {r : Word S.Gen}
    (hr : r ∈ gΩRels S Ω) : TwoOf (isT S.toSMachine) r ∨ NoneOf (isT S.toSMachine) r := by
  rcases hr with hr | rfl
  · exact mΩRels_t _ hr
  · exact Or.inr (hubWord_noneOf_t S)

/-- Every relator of `G(S)` has no `θ`-letters or exactly two, of opposite signs. -/
theorem gRels_t (S : RecSMachine Q Y R) {r : Word S.Gen} (hr : r ∈ gRels S) :
    TwoOf (isT S.toSMachine) r ∨ NoneOf (isT S.toSMachine) r := by
  rcases hr with hr | rfl
  · exact Or.inl (mRels_twoOf_t _ hr)
  · exact Or.inr (hubWord_noneOf_t S)

/-! #### The splits of the relators -/

/-- The `(θ, q)`-relator split at its `θ`-letters:
`θ_{i+1} (α_{i+1,θ}⁻¹ q_i'⁻¹ ω_{i,θ}⁻¹) θ_i⁻¹ (q_i)`. -/
theorem split_thetaQWord_t (r : R) (i : Fin (S.N + 1)) :
    Split (isT S) (thetaQWord S r i) (tLetter S r (i + 1) true)
      (aWord S ((S.rule r).α (i + 1))⁻¹ ++ qLetter S ((S.rule r).tgt i) false ::
        aWord S ((S.rule r).ω i)⁻¹)
      (tLetter S r i false) [qLetter S ((S.rule r).src i) true] where
  rot := ⟨1, by simp [thetaQWord]⟩
  k₁ := rfl
  k₂ := rfl
  f₁ := (noneOf_aWord_t S _).append ((noneOf_aWord_t S _).cons rfl)
  f₂ := (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl)

/-- The `(θ, q)`-relator split at its `q`-letters:
`q_i (θ_{i+1} α_{i+1,θ}⁻¹) q_i'⁻¹ (ω_{i,θ}⁻¹ θ_i⁻¹)`. -/
theorem split_thetaQWord_q (r : R) (i : Fin (S.N + 1)) :
    Split (isQ S) (thetaQWord S r i) (qLetter S ((S.rule r).src i) true)
      (tLetter S r (i + 1) true :: aWord S ((S.rule r).α (i + 1))⁻¹)
      (qLetter S ((S.rule r).tgt i) false)
      (aWord S ((S.rule r).ω i)⁻¹ ++ [tLetter S r i false]) where
  rot := ⟨0, by simp [thetaQWord]⟩
  k₁ := rfl
  k₂ := rfl
  f₁ := (noneOf_aWord_q S _).cons rfl
  f₂ := (noneOf_aWord_q S _).append (fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; rfl)

omit [DecidableEq Y] in
/-- The `(θ, a)`-relator split at its `θ`-letters: `θ_i (a) θ_i⁻¹ (a⁻¹)`. -/
theorem split_thetaAWord_t (r : R) (i : Fin (S.N + 1)) (a : Y) :
    Split (isT S) (thetaAWord S r i a) (tLetter S r i true) [aLetter S a true]
      (tLetter S r i false) [aLetter S a false] where
  rot := ⟨0, rfl⟩
  k₁ := rfl
  k₂ := rfl
  f₁ := fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl
  f₂ := fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl

/-- The `(θ, a)`-relator split at its letters `a`: `a (θ_i⁻¹) a⁻¹ (θ_i)`. -/
theorem split_thetaAWord_a (r : R) (i : Fin (S.N + 1)) (a : Y) :
    Split (isLetter S a) (thetaAWord S r i a) (aLetter S a true) [tLetter S r i false]
      (aLetter S a false) [tLetter S r i true] where
  rot := ⟨1, rfl⟩
  k₁ := by simp [aLetter, isLetter]
  k₂ := by simp [aLetter, isLetter]
  f₁ := fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl
  f₂ := fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl

end Relators

/-! ### Cells of diagrams over `M(S)` and `M_Ω(S)` -/

section Cells

variable {S} [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen} {w : Word S.Gen}
  (D : Diagram P w)

/-- A `(θ, q)`-cell. -/
def IsTQCell (c : D.Cell) : Prop := ∃ r i, D.relator c = thetaQWord S r i

/-- A `(θ, a)`-cell. -/
def IsTACell (c : D.Cell) : Prop :=
  ∃ r i a, a ∈ (S.rule r).dom ∩ S.Ys i ∧ D.relator c = thetaAWord S r i a

/-- An `a`-cell (a cell of an `a`-relator). -/
def IsACell (c : D.Cell) : Prop := ∃ x ∈ Ω, D.relator c = omegaWord S x

variable {D}

/-- In a diagram over a presentation whose relators are those of `M_Ω(S)` (e.g. `M(S)` or
`M_Ω(S)`), every cell is a `(θ, q)`-cell, a `(θ, a)`-cell or an `a`-cell. -/
theorem cell_cases (hP : P.rels ⊆ mΩRels S Ω) (c : D.Cell) :
    IsTQCell D c ∨ IsTACell D c ∨ IsACell (Ω := Ω) D c := by
  rcases hP (D.relator_mem c) with (⟨⟨r, i⟩, h⟩ | ⟨r, i, a, ha, h⟩) | ⟨x, hx, h⟩
  · exact Or.inl ⟨r, i, h.symm⟩
  · exact Or.inr (Or.inl ⟨r, i, a, ha, h⟩)
  · exact Or.inr (Or.inr ⟨x, hx, h.symm⟩)

lemma mRels_subset (Ω : Set (FreeGroup Y)) : (mPres S).rels ⊆ mΩRels S Ω :=
  Set.subset_union_left

lemma mΩRels_subset (Ω : Set (FreeGroup Y)) : (mΩPres S Ω).rels ⊆ mΩRels S Ω := le_rfl

/-- Every cell with a `θ`-edge is a band cell for `θ`-letters, over `M(S)`, `M_Ω(S)`. -/
theorem forall_isBandCell_t (hP : P.rels ⊆ mΩRels S Ω) :
    ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart (tLetters S) x → D.IsBandCell (tLetters S) c :=
  forall_isBandCell_of fun _ hr => mΩRels_t S (hP hr)

/-- Every cell with a `q`-edge is a band cell for `q`-letters, over `M(S)`, `M_Ω(S)`. -/
theorem forall_isBandCell_q (hP : P.rels ⊆ mΩRels S Ω) :
    ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart (qLetters S) x → D.IsBandCell (qLetters S) c :=
  forall_isBandCell_of fun _ hr => mΩRels_q S (hP hr)

/-- Every cell with a `θ`-edge is a band cell for `θ`-letters, over `G_Ω(S)`. -/
theorem forall_isBandCell_t_gΩ {S : RecSMachine Q Y R} {P : Presentation S.Gen}
    {w : Word S.Gen} {D : Diagram P w} (hP : P.rels ⊆ gΩRels S Ω) :
    ∀ c, ∀ x ∈ D.cellDarts c, D.IsZDart (tLetters S.toSMachine) x →
      D.IsBandCell (tLetters S.toSMachine) c :=
  forall_isBandCell_of fun _ hr => gΩRels_t S (hP hr)

/-- Every cell of a diagram over `M(S)` is a band cell for `θ`-letters. -/
theorem isBandCell_t_of_mPres {D : Diagram (mPres S) w} (c : D.Cell) :
    D.IsBandCell (tLetters S) c :=
  isBandCell_of_twoOf (mRels_twoOf_t S (D.relator_mem c))

/-- A cell with a `q`-edge is a `(θ, q)`-cell. -/
theorem isTQCell_of_isZDart_q (hP : P.rels ⊆ mΩRels S Ω) {c : D.Cell} {x : D.Dart}
    (hx : x ∈ D.cellDarts c) (hq : D.IsZDart (qLetters S) x) : IsTQCell D c := by
  rcases cell_cases hP c with h | ⟨r, i, a, -, h⟩ | ⟨z, -, h⟩
  · exact h
  · exact absurd hq (not_isZDart_of_noneOf (h ▸ thetaAWord_noneOf_q S r i a) hx)
  · exact absurd hq (not_isZDart_of_noneOf (h ▸ omegaWord_noneOf_q S z) hx)

/-- A cell with a `θ`-edge is a `(θ, q)`-cell or a `(θ, a)`-cell. -/
theorem isTQCell_or_isTACell_of_isZDart_t (hP : P.rels ⊆ mΩRels S Ω) {c : D.Cell} {x : D.Dart}
    (hx : x ∈ D.cellDarts c) (ht : D.IsZDart (tLetters S) x) : IsTQCell D c ∨ IsTACell D c := by
  rcases cell_cases hP c with h | h | ⟨z, -, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ht (not_isZDart_of_noneOf (h ▸ omegaWord_noneOf_t S z) hx)

/-! #### Bands of the three kinds -/

variable (D)

/-- A q-band of length `m` (W25 §7.2): a `Z`-band for the set `Z` of state letters. -/
abbrev IsQBand (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsBand (qLetters S) m cell y

/-- A θ-band of length `m` (W25 §7.2): a `Z`-band for the set `Z` of all letters `θ_i`. -/
abbrev IsTBand (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsBand (tLetters S) m cell y

/-- An a-band of length `m` for the tape letter `a` (W25 §7.2): a `{a}`-band all of whose cells are
`(θ, a)`-cells. -/
def IsABand (a : Y) (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsBand (aLetters S a) m cell y ∧ ∀ i, IsTACell D (cell i)

/-- A q-annulus. -/
abbrev IsQAnnulus (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsAnnulus (qLetters S) m cell y

/-- A θ-annulus. -/
abbrev IsTAnnulus (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsAnnulus (tLetters S) m cell y

/-- An a-annulus: an `{a}`-annulus of `(θ, a)`-cells. -/
def IsAAnnulus (a : Y) (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : Prop :=
  D.IsAnnulus (aLetters S a) m cell y ∧ ∀ i, IsTACell D (cell i)

variable {D}

omit [DecidableEq Y] in
/-- The generators of the letters of a cell are those of its relator. -/
lemma exists_mem_relator {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    ∃ p ∈ D.relator c, p.1 = (D.label x).1 := by
  have h : D.label x ∈ signedWord (D.relator c) (!D.inverted c) := by
    rw [← D.cellDarts_label c]
    exact List.mem_map_of_mem hx
  exact exists_mem_of_mem_signedWord h

/-- The two `θ`-letters of a cell belong to the same rule. -/
lemma ruleOf_eq_of_mem (hP : P.rels ⊆ mΩRels S Ω) {c : D.Cell} {x x' : D.Dart}
    (hx : x ∈ D.cellDarts c) (hx' : x' ∈ D.cellDarts c) (ht : D.IsZDart (tLetters S) x)
    (ht' : D.IsZDart (tLetters S) x') :
    ruleOf S (D.label x).1 = ruleOf S (D.label x').1 := by
  obtain ⟨p, hp, hpx⟩ := exists_mem_relator hx
  obtain ⟨p', hp', hpx'⟩ := exists_mem_relator hx'
  change isT S (D.label x).1 = true at ht
  change isT S (D.label x').1 = true at ht'
  rw [← hpx] at ht ⊢
  rw [← hpx'] at ht' ⊢
  rcases isTQCell_or_isTACell_of_isZDart_t hP hx (by exact (show isT S (D.label x).1 = true
    by rw [← hpx]; exact ht)) with ⟨r, i, h⟩ | ⟨r, i, a, -, h⟩
  · rw [h] at hp hp'
    have key : ∀ q ∈ thetaQWord S r i, isT S q.1 = true → ruleOf S q.1 = some r := by
      intro q hq hqt
      simp only [thetaQWord, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | hq | rfl | hq | rfl
      · simp [qLetter, isT] at hqt
      · rfl
      · exact absurd hqt (by rw [noneOf_aWord_t S _ q hq]; simp)
      · simp [qLetter, isT] at hqt
      · exact absurd hqt (by rw [noneOf_aWord_t S _ q hq]; simp)
      · rfl
    rw [key p hp ht, key p' hp' ht']
  · rw [h] at hp hp'
    have key : ∀ q ∈ thetaAWord S r i a, isT S q.1 = true → ruleOf S q.1 = some r := by
      intro q hq hqt
      simp only [thetaAWord, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rfl
      · simp [aLetter, isT] at hqt
      · rfl
      · simp [aLetter, isT] at hqt
    rw [key p hp ht, key p' hp' ht']

/-- The two `q`-letters of a cell lie in the same part. -/
lemma partOf_eq_of_mem (hP : P.rels ⊆ mΩRels S Ω) {c : D.Cell} {x x' : D.Dart}
    (hx : x ∈ D.cellDarts c) (hx' : x' ∈ D.cellDarts c) (hq : D.IsZDart (qLetters S) x)
    (hq' : D.IsZDart (qLetters S) x') :
    partOf S (D.label x).1 = partOf S (D.label x').1 := by
  obtain ⟨p, hp, hpx⟩ := exists_mem_relator hx
  obtain ⟨p', hp', hpx'⟩ := exists_mem_relator hx'
  obtain ⟨r, i, h⟩ := isTQCell_of_isZDart_q hP hx hq
  change isQ S (D.label x).1 = true at hq
  change isQ S (D.label x').1 = true at hq'
  rw [← hpx] at hq ⊢
  rw [← hpx'] at hq' ⊢
  rw [h] at hp hp'
  have key : ∀ q ∈ thetaQWord S r i, isQ S q.1 = true → partOf S q.1 = some i := by
    intro q hq hqq
    simp only [thetaQWord, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | hq | rfl | hq | rfl
    · simp [qLetter, partOf, (S.rule r).part_src]
    · simp [tLetter, isQ] at hqq
    · exact absurd hqq (by rw [noneOf_aWord_q S _ q hq]; simp)
    · simp [qLetter, partOf, (S.rule r).part_tgt]
    · exact absurd hqq (by rw [noneOf_aWord_q S _ q hq]; simp)
    · simp [tLetter, isQ] at hqq
  rw [key p hp hq, key p' hp' hq']

variable {m : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}

/-- All the `θ`-edges of a θ-band belong to the same positive rule (W25 §7.2). -/
theorem IsTBand.rule_eq (hP : P.rels ⊆ mΩRels S Ω) (hB : IsTBand D m cell y) (i : Fin (m + 1)) :
    ruleOf S (D.label (y i)).1 = ruleOf S (D.label (y 0)).1 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have hs := hB.step i
    have h := ruleOf_eq_of_mem hP hs.mem' hs.mem hs.isZ' (isZDart_edge.mpr hs.isZ)
    rw [h, D.paired]
    rfl

/-- All the `q`-edges of a q-band lie in the same part `Q_i` (W25 §7.2). -/
theorem IsQBand.part_eq (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y) (i : Fin (m + 1)) :
    partOf S (D.label (y i)).1 = partOf S (D.label (y 0)).1 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have hs := hB.step i
    have h := partOf_eq_of_mem hP hs.mem' hs.mem hs.isZ' (isZDart_edge.mpr hs.isZ)
    rw [h, D.paired]
    rfl

/-- The `a`-edges of an a-band are labelled identically (W25 §7.2). -/
theorem IsABand.label_eq {a : Y} (hB : IsABand D a m cell y) (i : Fin (m + 1)) :
    D.label (y i) = D.label (y 0) := by
  have h1 : (D.label (y i)).1 = aGen S a := (mem_aLetters S).mp (hB.1.isZ i)
  have h0 : (D.label (y 0)).1 = aGen S a := (mem_aLetters S).mp (hB.1.isZ 0)
  exact Prod.ext (h1.trans h0.symm) (hB.1.sign_eq i)


/-! #### Labels of q-bands and θ-bands -/

/-- The history of a q-band (W25 §7.2, W20 §6.2): the `θ`-letters of its bottom, read from `e₀`
to `e_m`, as letters of `F(Θ⁺)`. -/
def qHistory (hB : IsQBand D m cell y) : List (R × Bool) := thetaProj S hB.botLabel

/-- The base of a θ-band: the `q`-letters of its bottom, read from `e₀` to `e_m`, as letters
`Q_i^{±1}`. -/
def tBase (hB : IsTBand D m cell y) : List (Fin (S.N + 1) × Bool) := baseProj S hB.botLabel

omit [DecidableEq Y] in
lemma botLabel_filterMap {β : Type*} (g : S.Gen × Bool → Option β) {Z : Set S.Gen}
    (hB : D.IsBand Z m cell y) :
    hB.botLabel.filterMap g = (List.ofFn fun i => (hB.botArc i).filterMap g).flatten :=
  filterMap_flatten_ofFn g _

omit [DecidableEq Y] in
lemma topLabel_filterMap {β : Type*} (g : S.Gen × Bool → Option β) {Z : Set S.Gen}
    (hB : D.IsBand Z m cell y) :
    hB.topLabel.filterMap g =
      (List.ofFn fun i => (FreeGroup.invRev (hB.topArc i)).filterMap g).flatten :=
  filterMap_flatten_ofFn g _

/-- The relator of a cell of a q-band, split at its `q`-letters. -/
lemma IsQBand.exists_split (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y) (i : Fin m) :
    ∃ r j, Split (isQ S) (D.relator (cell i)) (qLetter S ((S.rule r).src j) true)
      (tLetter S r (j + 1) true :: aWord S ((S.rule r).α (j + 1))⁻¹)
      (qLetter S ((S.rule r).tgt j) false)
      (aWord S ((S.rule r).ω j)⁻¹ ++ [tLetter S r j false]) := by
  obtain ⟨r, j, hr⟩ := isTQCell_of_isZDart_q hP (hB.step i).mem' (hB.step i).isZ'
  refine ⟨r, j, ?_⟩
  rw [hr]
  exact split_thetaQWord_q S r j

lemma thetaProj_split_q₁ (r : R) (j : Fin (S.N + 1)) :
    thetaProj S (tLetter S r (j + 1) true :: aWord S ((S.rule r).α (j + 1))⁻¹) = [(r, true)] := by
  simp [thetaProj, thetaOf, tLetter, aWord, filterMap_thetaOf_aWordOf]

lemma thetaProj_split_q₂ (r : R) (j : Fin (S.N + 1)) :
    thetaProj S (aWord S ((S.rule r).ω j)⁻¹ ++ [tLetter S r j false]) = [(r, false)] := by
  simp [thetaProj, thetaOf, tLetter, aWord, filterMap_thetaOf_aWordOf]

/-- Every cell of a q-band has exactly one `θ`-letter on its bottom and one on its top. -/
theorem IsQBand.thetaProj_arc_length (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y)
    (i : Fin m) :
    (thetaProj S (hB.botArc i)).length = 1 ∧ (thetaProj S (hB.topArc i)).length = 1 := by
  obtain ⟨r, j, hs⟩ := hB.exists_split hP i
  exact (hB.step i : D.BandStep {x | isQ S x = true} _ _ _).proj_arc_length hs (thetaProj S)
    (thetaProj_invRev S) (by rw [thetaProj_split_q₁]; rfl) (by rw [thetaProj_split_q₂]; rfl)

/-- The bottom and the top of a cell of a q-band carry the same `θ`-letter (read from `e_i` to
`e_{i+1}` on both sides). -/
theorem IsQBand.thetaProj_arc_eq (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y)
    (i : Fin m) :
    thetaProj S (hB.botArc i) = thetaProj S (FreeGroup.invRev (hB.topArc i)) := by
  obtain ⟨r, j, hs⟩ := hB.exists_split hP i
  refine (hB.step i : D.BandStep {x | isQ S x = true} _ _ _).proj_arc_eq hs (thetaProj S)
    (thetaProj_invRev S) ?_
  rw [thetaProj_invRev, thetaProj_split_q₁, thetaProj_split_q₂]
  rfl

/-- The history of a q-band has one letter for each cell (W25 §7.2). -/
theorem qHistory_length (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y) :
    (qHistory hB).length = m := by
  rw [qHistory, thetaProj, botLabel_filterMap, length_flatten_ofFn]
  have h : ∀ i, ((hB.botArc i).filterMap (thetaOf S)).length = 1 := fun i =>
    (hB.thetaProj_arc_length hP i).1
  simp [h]

/-- The history of a q-band can be read on either side of it (W25 §7.2). -/
theorem qHistory_eq_top (hP : P.rels ⊆ mΩRels S Ω) (hB : IsQBand D m cell y) :
    qHistory hB = thetaProj S hB.topLabel := by
  rw [qHistory, thetaProj, thetaProj, botLabel_filterMap, topLabel_filterMap]
  congr 1
  congr 1
  funext i
  exact hB.thetaProj_arc_eq hP i

lemma baseProj_split_t₁ (r : R) (j : Fin (S.N + 1)) :
    baseProj S (aWord S ((S.rule r).α (j + 1))⁻¹ ++ qLetter S ((S.rule r).tgt j) false ::
      aWord S ((S.rule r).ω j)⁻¹) = [(j, false)] := by
  simp [baseProj, baseOf, qLetter, aWord, filterMap_baseOf_aWordOf, (S.rule r).part_tgt]

omit [DecidableEq Y] in
lemma baseProj_split_t₂ (r : R) (j : Fin (S.N + 1)) :
    baseProj S [qLetter S ((S.rule r).src j) true] = [(j, true)] := by
  simp [baseProj, baseOf, qLetter, (S.rule r).part_src]

omit [DecidableEq Y] in
lemma baseProj_split_a (a : Y) (b : Bool) :
    baseProj S [aLetter S a b] = [] := rfl

lemma isTQCell_or_isTACell_of_isTBand (hP : P.rels ⊆ mΩRels S Ω) (hB : IsTBand D m cell y)
    (i : Fin m) : IsTQCell D (cell i) ∨ IsTACell D (cell i) :=
  isTQCell_or_isTACell_of_isZDart_t hP (hB.step i).mem' (hB.step i).isZ'

open scoped Classical in
/-- The bottom and the top of a cell of a θ-band carry the same `q`-letters: one if it is a
`(θ, q)`-cell, none if it is a `(θ, a)`-cell. -/
theorem IsTBand.baseProj_arc (hP : P.rels ⊆ mΩRels S Ω) (hB : IsTBand D m cell y) (i : Fin m) :
    baseProj S (hB.botArc i) = baseProj S (FreeGroup.invRev (hB.topArc i)) ∧
      (baseProj S (hB.botArc i)).length = if IsTQCell D (cell i) then 1 else 0 := by
  have hs' := (hB.step i : D.BandStep {x | isT S x = true} _ _ _)
  by_cases hq : IsTQCell D (cell i)
  · obtain ⟨r, j, hr⟩ := hq
    have hs := split_thetaQWord_t S r j
    rw [← hr] at hs
    refine ⟨hs'.proj_arc_eq hs (baseProj S) (baseProj_invRev S) ?_, ?_⟩
    · rw [baseProj_invRev, baseProj_split_t₁, baseProj_split_t₂]
      rfl
    · simp only [show IsTQCell D (cell i) from ⟨r, j, hr⟩, ↓reduceIte]
      exact (hs'.proj_arc_length hs (baseProj S) (baseProj_invRev S)
        (by rw [baseProj_split_t₁]; rfl) (by rw [baseProj_split_t₂]; rfl)).1
  · obtain ⟨r, j, a, -, hr⟩ := (isTQCell_or_isTACell_of_isTBand hP hB i).resolve_left hq
    have hs := split_thetaAWord_t S r j a
    rw [← hr] at hs
    refine ⟨hs'.proj_arc_eq hs (baseProj S) (baseProj_invRev S) rfl, ?_⟩
    simp only [hq, ↓reduceIte]
    exact (hs'.proj_arc_length hs (baseProj S) (baseProj_invRev S) rfl rfl).1

open scoped Classical in
/-- The base of a θ-band has one letter for each `(θ, q)`-cell. -/
theorem tBase_length (hP : P.rels ⊆ mΩRels S Ω) (hB : IsTBand D m cell y) :
    (tBase hB).length = (Finset.univ.filter fun i => IsTQCell D (cell i)).card := by
  rw [tBase, baseProj, botLabel_filterMap, length_flatten_ofFn, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hB.baseProj_arc hP i).2

/-- The base of a θ-band can be read on either side of it. -/
theorem tBase_eq_top (hP : P.rels ⊆ mΩRels S Ω) (hB : IsTBand D m cell y) :
    tBase hB = baseProj S hB.topLabel := by
  rw [tBase, baseProj, baseProj, botLabel_filterMap, topLabel_filterMap]
  congr 1
  congr 1
  funext i
  exact (hB.baseProj_arc hP i).1

omit [DecidableEq Y] in
/-- Across a `(θ, a)`-cell of a θ-band the tape word does not change: its bottom and top both
carry the same letter `a^{±1}`. -/
theorem IsTBand.tape_arc_eq (hB : IsTBand D m cell y) {i : Fin m} (hi : IsTACell D (cell i)) :
    tape S (hB.botArc i) = tape S (FreeGroup.invRev (hB.topArc i)) := by
  obtain ⟨r, j, a, -, hr⟩ := hi
  have hs := split_thetaAWord_t S r j a
  rw [← hr] at hs
  exact (hB.step i : D.BandStep {x | isT S x = true} _ _ _).proj_arc_eq hs (tape S)
    (tape_invRev S) rfl
end Cells

end SDiagram

end BurnsideDehn
