/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrEmb

/-!
# Strips of cells

A strip is a row of distinct cells `Π₀, …, Π_m`, where `Πᵢ` and `Πᵢ₊₁` share the edge between
the right dart `rt i` of `Πᵢ` and the left dart `lt (i + 1)` of `Πᵢ₊₁`. Each cell is described by
a `CellSpec`: the letters of its left and right darts, the labels of its two sides (`B` from the
left dart to the right dart, `T` from the right dart back to the left dart, read backwards), its
relator and its orientation. This is the shape of a band (W20 §6.2), built here cell by cell.

## Main results

* `Diagram.exists_specCell`: a diagram with one cell of given data.
* `Diagram.exists_strip`: a diagram that is a strip of cells of given data, glued left to right;
  its contour is `lt₀⁻¹`-letter, the top, the letter of the last right dart, the bottom backwards
  (`stripRim`).
* `Diagram.IsStrip.isBand`: if the left and right darts carry letters of `Z^{±1}` and the sides do
  not, a strip is a `Z`-band, and its bottom and top labels are the concatenations of the `B` and
  `T` of its cells.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch

universe u
variable {X : Type u}

noncomputable section

namespace Diagram

variable {P : Presentation X}

/-- Prepending a value to a family indexed by `ℕ`. -/
def ncons {α : Sort*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => f n

@[simp] lemma ncons_zero {α : Sort*} (a : α) (f : ℕ → α) : ncons a f 0 = a := rfl

@[simp] lemma ncons_succ {α : Sort*} (a : α) (f : ℕ → α) (n : ℕ) : ncons a f (n + 1) = f n := rfl

lemma reverse_map_of_map_invLetter {α : Type*} {L : List α} {f : α → X × Bool} {W : Word X}
    (h : L.map (fun x => invLetter (f x)) = FreeGroup.invRev W) : L.reverse.map f = W := by
  have h2 := congrArg FreeGroup.invRev h
  rw [FreeGroup.invRev_invRev] at h2
  rw [← h2]
  simp [FreeGroup.invRev, List.map_reverse, invLetter, Function.comp_def]

lemma invRev_reverse_map {α : Type*} (L : List α) (f : α → X × Bool) :
    FreeGroup.invRev (L.reverse.map f) = L.map (fun x => invLetter (f x)) := by
  simp [FreeGroup.invRev, List.map_reverse, invLetter, Function.comp_def]

lemma exists_mem_of_mem_invRev {W : Word X} {x : X × Bool} (h : x ∈ FreeGroup.invRev W) :
    ∃ y ∈ W, y.1 = x.1 := by
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

/-- The data of a cell of a strip: the letters of its left and right darts, the labels of its
two sides (`B` from the left dart to the right dart, `T` the other side read from the left dart
to the right dart), its relator and its orientation. -/
structure CellSpec (X : Type u) where
  tl : X × Bool
  tr : X × Bool
  B : Word X
  T : Word X
  rel : Word X
  inv : Bool

/-- The contour label of a diagram with one cell of the given data, read from the left dart. -/
def CellSpec.contour (σ : CellSpec X) : Word X :=
  invLetter σ.tl :: (σ.T ++ invLetter σ.tr :: FreeGroup.invRev σ.B)

/-- The cell `c`, with left dart `lt`, right dart `rt`, the darts `Bs` from `lt` to `rt` and the
darts `Ts` from `rt` to `lt`, has the data `σ`. -/
structure Shape {w : Word X} (D : Diagram P w) (σ : CellSpec X) (c : D.Cell) (lt rt : D.Dart)
    (Bs Ts : List D.Dart) : Prop where
  rot : D.cellDarts c ~r lt :: (Bs ++ rt :: Ts)
  label_lt : D.label lt = σ.tl
  label_rt : D.label rt = σ.tr
  bot : Bs.map D.label = σ.B
  top : FreeGroup.invRev (Ts.map D.label) = σ.T
  rel : D.relator c = σ.rel
  inv : D.inverted c = σ.inv

section Shape

variable {w v : Word X} {D : Diagram P w} {E : Diagram P v} {σ : CellSpec X} {c : D.Cell}
  {lt rt : D.Dart} {Bs Ts : List D.Dart}

lemma Shape.mem (h : Shape D σ c lt rt Bs Ts) {x : D.Dart} (hx : x ∈ lt :: (Bs ++ rt :: Ts)) :
    x ∈ D.cellDarts c :=
  h.rot.mem_iff.mpr hx

lemma Shape.nodup (h : Shape D σ c lt rt Bs Ts) : (lt :: (Bs ++ rt :: Ts)).Nodup :=
  h.rot.nodup_iff.mp (D.cellDarts_isBoundary c).nodup

lemma Shape.lt_ne_rt (h : Shape D σ c lt rt Bs Ts) : lt ≠ rt := by
  intro e
  have := (List.nodup_cons.mp h.nodup).1
  rw [e] at this
  simp at this

lemma Shape.map (f : Emb D E) (h : Shape D σ c lt rt Bs Ts) :
    Shape E σ (f.cell c) (f.dart lt) (f.dart rt) (Bs.map f.dart) (Ts.map f.dart) := by
  have hout : ∀ x ∈ lt :: (Bs ++ rt :: Ts), x ∉ D.outside :=
    fun x hx => D.not_mem_outside c x (h.mem hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f.cellDarts_cell]
    simpa using h.rot.map f.dart
  · rw [f.label_dart (hout _ (by simp)), h.label_lt]
  · rw [f.label_dart (hout _ (by simp)), h.label_rt]
  · rw [List.map_map, ← h.bot]
    exact List.map_congr_left fun x hx => f.label_dart (hout x (by simp [hx]))
  · rw [List.map_map, ← h.top]
    congr 1
    exact List.map_congr_left fun x hx => f.label_dart (hout x (by simp [hx]))
  · rw [f.relator_cell, h.rel]
  · rw [f.inverted_cell, h.inv]

end Shape

/-- **One cell of given data**, provided the contour of the data is a rotation of the relator
(or its inverse, according to the orientation). -/
theorem exists_specCell {σ : CellSpec X} (hr : σ.rel ∈ P.rels) (hne : σ.rel ≠ [])
    (hrot : signedWord σ.rel σ.inv ~r σ.contour) :
    ∃ (v : Word X) (D : Diagram P v) (c : D.Cell) (lt rt : D.Dart) (Bs Ts : List D.Dart),
      D.Rim (lt :: (Ts.reverse ++ rt :: Bs.reverse)) ∧ Shape D σ c lt rt Bs Ts ∧ D.area = 1 := by
  obtain ⟨n, hn, hrn⟩ := List.isRotated_iff_mod.mp hrot
  have hs : signedWord σ.rel σ.inv =
      (signedWord σ.rel σ.inv).take n ++ (signedWord σ.rel σ.inv).drop n :=
    (List.take_append_drop _ _).symm
  obtain ⟨v, D, c, Ps, hR, hl, hc, hrel, hinv, ha⟩ := exists_oneCell hr hne σ.inv hs
  rw [← List.rotate_eq_drop_append_take hn, hrn, CellSpec.contour] at hl
  obtain ⟨lt, Ps', rfl, hlt, h1⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨Tps, Rest, rfl, hT, h2⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨rt, Bps, rfl, hrt, hB⟩ := List.map_eq_cons_iff.mp h2
  refine ⟨v, D, c, lt, rt, Bps.reverse, Tps.reverse, by simpa using hR,
    ⟨?_, ?_, ?_, ?_, ?_, hrel, hinv⟩, ha⟩
  · refine hc.trans ?_
    have e : (lt :: (Tps ++ rt :: Bps)).reverse = (Bps.reverse ++ rt :: Tps.reverse) ++ [lt] := by
      simp
    rw [e]
    exact List.isRotated_concat _ _
  · have := congrArg invLetter hlt
    simpa using this
  · have := congrArg invLetter hrt
    simpa using this
  · exact reverse_map_of_map_invLetter hB
  · rw [invRev_reverse_map]
    exact hT

/-! ### Strips -/

/-- A strip of `m` cells `c 0, …, c (m-1)` of the data `σ i`: the cells are distinct, and the
right dart of each cell and the left dart of the next one are the two sides of one edge. -/
structure IsStrip {w : Word X} (D : Diagram P w) (m : ℕ) (σ : ℕ → CellSpec X) (c : ℕ → D.Cell)
    (lt rt : ℕ → D.Dart) (Bs Ts : ℕ → List D.Dart) : Prop where
  shape : ∀ i < m, Shape D (σ i) (c i) (lt i) (rt i) (Bs i) (Ts i)
  inj : ∀ i < m, ∀ j < m, c i = c j → i = j
  link : ∀ i, i + 1 < m → D.pairing.edge (rt i) = lt (i + 1)

/-- The darts of the cells along the contour of a strip: the left dart of the first cell, the
top sides from left to right, the right dart of the last cell, the bottom sides from right to
left. -/
def stripRim {α : Type*} (m : ℕ) (lt rt : ℕ → α) (Bs Ts : ℕ → List α) : List α :=
  lt 0 :: ((List.range m).flatMap (fun i => (Ts i).reverse) ++
    rt (m - 1) :: ((List.range m).flatMap Bs).reverse)

lemma IsStrip.map {w v : Word X} {D : Diagram P w} {E : Diagram P v} (f : Emb D E) {m : ℕ}
    {σ : ℕ → CellSpec X} {c : ℕ → D.Cell} {lt rt : ℕ → D.Dart} {Bs Ts : ℕ → List D.Dart}
    (h : IsStrip D m σ c lt rt Bs Ts) :
    IsStrip E m σ (fun i => f.cell (c i)) (fun i => f.dart (lt i)) (fun i => f.dart (rt i))
      (fun i => (Bs i).map f.dart) (fun i => (Ts i).map f.dart) := by
  refine ⟨fun i hi => (h.shape i hi).map f, fun i hi j hj e => h.inj i hi j hj
    (f.cell_injective e), fun i hi => ?_⟩
  have h1 := (h.shape i (by omega)).mem (x := rt i) (by simp)
  have h2 := (h.shape (i + 1) hi).mem (x := lt (i + 1)) (by simp)
  have hn2 : D.pairing.edge (rt i) ∉ D.outside := by
    rw [h.link i hi]
    exact D.not_mem_outside _ _ h2
  rw [f.edge_dart _ (D.not_mem_outside _ _ h1) hn2, h.link i hi]

lemma stripRim_cons {α β γ : Type*} (φC : α → γ) (φD : β → γ) (m : ℕ) (lt₀ rt₀ : α)
    (Bs₀ Ts₀ : List α) (lt rt : ℕ → β) (Bs Ts : ℕ → List β) :
    stripRim (m + 2) (ncons (φC lt₀) (fun i => φD (lt i))) (ncons (φC rt₀) (fun i => φD (rt i)))
        (ncons (Bs₀.map φC) (fun i => (Bs i).map φD))
        (ncons (Ts₀.map φC) (fun i => (Ts i).map φD)) =
      (lt₀ :: Ts₀.reverse).map φC ++ (stripRim (m + 1) lt rt Bs Ts).tail.map φD ++
        Bs₀.reverse.map φC := by
  simp only [stripRim, List.range_succ_eq_map (n := m + 1), List.flatMap_cons, List.flatMap_map,
    ncons_zero, Nat.succ_eq_add_one, ncons_succ, List.tail_cons,
    List.map_cons, List.map_append, List.map_reverse, List.map_flatMap, List.reverse_append,
    List.cons_append, List.append_assoc, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]

theorem exists_strip (σ : ℕ → CellSpec X) : ∀ (m : ℕ),
    (∀ i < m + 1, (σ i).rel ∈ P.rels ∧ (σ i).rel ≠ [] ∧
      signedWord (σ i).rel (σ i).inv ~r (σ i).contour) →
    (∀ i, i + 1 < m + 1 → (σ i).tr = invLetter (σ (i + 1)).tl) →
    ∃ (v : Word X) (D : Diagram P v) (c : ℕ → D.Cell) (lt rt : ℕ → D.Dart)
      (Bs Ts : ℕ → List D.Dart), IsStrip D (m + 1) σ c lt rt Bs Ts ∧
        D.Rim (stripRim (m + 1) lt rt Bs Ts) ∧ D.area = m + 1 := by
  intro m
  induction m generalizing σ with
  | zero =>
    intro hσ _
    obtain ⟨v, D, c, lt, rt, Bs, Ts, hR, hS, ha⟩ :=
      exists_specCell (hσ 0 (by omega)).1 (hσ 0 (by omega)).2.1 (hσ 0 (by omega)).2.2
    refine ⟨v, D, fun _ => c, fun _ => lt, fun _ => rt, fun _ => Bs, fun _ => Ts,
      ⟨fun i hi => ?_, fun i hi j hj _ => by omega, fun i hi => by omega⟩, ?_, ha⟩
    · obtain rfl : i = 0 := by omega
      exact hS
    · simpa [stripRim] using hR
  | succ m ih =>
    intro hσ hj
    obtain ⟨v, D, c, lt, rt, Bs, Ts, hS, hR, ha⟩ := ih (fun i => σ (i + 1))
      (fun i hi => hσ (i + 1) (by omega)) (fun i hi => hj (i + 1) (by omega))
    obtain ⟨v₀, C, c₀, lt₀, rt₀, Bs₀, Ts₀, hR₀, hS₀, ha₀⟩ :=
      exists_specCell (hσ 0 (by omega)).1 (hσ 0 (by omega)).2.1 (hσ 0 (by omega)).2.2
    -- rotate the new cell so that its contour ends at its right dart
    obtain ⟨v₁, C₁, f₁, hR₁, ha₁⟩ := exists_rotate hR₀ (Ts₀.length + 2)
    have e₁ : (lt₀ :: (Ts₀.reverse ++ rt₀ :: Bs₀.reverse)).rotate (Ts₀.length + 2) =
        Bs₀.reverse ++ (lt₀ :: (Ts₀.reverse ++ [rt₀])) := by
      have := List.rotate_append_length_eq (lt₀ :: (Ts₀.reverse ++ [rt₀])) Bs₀.reverse
      simpa using this
    rw [e₁] at hR₁
    have hne₁ : (Bs₀.reverse ++ (lt₀ :: (Ts₀.reverse ++ [rt₀]))).map f₁.dart ≠ [] := by simp
    have hne : stripRim (m + 1) lt rt Bs Ts ≠ [] := by simp [stripRim]
    obtain ⟨v₂, F, g₁, g₂, hRF, haF, hdisj⟩ := exists_append hR₁ hR hne₁ hne
    set restD := (stripRim (m + 1) lt rt Bs Ts).tail with hrestD
    have hsD : stripRim (m + 1) lt rt Bs Ts = lt 0 :: restD := rfl
    have hRF' : F.Rim ((Bs₀.reverse ++ lt₀ :: Ts₀.reverse).map (fun x => g₁.dart (f₁.dart x)) ++
        g₁.dart (f₁.dart rt₀) :: g₂.dart (lt 0) :: restD.map g₂.dart) := by
      rw [hsD] at hRF
      convert hRF using 1
      simp [Function.comp_def]
    have hrt₀ : rt₀ ∉ C.outside := C.not_mem_outside _ _ (hS₀.mem (by simp))
    have hlt0 : lt 0 ∉ D.outside := D.not_mem_outside _ _ ((hS.shape 0 (by omega)).mem (by simp))
    have hc : F.label (g₁.dart (f₁.dart rt₀)) = invLetter (F.label (g₂.dart (lt 0))) := by
      rw [g₁.label_dart (f₁.not_mem_outside hrt₀), f₁.label_dart hrt₀, g₂.label_dart hlt0,
        hS₀.label_rt, (hS.shape 0 (by omega)).label_lt]
      exact hj 0 (by omega)
    obtain ⟨v₃, G, h, hRG, hedge, haG⟩ := exists_fold hRF' hc
    obtain ⟨v₄, H, k, hRH, haH⟩ := exists_rotate hRG Bs₀.length
    set φC : Emb C H := (f₁.trans g₁).trans (h.trans k) with hφC
    set φD : Emb D H := g₂.trans (h.trans k) with hφD
    have hSC := hS₀.map φC
    have hSD := hS.map φD
    refine ⟨v₄, H, ncons (φC.cell c₀) (fun i => φD.cell (c i)),
      ncons (φC.dart lt₀) (fun i => φD.dart (lt i)), ncons (φC.dart rt₀) (fun i => φD.dart (rt i)),
      ncons (Bs₀.map φC.dart) (fun i => (Bs i).map φD.dart),
      ncons (Ts₀.map φC.dart) (fun i => (Ts i).map φD.dart), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · exact hSC
      · exact hSD.shape i (by omega)
    · have hne' : ∀ i, φC.cell c₀ ≠ φD.cell (c i) := by
        intro i e
        exact hdisj _ _ (h.cell_injective (k.cell_injective e))
      intro i hi j hj' e
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exact absurd e (hne' j)
      · exact absurd e.symm (hne' i)
      · exact congrArg (· + 1) (hSD.inj i (by omega) j (by omega) e)
    · intro i hi
      rcases i with _ | i
      · -- the new edge
        have hp : g₁.dart (f₁.dart rt₀) ∉ F.outside := hRF'.2 _ (by simp)
        have hp' : g₂.dart (lt 0) ∉ F.outside := hRF'.2 _ (by simp)
        have := k.edge_dart _ (h.not_mem_outside hp) (by rw [hedge]; exact h.not_mem_outside hp')
        rw [hedge] at this
        exact this
      · exact hSD.link i (by omega)
    · have e : stripRim (m + 2) (ncons (φC.dart lt₀) (fun i => φD.dart (lt i)))
          (ncons (φC.dart rt₀) (fun i => φD.dart (rt i)))
          (ncons (Bs₀.map φC.dart) (fun i => (Bs i).map φD.dart))
          (ncons (Ts₀.map φC.dart) (fun i => (Ts i).map φD.dart)) =
          ((((Bs₀.reverse ++ lt₀ :: Ts₀.reverse).map (fun x => g₁.dart (f₁.dart x)) ++
            restD.map g₂.dart).map h.dart).rotate Bs₀.length).map k.dart := by
        rw [stripRim_cons, ← hrestD]
        have := List.rotate_append_length_eq
          ((Bs₀.reverse).map (fun x => h.dart (g₁.dart (f₁.dart x))))
          ((lt₀ :: Ts₀.reverse).map (fun x => h.dart (g₁.dart (f₁.dart x))) ++
            restD.map (fun x => h.dart (g₂.dart x)))
        simp only [List.length_map, List.length_reverse] at this
        simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc] at this ⊢
        rw [← List.append_assoc, this]
        simp [Function.comp_def, List.map_map]
        exact ⟨rfl, rfl⟩
      rw [e]
      exact hRH
    · rw [haH, haG, haF, ha₁, ha₀, ha]
      omega

/-! ### Strips are bands -/

section Band

variable {w : Word X} {D : Diagram P w} {m : ℕ} {σ : ℕ → CellSpec X} {c : ℕ → D.Cell}
  {lt rt : ℕ → D.Dart} {Bs Ts : ℕ → List D.Dart}

/-- The darts `y 0, …, y m` of the edges of a strip seen as a band. -/
def stripY (D : Diagram P w) (m : ℕ) (lt rt : ℕ → D.Dart) : Fin (m + 2) → D.Dart :=
  fun i => ncons (D.pairing.edge (lt 0)) rt i

lemma IsStrip.edge_stripY (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) (i : Fin (m + 1)) :
    D.pairing.edge (stripY D m lt rt i.castSucc) = lt i := by
  obtain ⟨i, hi⟩ := i
  rcases i with _ | i
  · exact D.pairing.edge_edge _
  · exact hS.link i hi

/-- **A strip is a band** for a set `Z` of generators carried by the left and right darts of its
cells and not by their sides. -/
theorem IsStrip.isBand {Z : Set X} (hS : IsStrip D (m + 1) σ c lt rt Bs Ts)
    (hZl : ∀ i < m + 1, (σ i).tl.1 ∈ Z) (hZr : ∀ i < m + 1, (σ i).tr.1 ∈ Z)
    (hB : ∀ i < m + 1, ∀ x ∈ (σ i).B, x.1 ∉ Z) (hT : ∀ i < m + 1, ∀ x ∈ (σ i).T, x.1 ∉ Z)
    (hsg : ∀ i < m + 1, (σ i).tr.2 = !(σ i).tl.2) :
    D.IsBand Z (m + 1) (fun i => c i) (stripY D m lt rt) := by
  have hy0 : ∀ i : Fin (m + 1), stripY D m lt rt i.succ = rt i := fun i => rfl
  refine ⟨fun i => ?_, fun i => ?_, fun i j e => Fin.ext (hS.inj i i.2 j j.2 e)⟩
  · obtain ⟨i, hi⟩ := i
    rcases i with _ | i
    · change (D.label (D.pairing.edge (lt 0))).1 ∈ Z
      rw [D.paired, (hS.shape 0 (by omega)).label_lt]
      exact hZl 0 (by omega)
    · change (D.label (rt i)).1 ∈ Z
      rw [(hS.shape i (by omega)).label_rt]
      exact hZr i (by omega)
  · have hs := hS.shape i i.2
    have he := hS.edge_stripY i
    refine ⟨?_, ?_, ?_, ?_, ?_, fun z hz hZz => ?_, ?_⟩
    · change (D.label _).1 ∈ Z
      rw [← D.pairing.edge_edge (stripY D m lt rt i.castSucc), he, D.paired, hs.label_lt]
      exact hZl i i.2
    · change (D.label (stripY D m lt rt i.succ)).1 ∈ Z
      rw [hy0, hs.label_rt]
      exact hZr i i.2
    · rw [he]; exact hs.mem (by simp)
    · rw [hy0]; exact hs.mem (by simp)
    · rw [he, hy0]; exact hs.lt_ne_rt
    · rw [he, hy0]
      have hz' := hs.rot.mem_iff.mp hz
      simp only [List.mem_cons, List.mem_append] at hz'
      rcases hz' with hz' | hz' | hz' | hz'
      · exact Or.inl hz'
      · have h1 : D.label z ∈ (σ i).B := by
          rw [← hs.bot]
          exact List.mem_map_of_mem hz'
        exact absurd hZz (hB i i.2 _ h1)
      · exact Or.inr hz'
      · have h1 : D.label z ∈ FreeGroup.invRev (σ i).T := by
          rw [← hs.top, FreeGroup.invRev_invRev]
          exact List.mem_map_of_mem hz'
        obtain ⟨y, hy, hyz⟩ := exists_mem_of_mem_invRev h1
        have h2 := hT i i.2 y hy
        rw [hyz] at h2
        exact absurd hZz h2
    · rw [hy0, hs.label_rt, hsg i i.2]
      obtain ⟨i, hi⟩ := i
      rcases i with _ | i
      · change _ = (D.label (D.pairing.edge (lt 0))).2
        rw [D.paired, hs.label_lt]
        rfl
      · change _ = (D.label (rt i)).2
        have h1 := congrArg D.label (hS.link i hi)
        rw [D.paired, hs.label_lt] at h1
        have h2 := congrArg Prod.snd h1
        simp only [invLetter] at h2
        rw [← h2]
        simp

lemma IsStrip.botArc (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) {Z : Set X}
    (hB : D.IsBand Z (m + 1) (fun i => c i) (stripY D m lt rt)) (i : Fin (m + 1)) :
    hB.botArc i = (σ i).B := by
  have hs := hS.shape i i.2
  unfold IsBand.botArc
  rw [hS.edge_stripY i, show stripY D m lt rt i.succ = rt i from rfl,
    (arc_eq_of_isRotated (D.cellDarts_isBoundary _).nodup hs.rot).1, hs.bot]

lemma IsStrip.topArc (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) {Z : Set X}
    (hB : D.IsBand Z (m + 1) (fun i => c i) (stripY D m lt rt)) (i : Fin (m + 1)) :
    FreeGroup.invRev (hB.topArc i) = (σ i).T := by
  have hs := hS.shape i i.2
  unfold IsBand.topArc
  rw [hS.edge_stripY i, show stripY D m lt rt i.succ = rt i from rfl,
    (arc_eq_of_isRotated (D.cellDarts_isBoundary _).nodup hs.rot).2, hs.top]

lemma IsStrip.botLabel (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) {Z : Set X}
    (hB : D.IsBand Z (m + 1) (fun i => c i) (stripY D m lt rt)) :
    hB.botLabel = (List.ofFn fun i : Fin (m + 1) => (σ i).B).flatten := by
  unfold IsBand.botLabel
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => hS.botArc hB i)

lemma IsStrip.topLabel (hS : IsStrip D (m + 1) σ c lt rt Bs Ts) {Z : Set X}
    (hB : D.IsBand Z (m + 1) (fun i => c i) (stripY D m lt rt)) :
    hB.topLabel = (List.ofFn fun i : Fin (m + 1) => (σ i).T).flatten := by
  unfold IsBand.topLabel
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => hS.topArc hB i)

end Band

end Diagram

end

end BurnsideDehn
