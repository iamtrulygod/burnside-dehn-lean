/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliClosed

/-!
# Cells glued to themselves, and nested cycles of cells

Tools for W20 (Wagner, arXiv:2010.05381) Lemma 8.3(2) = W25 (Wagner, arXiv:2509.17841)
Lemma 9.1(2), valid in diagrams over any presentation.

* **Nested cycles of cells.** If all cells of a cycle of cells `C'` lie on side `s` of a cycle of
  cells `C`, then one side of `C'` lies inside side `s` of `C` (`IsCellCycle.exists_side_nest`). The
  side of `C'` is the one away from a dart of `C` on the other side `!s`. This works in every
  component of the diagram, including closed components, where neither side of `C'` meets the
  contour.
* **Loops.** A dart `x` of a cell `c` with `edge x` also on `c` gives a cycle of cells of length one
  (`isCellCycle_loop`), a loop of the dual map; by the Jordan curve theorem it separates. Its two
  sides contain the two arcs of `∂c` between `x` and `edge x`.
* **A loop encloses a dart glued elsewhere.** Since relators are cyclically reduced, two
  consecutive darts of a cell are never paired with each other (`face_ne_edge`), and since a loop
  separates, the pairing of a cell with itself has no crossings
  (`not_mem_arc_edge_of_mem_arc`). Hence, by induction on the length of the arc, each of the two
  arcs of a loop contains a dart paired with a dart of another cell or of the contour
  (`exists_mem_arc_edge_not_mem`, `loop_exists_free`).
* A cell whose darts are paired among themselves is a whole component of the diagram
  (`mem_of_components_of_closed`).

## Main results

* `BurnsideDehn.Diagram.IsCellCycle.exists_side_nest`: nested cycles of cells.
* `BurnsideDehn.Diagram.face_ne_edge`: consecutive darts of a cell are not paired.
* `BurnsideDehn.Diagram.loop_exists_free`: each side of a loop of a cell carries a dart of the cell
  paired with a dart off the cell.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u

noncomputable section

/-- The formal inverse of a cyclically reduced word is cyclically reduced. -/
lemma isCyclicallyReduced_invRev {α : Type*} {L : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced L) :
    FreeGroup.IsCyclicallyReduced (FreeGroup.invRev L) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold FreeGroup.IsReduced FreeGroup.invRev
    rw [List.isChain_reverse, List.isChain_map]
    refine h1.imp ?_
    intro a b hab hba
    have := hab hba.symm
    simp [this]
  · intro a ha b hb hab
    unfold FreeGroup.invRev at ha hb
    rw [List.getLast?_reverse, List.head?_map] at ha
    rw [List.head?_reverse, List.getLast?_map] at hb
    obtain ⟨a', ha', rfl⟩ := Option.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Option.mem_map.mp hb
    have := h2 b' hb' a' ha' hab.symm
    simp [this]

/-- `R` and `R⁻¹` are cyclically reduced together. -/
lemma isCyclicallyReduced_signedWord {X : Type*} {r : Word X}
    (h : FreeGroup.IsCyclicallyReduced r) (b : Bool) :
    FreeGroup.IsCyclicallyReduced (signedWord r b) := by
  cases b
  · exact h
  · exact isCyclicallyReduced_invRev h

namespace Diagram

open MapCut

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

/-! ### Consecutive darts -/

/-- **Consecutive darts of a cell are not paired** (relators are cyclically reduced). -/
theorem face_ne_edge {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c) :
    D.pairing.face x ≠ D.pairing.edge x := by
  intro hfe
  have hb := D.cellDarts_isBoundary c
  have hcr : FreeGroup.IsCyclicallyReduced ((D.cellDarts c).map D.label) := by
    rw [D.cellDarts_label c]
    exact isCyclicallyReduced_signedWord (P.cyclicallyReduced _ (D.relator_mem c)) _
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  have hturn := hb.turn x hx
  rw [← hxi, List.formPerm_apply_getElem _ hb.nodup i hi, hxi, hfe] at hturn
  -- `hturn : edge x = xs[(i + 1) % len]`
  have hlab : D.label ((D.cellDarts c)[(i + 1) % (D.cellDarts c).length]'
      (Nat.mod_lt _ (by omega))) = invLetter (D.label (D.cellDarts c)[i]) := by
    rw [← hturn, D.paired, hxi]
  rcases Nat.lt_or_ge (i + 1) (D.cellDarts c).length with h | h
  · have hmod : (i + 1) % (D.cellDarts c).length = i + 1 := Nat.mod_eq_of_lt h
    have hc := hcr.1.getElem i (by simpa using h)
    simp only [List.getElem_map] at hc
    have e : (D.cellDarts c)[(i + 1) % (D.cellDarts c).length]'(Nat.mod_lt _ (by omega)) =
        (D.cellDarts c)[i + 1] := by
      simp only [hmod]
    rw [e] at hlab
    rw [hlab] at hc
    simp [invLetter] at hc
  · have hi' : i + 1 = (D.cellDarts c).length := by omega
    have hmod : (i + 1) % (D.cellDarts c).length = 0 := by rw [hi', Nat.mod_self]
    have e : (D.cellDarts c)[(i + 1) % (D.cellDarts c).length]'(Nat.mod_lt _ (by omega)) =
        (D.cellDarts c)[0] := by
      simp only [hmod]
    rw [e] at hlab
    have hlast : ((D.cellDarts c).map D.label).getLast? = some (D.label (D.cellDarts c)[i]) := by
      rw [List.getLast?_map, List.getLast?_eq_getElem?, show (D.cellDarts c).length - 1 = i by omega,
        List.getElem?_eq_getElem hi]
      rfl
    have hhead : ((D.cellDarts c).map D.label).head? = some (D.label (D.cellDarts c)[0]) := by
      rw [List.head?_map, List.head?_eq_getElem?]
      simp [show 0 < (D.cellDarts c).length by omega]
    have hc := hcr.2 _ hlast _ hhead
    rw [hlab] at hc
    simp [invLetter] at hc

/-- If no dart lies strictly between `u` and `v` on a cell, then `v` follows `u`. -/
lemma face_eq_of_arc_eq_nil {c : D.Cell} {u v : D.Dart} (hu : u ∈ D.cellDarts c)
    (hv : v ∈ D.cellDarts c) (huv : u ≠ v) (h : arc (D.cellDarts c) u v = []) :
    D.pairing.face u = v := by
  have hb := D.cellDarts_isBoundary c
  have hr := rotate_idxOf_eq_arc hb.nodup hu hv huv
  rw [h, List.nil_append] at hr
  rw [hb.turn u hu, ← List.formPerm_rotate _ hb.nodup ((D.cellDarts c).idxOf u), hr]
  apply List.formPerm_apply_head
  rw [← hr]
  exact List.nodup_rotate.mpr hb.nodup

/-! ### Arcs -/

lemma arc_nodup' {xs : List D.Dart} (hn : xs.Nodup) (u v : D.Dart) : (arc xs u v).Nodup :=
  ((List.takeWhile_sublist _).trans (List.drop_sublist _ _)).nodup (List.nodup_rotate.mpr hn)

/-- Splitting an arc at one of its darts. -/
lemma arc_split' {xs : List D.Dart} (hn : xs.Nodup) {u v z : D.Dart} (hu : u ∈ xs) (hv : v ∈ xs)
    (huv : u ≠ v) (hz : z ∈ arc xs u v) : arc xs u v = arc xs u z ++ z :: arc xs z v := by
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hz
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  rw [hA] at hr
  have h1 : arc xs u z = A₁ := arc_eq_of_rotate hn (n := xs.idxOf u) (L₂ := A₂ ++ v :: arc xs v u)
    (by rw [hr]; simp)
  have h2 : xs.rotate (xs.idxOf u + (A₁.length + 1)) =
      z :: (A₂ ++ v :: (arc xs v u ++ u :: A₁)) := by
    rw [← List.rotate_rotate, hr]
    have e : u :: (A₁ ++ z :: A₂ ++ v :: arc xs v u) =
        (u :: A₁) ++ (z :: (A₂ ++ v :: arc xs v u)) := by simp
    rw [e, show A₁.length + 1 = (u :: A₁).length from rfl, List.rotate_append_length_eq]
    simp
  rw [h1, arc_eq_of_rotate hn h2, hA]

/-- A duplicate-free list inside a list, missing one of its entries, is shorter. -/
lemma length_lt_of_subset {α : Type*} {B A : List α} (hB : B.Nodup) (hBA : B ⊆ A) {z : α}
    (hz : z ∈ A) (hzB : z ∉ B) : B.length < A.length := by
  have h : (z :: B).Nodup := List.nodup_cons.mpr ⟨hzB, hB⟩
  have h2 := (h.subperm (List.cons_subset.mpr ⟨hz, hBA⟩)).length_le
  simp only [List.length_cons] at h2
  omega

/-! ### Loops -/

/-- **A loop.** A dart `x` of a cell `c` with `edge x` on `c` gives a cycle of cells of length one. -/
theorem isCellCycle_loop {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hx' : D.pairing.edge x ∈ D.cellDarts c) :
    D.IsCellCycle 1 (fun _ => c) (fun _ => x) where
  pos := Nat.one_pos
  mem _ := hx
  mem_edge _ := hx'
  injective _ _ _ := Subsingleton.elim _ _
  edge_ne _ _ := D.pairing.edge_ne x

lemma cycleArc_loop_true (c : D.Cell) (x : D.Dart) (i : Fin 1) :
    cycleArc D (fun _ => c) (fun _ => x) true i = arc (D.cellDarts c) x (D.pairing.edge x) := rfl

lemma cycleArc_loop_false (c : D.Cell) (x : D.Dart) (i : Fin 1) :
    cycleArc D (fun _ => c) (fun _ => x) false i = arc (D.cellDarts c) (D.pairing.edge x) x := rfl

/-- **No crossings.** If `x` and `edge x` lie on the cell `c`, the reverse of a dart strictly
between `x` and `edge x` is not strictly between `edge x` and `x`: the loop through `x` separates
the two arcs. -/
theorem not_mem_arc_edge_of_mem_arc {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hx' : D.pairing.edge x ∈ D.cellDarts c) {z : D.Dart}
    (hz : z ∈ arc (D.cellDarts c) x (D.pairing.edge x)) :
    D.pairing.edge z ∉ arc (D.cellDarts c) (D.pairing.edge x) x := by
  intro hz'
  have hC := isCellCycle_loop hx hx'
  have h1 : Side hC.dualPath true (Sum.inl z) := hC.side_cycleArc true 0 hz
  have h2 : Side hC.dualPath false (Sum.inl (D.pairing.edge z)) := hC.side_cycleArc false 0 hz'
  obtain ⟨-, hzx, hze⟩ := mem_arc hx (D.cellDarts_isBoundary c).nodup hz
  have hg : ∀ j : Fin 1, (fun _ : Fin 1 => x) j ≠ z := fun _ h => hzx h.symm
  have he : ∀ j : Fin 1, D.pairing.edge ((fun _ : Fin 1 => x) j) ≠ z := fun _ h => hze h.symm
  have h3 := (side_iff_of_components _ (hC.components_edge hg he)).mp h1
  exact not_side_both hC.dualPath dual_genusZero' h3 h2

/-- **A self-glued cell has a dart glued elsewhere between the two ends of each self-gluing.** If
`x` and `edge x` lie on the cell `c`, some dart strictly between `x` and `edge x` is paired with a
dart off `c`. By induction on the length of the arc: the arc is nonempty since `c` has a cyclically
reduced label, and a dart `z` of the arc paired with a dart of `c` is paired with a dart of the same
arc (no crossings), so `z` and `edge z` bound a shorter arc inside it. -/
theorem exists_mem_arc_edge_not_mem {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hx' : D.pairing.edge x ∈ D.cellDarts c) :
    ∃ z ∈ arc (D.cellDarts c) x (D.pairing.edge x), D.pairing.edge z ∉ D.cellDarts c := by
  classical
  have hn : (D.cellDarts c).Nodup := (D.cellDarts_isBoundary c).nodup
  suffices key : ∀ n x, x ∈ D.cellDarts c → D.pairing.edge x ∈ D.cellDarts c →
      (arc (D.cellDarts c) x (D.pairing.edge x)).length ≤ n →
      ∃ z ∈ arc (D.cellDarts c) x (D.pairing.edge x), D.pairing.edge z ∉ D.cellDarts c from
    key _ x hx hx' le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx hx' hlen
    exfalso
    have hnil : arc (D.cellDarts c) x (D.pairing.edge x) = [] :=
      List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    exact face_ne_edge hx (face_eq_of_arc_eq_nil hx hx' (D.pairing.edge_ne x).symm hnil)
  | succ n ih =>
    intro x hx hx' hlen
    by_contra hcon
    push Not at hcon
    have hxe : x ≠ D.pairing.edge x := (D.pairing.edge_ne x).symm
    obtain ⟨z, hz⟩ : ∃ z, z ∈ arc (D.cellDarts c) x (D.pairing.edge x) := by
      by_contra hnone
      push Not at hnone
      have hnil : arc (D.cellDarts c) x (D.pairing.edge x) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr hnone
      exact face_ne_edge hx (face_eq_of_arc_eq_nil hx hx' hxe hnil)
    obtain ⟨hzm, hzx, hze⟩ := mem_arc hx hn hz
    have hez := hcon z hz
    have hez1 : D.pairing.edge z ≠ x := fun h => hze (by rw [← h, D.pairing.edge_edge])
    have hez2 : D.pairing.edge z ≠ D.pairing.edge x := fun h => hzx (D.pairing.edge.injective h)
    have hezA : D.pairing.edge z ∈ arc (D.cellDarts c) x (D.pairing.edge x) := by
      rcases mem_arc_or hn hx hx' hxe hez hez1 hez2 with h | h
      · exact h
      · exact absurd h (not_mem_arc_edge_of_mem_arc hx hx' hz)
    have hzez : D.pairing.edge z ≠ z := D.pairing.edge_ne z
    have hsplit := arc_split' hn hx hx' hxe hz
    have hcases : D.pairing.edge z ∈ arc (D.cellDarts c) x z ∨
        D.pairing.edge z ∈ arc (D.cellDarts c) z (D.pairing.edge x) := by
      rw [hsplit] at hezA
      simp only [List.mem_append, List.mem_cons] at hezA
      rcases hezA with h | h | h
      · exact Or.inl h
      · exact absurd h hzez
      · exact Or.inr h
    rcases hcases with h | h
    · -- the arc from `edge z` to `z` is shorter
      have hsub : arc (D.cellDarts c) (D.pairing.edge z) z ⊆
          arc (D.cellDarts c) x (D.pairing.edge x) := fun a ha =>
        (arc_sub hn hx hx' hxe hz).2 ((arc_sub hn hx hzm (Ne.symm hzx) h).1 ha)
      have hzB : z ∉ arc (D.cellDarts c) (D.pairing.edge z) z := fun hm =>
        (mem_arc hez hn hm).2.2 rfl
      have hlt := length_lt_of_subset (arc_nodup' hn _ _) hsub hz hzB
      have hez' : D.pairing.edge (D.pairing.edge z) ∈ D.cellDarts c := by
        rw [D.pairing.edge_edge]
        exact hzm
      obtain ⟨a, ha, hna⟩ := ih (D.pairing.edge z) hez hez' (by
        rw [D.pairing.edge_edge]
        omega)
      rw [D.pairing.edge_edge] at ha
      exact hna (hcon a (hsub ha))
    · -- the arc from `z` to `edge z` is shorter
      have hsub : arc (D.cellDarts c) z (D.pairing.edge z) ⊆
          arc (D.cellDarts c) x (D.pairing.edge x) := fun a ha =>
        (arc_sub hn hx hx' hxe hz).1 ((arc_sub hn hzm hx' hze h).2 ha)
      have hzB : z ∉ arc (D.cellDarts c) z (D.pairing.edge z) := fun hm =>
        (mem_arc hzm hn hm).2.1 rfl
      have hlt := length_lt_of_subset (arc_nodup' hn _ _) hsub hz hzB
      obtain ⟨a, ha, hna⟩ := ih z hzm hez (by omega)
      exact hna (hcon a (hsub ha))

/-- **Each side of a loop of a cell carries a dart glued elsewhere.** If `x` and `edge x` lie on
the cell `c`, then on each side `s` of the loop through `x`, the cell `c` has a dart (off the loop)
paired with a dart off `c`. -/
theorem loop_exists_free {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hx' : D.pairing.edge x ∈ D.cellDarts c) (s : Bool) :
    ∃ z ∈ cycleArc D (fun _ : Fin 1 => c) (fun _ => x) s 0, D.pairing.edge z ∉ D.cellDarts c := by
  cases s
  · have hx'' : D.pairing.edge (D.pairing.edge x) ∈ D.cellDarts c := by
      rw [D.pairing.edge_edge]
      exact hx
    obtain ⟨z, hz, hez⟩ := exists_mem_arc_edge_not_mem hx' hx''
    rw [D.pairing.edge_edge] at hz
    exact ⟨z, hz, hez⟩
  · exact exists_mem_arc_edge_not_mem hx hx'

/-! ### Closed cells -/

/-- **A cell whose darts are paired among themselves is a whole component.** -/
theorem mem_of_components_of_closed {c : D.Cell}
    (hcl : ∀ x ∈ D.cellDarts c, D.pairing.edge x ∈ D.cellDarts c) {x y : D.Dart}
    (hx : x ∈ D.cellDarts c) (h : D.pairing.components x y) : y ∈ D.cellDarts c := by
  let r : Setoid D.Dart := ⟨fun a b => (a ∈ D.cellDarts c ↔ b ∈ D.cellDarts c),
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  have hle : D.pairing.components ≤ r := by
    apply D.pairing.components_le
    · intro a
      show a ∈ D.cellDarts c ↔ D.pairing.face a ∈ D.cellDarts c
      exact ⟨fun ha => D.face_mem_cellDarts ha,
        fun ha => D.mem_cellDarts_of_sameCycle ha (SameCycle.refl _ _).apply_left⟩
    · intro a
      show a ∈ D.cellDarts c ↔ D.pairing.edge a ∈ D.cellDarts c
      exact ⟨hcl a, fun ha => by simpa [D.pairing.edge_edge] using hcl _ ha⟩
  exact (hle h).mp hx

/-! ### Nested cycles of cells -/

/-- **Nested cycles of cells.** Let `C'` be a cycle of cells all of whose cells lie on side `s` of
a cycle of cells `C`. Then one side `s'` of `C'` is contained in side `s` of `C`: every dart on side
`s'` of `C'` lies on side `s` of `C`. (The side `s'` is the one away from a dart of `C` on side
`!s`.) -/
theorem IsCellCycle.exists_side_nest {K : ℕ} {cell : Fin K → D.Cell} {g : Fin K → D.Dart}
    (hC : D.IsCellCycle K cell g) {K' : ℕ} {cell' : Fin K' → D.Cell} {g' : Fin K' → D.Dart}
    (hC' : D.IsCellCycle K' cell' g') {s : Bool} (hin : ∀ j, CellInsideC hC s (cell' j)) :
    ∃ s', ∀ y : D.Dart, Side hC'.dualPath s' (Sum.inl y) → Side hC.dualPath s (Sum.inl y) := by
  obtain ⟨o, hos⟩ : ∃ o, Side hC.dualPath (!s) (Sum.inl o) := by
    cases s
    · exact ⟨D.pairing.edge (g ⟨0, hC.pos⟩), side_edge_g_zero hC.dualPath⟩
    · exact ⟨g ⟨0, hC.pos⟩, side_g_zero hC.dualPath⟩
  obtain ⟨s', hs'o⟩ : ∃ s', ¬ Side hC'.dualPath s' (Sum.inl o) := by
    by_cases ht : Side hC'.dualPath true (Sum.inl o)
    · exact ⟨false, fun hf => not_side_both hC'.dualPath dual_genusZero' ht hf⟩
    · exact ⟨true, ht⟩
  refine ⟨s', fun y hy => ?_⟩
  have hin' : ∀ j, Side hC.dualPath s (Sum.inl (g' j)) := fun j => hin j _ (hC'.mem j)
  have hyc : (dual D.pairing).components y (g ⟨0, hC.pos⟩) :=
    (dual D.pairing).components.trans' (MapCut.components_of_side hC'.dualPath hy)
      (MapCut.components_of_side hC.dualPath (hin' ⟨0, hC'.pos⟩))
  by_contra hys
  have hy' := side_not hC.dualPath hyc hys
  have hdisj : ∀ i j, ¬ (dual D.pairing).vertex.SameCycle (g i) (g' j) := by
    intro i j h
    rw [dual_vertex] at h
    have hm := (D.cellDarts_isBoundary (cell i)).mem_of_sameCycle (hC.mem i) h
    have he := D.cell_eq_of_mem _ _ _ hm (hC'.mem j)
    exact hC.not_cellInside_cell s i (he ▸ hin j)
  have h := nest hC.dualPath dual_genusZero' hC'.dualPath hdisj hin' hy' hos
  exact hs'o ((side_iff_of_components _ h).mp hy)

end Diagram

end

end BurnsideDehn
