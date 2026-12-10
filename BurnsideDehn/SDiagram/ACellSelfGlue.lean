/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.DiskPres

/-!
# Lemma 8.4 of W25 fails for a-bands of length 0

Lemma 8.4 of W25 (Lemma 8.2 of W20) says that in a reduced diagram over the disk presentation of
`G_Ω`, no a-band has two ends on an a-cell `π`. Its proof starts by noting that, the contour label
of `π` being a reduced word, such a band has positive length. That does not follow: reducedness
only excludes the two ends being *consecutive* edges of `∂π`. W25 §7.2 counts every a-edge as an
a-band of length 0, and an a-cell may be glued to itself along an a-edge whose two sides are
non-consecutive edges of its contour.

The positive-length statement is `BurnsideDehn.SDiagram.no_aBand_two_ends_gΩDisk`. This file shows
that the hypothesis `0 < n` there cannot be dropped.

## The example

A machine with one state letter, tape letters `a, b, c` (here `0, 1, 2`) in one sector and no
rules, and `Ω = {a b a⁻¹ c, b}`. The relators of the disk presentation of `G_Ω` (with no disk
relators) are the hub `q`, the a-relator `a b a⁻¹ c` and the a-relator `b`. The word `c` has a
diagram with two cells: the cell `a b a⁻¹ c` with its two `a`-edges glued together (an annulus
with contour components `b` and `c`) and a `b`-cell filling the hole.

In every diagram of minimal area for `c` (which is reduced in the sense of W20 §2.1 and
dipole-free), the cell `π` carrying the contour edge `c` is an `a b a⁻¹ c`-cell, and its `a`-edge
is glued to its own `a⁻¹`-edge: the other side of that edge is a cell with a letter `a`, so an
`a b a⁻¹ c`-cell, and a second such cell would need a second partner for its letter `c`, which a
diagram of area at most `2` does not have. This `a`-edge is an a-band of length 0 with both ends
on the a-cell `π`.

The diagram uses only a-cells, so the same picture lives over `G_Ω(M)` for the machines of W20 and
W25 as soon as `Ω` contains a cyclically reduced word `a u a⁻¹ v` and the word `u`, with `u`, `v`
nonempty words over the other tape letters of the special input sector (for instance
`u = bⁿ`, `v = cⁿ` when `Ω` contains all relations of a Burnside group of exponent `n`): the two
cells have different relators, so the diagram has no cancellable pair.

## Main results

* `BurnsideDehn.SDiagram.SelfGlue.exists_selfGlued`: a diagram of minimal area (hence dipole-free)
  with an a-cell and an a-band of length 0 having both ends on it.
* `BurnsideDehn.SDiagram.SelfGlue.not_no_aBand_two_ends`: the statement of Lemma 8.4 of W25 for
  a-bands of all lengths is false.
-/

namespace BurnsideDehn

namespace SDiagram

namespace SelfGlue

open SMachineEmulation OAI.HyperbolicObstruction.WordPictures Diagram

/-- The hardware: one part, one state letter, tape letters `0, 1, 2` in sector `0`; cyclic, so
that sector `0` exists. -/
def hardware : Hardware Unit (Fin 3) where
  N := 0
  part := fun _ => 0
  sec := fun _ => 0
  cyclic := true
  finite_Q := inferInstance
  finite_Y := inferInstance
  sec_ne_zero := fun h => Bool.noConfusion h

/-- The machine: no rules, the single state letter as start and end letter, no input sectors. -/
def machine : RecSMachine Unit (Fin 3) Empty where
  toHardware := hardware
  finite_R := inferInstance
  rule := fun r => r.elim
  start := fun _ => ()
  stop := fun _ => ()
  part_start := fun i => (Fin.fin_one_eq_zero i).symm
  part_stop := fun i => (Fin.fin_one_eq_zero i).symm
  input := ∅
  zero_notMem_input := Set.notMem_empty _

/-- The element `a b a⁻¹ c` of `F(Y)`. -/
def omegaElt : FreeGroup (Fin 3) := FreeGroup.mk [(0, true), (1, true), (0, false), (2, true)]

/-- `Ω = {a b a⁻¹ c, b}`. -/
def omegaSet : Set (FreeGroup (Fin 3)) := {omegaElt, FreeGroup.of 1}

/-- The presentation: the disk presentation of `G_Ω` with no disk relators. -/
abbrev pres : Presentation machine.Gen := gΩDiskPres machine omegaSet ∅

/-- The letter `y^{±1}` of the tape letter `y`. -/
abbrev letter (y : Fin 3) (b : Bool) : machine.Gen × Bool := aLetter machine.toSMachine y b

/-- The a-relator `a b a⁻¹ c`. -/
def relOmega : Word machine.Gen := [letter 0 true, letter 1 true, letter 0 false, letter 2 true]

lemma omegaWord_omegaElt : omegaWord machine.toSMachine omegaElt = relOmega := by
  have h1 : omegaElt.toWord = (0, true) :: ([(1, true), (0, false)] ++ [(2, true)]) := by
    rw [omegaElt, FreeGroup.toWord_mk]
    decide
  rw [omegaWord, h1, FreeGroup.reduceCyclically.cons_append]
  split_ifs with hc
  · exact absurd hc (by decide)
  · rfl

lemma omegaWord_b : omegaWord machine.toSMachine (FreeGroup.of 1) = [letter 1 true] := by
  rw [omegaWord, FreeGroup.toWord_of, FreeGroup.reduceCyclically.singleton]
  rfl

lemma invRev_relOmega :
    FreeGroup.invRev relOmega = [letter 2 false, letter 0 true, letter 1 false, letter 0 false] :=
  rfl

/-- The relators: `a b a⁻¹ c`, `b` and the hub. -/
lemma rels_cases {r : Word machine.Gen} (hr : r ∈ pres.rels) :
    r = relOmega ∨ r = [letter 1 true] ∨ r = [(Sum.inl (), true)] := by
  rcases hr with (((⟨⟨r, _⟩, _⟩ | ⟨r, _⟩) | ⟨x, hx, rfl⟩) | hhub) | ⟨W, ⟨hW, _⟩, _⟩
  · exact r.elim
  · exact r.elim
  · rcases hx with rfl | hx
    · exact Or.inl omegaWord_omegaElt
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inr (Or.inl omegaWord_b)
  · rw [Set.mem_singleton_iff] at hhub
    exact Or.inr (Or.inr hhub)
  · exact absurd hW (Set.notMem_empty _)

/-- The contour word `c`. -/
abbrev word : Word machine.Gen := [letter 2 true]

/-- `c = (a b⁻¹ a⁻¹) (a b a⁻¹ c)`: a diagram with two cells. -/
lemma exists_area_two : ∃ D : Diagram pres word, D.area ≤ 2 := by
  apply exists_of_isConjProduct
  refine ⟨[(FreeGroup.of (aGen machine.toSMachine 0), [letter 1 true], true), (1, relOmega, false)],
    rfl, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (Or.inl (Or.inr ⟨FreeGroup.of 1, Or.inr rfl, omegaWord_b⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨omegaElt, Or.inl rfl, omegaWord_omegaElt⟩))
  · decide

section Count

variable {D : Diagram pres word}

/-- A cell with a letter `a^{±1}` or `c^{±1}` is an `a b a⁻¹ c`-cell. -/
lemma relator_eq_of_mem {c : D.Cell} {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (h : (D.label x).1 = aGen machine.toSMachine 0 ∨ (D.label x).1 = aGen machine.toSMachine 2) :
    D.relator c = relOmega := by
  have hl := D.cellDarts_label c
  have hm : D.label x ∈ signedWord (D.relator c) (!D.inverted c) := by
    rw [← hl]
    exact List.mem_map_of_mem hx
  rcases rels_cases (D.relator_mem c) with h1 | h1 | h1
  · exact h1
  · exfalso
    rw [h1] at hm
    have hx1 : D.label x = letter 1 true ∨ D.label x = letter 1 false := by
      cases hi : D.inverted c <;> rw [hi] at hm
      · right
        have e : FreeGroup.invRev [letter 1 true] = [letter 1 false] := rfl
        rwa [Bool.not_false, signedWord_true, e, List.mem_singleton] at hm
      · left
        rwa [Bool.not_true, signedWord_false, List.mem_singleton] at hm
    rcases hx1 with hx1 | hx1 <;> rcases h with h | h <;> rw [hx1] at h <;>
      simp [letter, aLetter, aGen] at h
  · exfalso
    rw [h1] at hm
    have hx1 : D.label x = (Sum.inl (), true) ∨ D.label x = (Sum.inl (), false) := by
      cases hi : D.inverted c <;> rw [hi] at hm
      · right
        have e : FreeGroup.invRev [((Sum.inl () : machine.Gen), true)] =
            [((Sum.inl () : machine.Gen), false)] := rfl
        rwa [Bool.not_false, signedWord_true, e, List.mem_singleton] at hm
      · left
        rwa [Bool.not_true, signedWord_false, List.mem_singleton] at hm
    rcases hx1 with hx1 | hx1 <;> rcases h with h | h <;> rw [hx1] at h <;>
      simp [aGen] at h

/-- The darts of an `a b a⁻¹ c`-cell, in either orientation. -/
lemma cellDarts_of_relOmega {c : D.Cell} (h : D.relator c = relOmega) :
    ∃ d₀ d₁ d₂ d₃, D.cellDarts c = [d₀, d₁, d₂, d₃] ∧
      ((D.label d₀ = letter 0 true ∧ D.label d₁ = letter 1 true ∧ D.label d₂ = letter 0 false ∧
          D.label d₃ = letter 2 true) ∨
        (D.label d₀ = letter 2 false ∧ D.label d₁ = letter 0 true ∧ D.label d₂ = letter 1 false ∧
          D.label d₃ = letter 0 false)) := by
  have hl := D.cellDarts_label c
  rw [h] at hl
  obtain ⟨d₀, d₁, d₂, d₃, he⟩ : ∃ d₀ d₁ d₂ d₃, D.cellDarts c = [d₀, d₁, d₂, d₃] := by
    have hlen := congrArg List.length hl
    have h4 : (signedWord relOmega (!D.inverted c)).length = 4 := by
      cases D.inverted c <;> simp [signedWord, relOmega, FreeGroup.invRev]
    rw [List.length_map, h4] at hlen
    match hcd : D.cellDarts c with
    | [d₀, d₁, d₂, d₃] => exact ⟨d₀, d₁, d₂, d₃, rfl⟩
    | [] => simp [hcd] at hlen
    | [_] => simp [hcd] at hlen
    | [_, _] => simp [hcd] at hlen
    | [_, _, _] => simp [hcd] at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => simp [hcd] at hlen
  refine ⟨d₀, d₁, d₂, d₃, he, ?_⟩
  rw [he] at hl
  cases hi : D.inverted c <;> rw [hi] at hl
  · right
    rw [Bool.not_false, signedWord_true, invRev_relOmega] at hl
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    exact hl
  · left
    rw [Bool.not_true, signedWord_false] at hl
    simp only [relOmega, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    exact hl

/-- An `a b a⁻¹ c`-cell has a single dart with a letter `c^{±1}`. -/
lemma eq_of_c {c : D.Cell} (h : D.relator c = relOmega) {x y : D.Dart} (hx : x ∈ D.cellDarts c)
    (hy : y ∈ D.cellDarts c) (hx2 : (D.label x).1 = aGen machine.toSMachine 2)
    (hy2 : (D.label y).1 = aGen machine.toSMachine 2) : x = y := by
  obtain ⟨d₀, d₁, d₂, d₃, he, hlab⟩ := cellDarts_of_relOmega h
  rw [he] at hx hy
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
  rcases hlab with ⟨l₀, l₁, l₂, l₃⟩ | ⟨l₀, l₁, l₂, l₃⟩ <;>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp_all [letter, aLetter, aGen]

/-- **The self-glued cell.** In a diagram of area at most `2` with contour `c`, the cell carrying
the contour edge is an a-cell, and one of its `a`-darts is glued to a dart of the same cell. -/
theorem exists_selfGlued_of_area_le (hA : D.area ≤ 2) :
    ∃ π : D.Cell, D.relator π = relOmega ∧ ∃ d ∈ D.cellDarts π,
      D.label d = letter 0 true ∧ D.pairing.edge d ∈ D.cellDarts π := by
  -- the contour
  have hw := D.contour_label
  obtain ⟨o, ho, hlo⟩ : ∃ o, D.outside = [o] ∧ D.label o = letter 2 true := by
    match hc : D.outside, hw with
    | [o], hw => exact ⟨o, rfl, by simpa using hw⟩
    | [], hw => simp at hw
    | _ :: _ :: _, hw => simp at hw
  have hout : ∀ x, D.label x ≠ letter 2 true → x ∉ D.outside := by
    intro x hx hm
    rw [ho, List.mem_singleton] at hm
    exact hx (hm ▸ hlo)
  have hle : ∀ x, D.label (D.pairing.edge x) = invLetter (D.label x) := D.paired
  -- the cell `π` of the contour edge
  have heo : D.label (D.pairing.edge o) = letter 2 false := by rw [hle, hlo]; rfl
  obtain ⟨π, hπ⟩ := D.exists_cell _ (hout _ (by rw [heo]; simp [letter, aLetter]))
  have hrπ : D.relator π = relOmega := relator_eq_of_mem hπ (Or.inr (by rw [heo]; rfl))
  obtain ⟨d₀, d₁, d₂, d₃, he, hlab⟩ := cellDarts_of_relOmega hrπ
  -- the dart of `π` with letter `a`
  obtain ⟨d, hd, hld⟩ : ∃ d ∈ D.cellDarts π, D.label d = letter 0 true := by
    rcases hlab with ⟨l₀, -⟩ | ⟨-, l₁, -⟩
    · exact ⟨d₀, by rw [he]; simp, l₀⟩
    · exact ⟨d₁, by rw [he]; simp, l₁⟩
  refine ⟨π, hrπ, d, hd, hld, ?_⟩
  have hed : D.label (D.pairing.edge d) = letter 0 false := by rw [hle, hld]; rfl
  obtain ⟨π', hπ'⟩ := D.exists_cell _ (hout _ (by rw [hed]; simp [letter, aLetter]))
  have hrπ' : D.relator π' = relOmega := relator_eq_of_mem hπ' (Or.inl (by rw [hed]; rfl))
  by_cases hne : π' = π
  · exact hne ▸ hπ'
  exfalso
  -- the dart of `π'` with letter `c^{±1}` has no partner
  obtain ⟨e, he', hle'⟩ : ∃ e ∈ D.cellDarts π', (D.label e).1 = aGen machine.toSMachine 2 := by
    obtain ⟨e₀, e₁, e₂, e₃, hee, hlabe⟩ := cellDarts_of_relOmega hrπ'
    rcases hlabe with ⟨-, -, -, l₃⟩ | ⟨l₀, -⟩
    · exact ⟨e₃, by rw [hee]; simp, by rw [l₃]; rfl⟩
    · exact ⟨e₀, by rw [hee]; simp, by rw [l₀]; rfl⟩
  have hlee : (D.label (D.pairing.edge e)).1 = aGen machine.toSMachine 2 := by
    rw [hle]
    exact hle'
  have heo' : D.pairing.edge e ≠ o := by
    intro h
    have h1 : e = D.pairing.edge o := by rw [← h, D.pairing.edge_edge]
    exact hne (D.cell_eq_of_mem _ _ e he' (h1 ▸ hπ))
  have hnot : D.pairing.edge e ∉ D.outside := by
    rw [ho, List.mem_singleton]
    exact heo'
  obtain ⟨π'', hπ''⟩ := D.exists_cell _ hnot
  have hrπ'' : D.relator π'' = relOmega := relator_eq_of_mem hπ'' (Or.inr hlee)
  have hcard : ¬ 2 < Fintype.card D.Cell := by
    have : D.area = Fintype.card D.Cell := rfl
    omega
  rw [Fintype.two_lt_card_iff] at hcard
  by_cases h1 : π'' = π
  · -- then `edge e` is the contour edge's partner, so `e` is the contour edge
    subst h1
    have h2 : D.pairing.edge e = D.pairing.edge o :=
      eq_of_c hrπ'' hπ'' hπ hlee (by rw [heo]; rfl)
    have h3 : e = o := D.pairing.edge.injective h2
    exact D.not_mem_outside π' e he' (by rw [ho, h3]; simp)
  by_cases h2 : π'' = π'
  · -- then `edge e = e`
    subst h2
    have h3 : D.pairing.edge e = e := eq_of_c hrπ' hπ'' he' hlee hle'
    have h4 := congrArg Prod.snd (hle e)
    rw [h3] at h4
    cases hb : (D.label e).2 <;> simp [invLetter, hb] at h4
  · exact hcard ⟨π, π', π'', Ne.symm hne, Ne.symm h1, Ne.symm h2⟩

end Count

/-- **Lemma 8.4 of W25 fails for a-bands of length 0.** There is a diagram of minimal area (so
dipole-free, and reduced in the sense of W20 §2.1) over the disk presentation of `G_Ω` of a
machine, with an a-cell `π` and an a-band of length 0 with both ends on `π`. -/
theorem exists_selfGlued :
    ∃ D : Diagram pres word, (∀ E : Diagram pres word, D.area ≤ E.area) ∧ D.DipoleFree ∧
      ∃ π : D.Cell, IsACell (Ω := omegaSet) D π ∧
        ∃ (cB : Fin 0 → D.Cell) (yB : Fin 1 → D.Dart), IsABand D 0 0 cB yB ∧
          yB 0 ∈ D.cellDarts π ∧ D.pairing.edge (yB (Fin.last 0)) ∈ D.cellDarts π := by
  obtain ⟨D₂, h₂⟩ := exists_area_two
  obtain ⟨D, hD, hDa⟩ := exists_dipoleFree D₂.isNull
  have hmin : ∀ E : Diagram pres word, D.area ≤ E.area := fun E => by
    rw [hDa]
    exact Presentation.area_le E
  obtain ⟨π, hrπ, d, hd, hld, hed⟩ := exists_selfGlued_of_area_le ((hmin D₂).trans h₂)
  refine ⟨D, hmin, hD, π, ⟨omegaElt, Or.inl rfl, by rw [hrπ, omegaWord_omegaElt]⟩,
    Fin.elim0, fun _ => d, ⟨⟨fun _ => ?_, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩, hd, hed⟩
  show (D.label d).1 ∈ aLetters machine.toSMachine 0
  rw [mem_aLetters, hld]
  rfl

/-- The statement of Lemma 8.4 of W25 (Lemma 8.2 of W20) without the hypothesis that the a-band
has positive length is false (compare `BurnsideDehn.SDiagram.no_aBand_two_ends_gΩDisk`). -/
theorem not_no_aBand_two_ends :
    ¬ ∀ (D : Diagram pres word), D.DipoleFree → ∀ π : D.Cell, IsACell (Ω := omegaSet) D π →
      ∀ (a : Fin 3) (n : ℕ) (cB : Fin n → D.Cell) (yB : Fin (n + 1) → D.Dart),
        IsABand D a n cB yB → yB 0 ∈ D.cellDarts π →
          D.pairing.edge (yB (Fin.last n)) ∈ D.cellDarts π → False := by
  intro h
  obtain ⟨D, -, hD, π, hπ, cB, yB, hB, h0, hl⟩ := exists_selfGlued
  exact h D hD π hπ 0 0 cB yB hB h0 hl

end SelfGlue

end SDiagram

end BurnsideDehn
