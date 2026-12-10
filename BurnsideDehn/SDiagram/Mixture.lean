/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Mixture
import BurnsideDehn.SDiagram.Length

/-!
# The mixture of a diagram

The mixture `μ(Δ)` of a diagram over a group associated with an S-machine (W25 §8.3, W20 §7.3,
where W25 is Wagner, arXiv:2509.17841, and W20 is Wagner, arXiv:2010.05381): write the contour
`∂Δ` around a circle `O`, put a white bead on each θ-edge and a black bead on each q-edge (none on
the a-edges); then `μ(Δ) = μ_J(O)`, the `J`-mixture of the necklace `O`
(`BurnsideDehn.Necklace.mixture`).

The necklace depends only on the contour label (`necklace_eq_wordNecklace`), not on where the
contour starts (`wordNecklace_rotate`), and reading the contour in the other direction reverses the
necklace (`wordNecklace_invRev`), which does not change the mixture (`mixture_invRev`): so the
orientation conventions for contours do not matter here.

## Main definitions

* `SDiagram.beadOf`: the bead of a letter.
* `SDiagram.wordNecklace`: the necklace of a word read around a circle.
* `SDiagram.necklace`, `SDiagram.mixture`: the necklace and the mixture `μ(Δ)` of a diagram.

## Main results

* `SDiagram.whites_necklace`, `SDiagram.blacks_necklace`: the necklace has one white bead for each
  θ-edge and one black bead for each q-edge of the contour.
* `SDiagram.mixture_le`: W25 Lemma 8.5 (1) for diagrams, `μ(Δ) ≤ J (x² - x)` where `x` is the
  number of θ-edges of `∂Δ`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

namespace SDiagram

variable {Q : Type u} {Y : Type v} {R : Type w} (S : SMachine Q Y R)

/-- The bead of a letter (W25 §8.3): white for a θ-letter, black for a q-letter, none for an
a-letter. -/
def beadOf (p : S.Gen × Bool) : Option Bead :=
  if isT S p.1 = true then some Bead.white else if isQ S p.1 = true then some Bead.black else none

/-- The necklace of a word: the word written around a circle, with a white bead at each θ-letter
and a black bead at each q-letter. -/
def wordNecklace (w : Word S.Gen) : Necklace := (w.filterMap (beadOf S) : List Bead)

variable {S}

/-- The necklace of a diagram (W25 §8.3): the circle `O` partitioned into arcs labelled by the edges
of the contour `∂Δ`, with a white bead at the midpoint of each arc of a θ-edge and a black bead at
the midpoint of each arc of a q-edge. -/
def necklace {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w) : Necklace :=
  ((D.outside.map D.label).filterMap (beadOf S) : List Bead)

/-- The mixture `μ(Δ) = μ_J(O)` of a diagram, `O` its necklace (W25 §8.3, W20 §7.3). -/
def mixture (J : ℕ) {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w) : ℕ :=
  (necklace D).mixture J

/-- The necklace of a diagram is the necklace of its contour label. -/
theorem necklace_eq_wordNecklace {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w) :
    necklace D = wordNecklace S w := by
  rw [necklace, D.contour_label]
  rfl

theorem mixture_eq {P : Presentation S.Gen} {w : Word S.Gen} (J : ℕ) (D : Diagram P w) :
    mixture J D = (wordNecklace S w).mixture J := by
  rw [mixture, necklace_eq_wordNecklace]

lemma count_white_filterMap (w : Word S.Gen) :
    (w.filterMap (beadOf S)).count Bead.white = tCount S w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [tCount, List.countP_cons] at ih ⊢
    rw [← ih]
    rcases p with ⟨q | a | t, b⟩ <;> simp [beadOf, isT, isQ]

lemma count_black_filterMap (w : Word S.Gen) :
    (w.filterMap (beadOf S)).count Bead.black = w.countP (fun p => isQ S p.1) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.countP_cons, ← ih]
    rcases p with ⟨q | a | t, b⟩ <;> simp [beadOf, isT, isQ]

/-- The white beads of the necklace of a word are its θ-letters. -/
theorem whites_wordNecklace (w : Word S.Gen) : (wordNecklace S w).whites = tCount S w :=
  count_white_filterMap w

/-- The black beads of the necklace of a word are its q-letters. -/
theorem blacks_wordNecklace (w : Word S.Gen) :
    (wordNecklace S w).blacks = w.countP (fun p => isQ S p.1) :=
  count_black_filterMap w

/-- The necklace of a diagram has one white bead for each θ-edge of the contour. -/
theorem whites_necklace {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w) :
    (necklace D).whites = D.outside.countP (fun x => isT S (D.label x).1) := by
  rw [necklace, ← tCount_map_label]
  exact count_white_filterMap _

/-- The necklace of a diagram has one black bead for each q-edge of the contour. -/
theorem blacks_necklace {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w) :
    (necklace D).blacks = D.outside.countP (fun x => isQ S (D.label x).1) := by
  rw [necklace]
  change ((D.outside.map D.label).filterMap (beadOf S)).count Bead.black = _
  rw [count_black_filterMap, List.countP_map]
  rfl

/-- The necklace of a word does not depend on where the word starts around the circle. -/
theorem wordNecklace_rotate (w : Word S.Gen) (k : ℕ) :
    wordNecklace S (w.rotate k) = wordNecklace S w := by
  unfold wordNecklace
  rw [Cycle.coe_eq_coe, List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  conv_rhs => rw [← List.take_append_drop (k % w.length) w, List.filterMap_append]
  exact List.isRotated_append

lemma filterMap_beadOf_invRev (w : Word S.Gen) :
    (FreeGroup.invRev w).filterMap (beadOf S) = (w.filterMap (beadOf S)).reverse := by
  rw [FreeGroup.invRev, List.filterMap_reverse, List.filterMap_map]
  rfl

/-- Reading a word backwards reverses its necklace. -/
theorem wordNecklace_invRev (w : Word S.Gen) :
    wordNecklace S (FreeGroup.invRev w) = (wordNecklace S w).reverse := by
  unfold wordNecklace
  rw [Cycle.reverse_coe, filterMap_beadOf_invRev]

/-- The mixture of a word does not depend on the direction in which it is read. -/
theorem mixture_invRev (J : ℕ) (w : Word S.Gen) :
    (wordNecklace S (FreeGroup.invRev w)).mixture J = (wordNecklace S w).mixture J := by
  rw [wordNecklace_invRev, Necklace.mixture_reverse]

/-- **W25 Lemma 8.5 (1)** for diagrams (W20 Lemma 7.3 (a)): `μ(Δ) ≤ J (x² - x)`, where `x` is the
number of θ-edges of the contour `∂Δ`. -/
theorem mixture_le (J : ℕ) {P : Presentation S.Gen} {w : Word S.Gen} (D : Diagram P w) :
    mixture J D ≤ J * ((D.outside.countP fun x => isT S (D.label x).1) ^ 2 -
      D.outside.countP fun x => isT S (D.label x).1) := by
  rw [← whites_necklace]
  exact Necklace.mixture_le J _

end SDiagram

end BurnsideDehn
