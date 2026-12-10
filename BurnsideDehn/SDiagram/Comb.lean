/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumRegion
import BurnsideDehn.SDiagram.TightBase

/-!
# Combs, handles and subcombs as subdiagrams

W20 (Wagner, arXiv:2010.05381) §8.5, W25 (Wagner, arXiv:2509.17841) §9.6. A **comb** is an M-minimal
diagram `Γ` with a maximal q-band `Q`, its **handle**, such that `bot(Q)` lies on `∂Γ` and every maximal
θ-band of `Γ` ends at an edge of `bot(Q)`. The **height** of the comb is the number of cells of the
handle and its **basic width** the largest length of the base of a maximal θ-band. A comb is a
**subcomb** of a diagram `Δ` if its handle divides `Δ` into two parts, one of which is the comb.

As for trapezia (`TrapeziumRegion`), a comb inside a diagram `D` is described as the side `side` (without
the exterior face) of a simple closed path of `D` (`CombRegion`); its cells are the cells on that side.
The handle is a q-band of such cells whose two end q-edges and whose side `bot` lie on the contour of
the region; maximal θ-bands of the region are θ-bands of its cells whose two end θ-edges lie on its
contour (`IsMaxTBandIn`), and each of them must end at an edge of `bot(Q)`, in one of its two
orientations. M-minimality is a property of the ambient diagram (`IsMMinimal`; the papers note that
subdiagrams of M-minimal diagrams are M-minimal) and is assumed where it is used.

Tight combs (conditions (C1), (C2) on the bases read toward the handle, `CombRegion.IsTight`) use
`TightBase`; the condition (C2') that the proof of W20 Lemma 8.9 (W25 Lemma 9.21) provides
(`CombRegion.IsStronglyTight`) implies (C2) and bounds the basic width by `K₀`
(`CombRegion.IsStronglyTight.basicWidth_le`), which is the bound W25 §9.7 uses.

Lemmas 9.20 and 9.21 themselves (the weight and a-length inequalities for combs, and the existence of
a tight subcomb) are not proved here; see `README.md`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation MapCut

universe u v w

noncomputable section

namespace SDiagram

open Diagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R}
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w}

variable (S D) in
/-- A **maximal θ-band of a set of cells** `Γ`: a θ-band of positive length of cells of `Γ` whose two
end θ-edges are not shared with cells of `Γ`. -/
def IsMaxTBandIn (Γ : D.Cell → Prop) (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart) :
    Prop :=
  IsTBand D m cT yT ∧ 0 < m ∧ (∀ j, Γ (cT j)) ∧ (∀ c, Γ c → yT 0 ∉ D.cellDarts c) ∧
    ∀ c, Γ c → D.pairing.edge (yT (Fin.last m)) ∉ D.cellDarts c

variable (S D) in
/-- **A comb as a subdiagram** (W20 §8.5, W25 §9.6): the cells on the side `side` of a simple closed
path, with a handle: a q-band `Q` of these cells whose end q-edges and whose side `bot` lie on the
contour of the region, such that every maximal θ-band of the region ends at an edge of `bot(Q)`. -/
structure CombRegion where
  /-- The contour of the comb, a simple closed path. -/
  k : ℕ
  path : Fin k → D.Dart
  simple : SimpleClosedPath D.pairing k path
  /-- The side of the contour where the comb lies. -/
  side : Bool
  ext : ∀ x ∈ D.outside, ¬ OnSide simple side (Sum.inl x)
  /-- The height of the comb: the number of cells of the handle. -/
  len : ℕ
  /-- The cells of the handle. -/
  cell : Fin len → D.Cell
  /-- The q-edges of the handle. -/
  dart : Fin (len + 1) → D.Dart
  handle : IsQBand D len cell dart
  handle_mem : ∀ i, CellOnSide simple side (cell i)
  /-- The handle is a maximal q-band of the comb. -/
  start_free : ∀ c, CellOnSide simple side c → dart 0 ∉ D.cellDarts c
  end_free : ∀ c, CellOnSide simple side c → D.pairing.edge (dart (Fin.last len)) ∉ D.cellDarts c
  /-- The side `bot(Q)` of the handle lying on the contour of the comb. -/
  bot : Bool
  bot_free : ∀ i, ∀ x ∈ sideArc D cell dart bot i, ∀ c, CellOnSide simple side c →
    D.pairing.edge x ∉ D.cellDarts c
  /-- Every maximal θ-band of the comb ends at an edge of `bot(Q)`. -/
  ends : ∀ (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart),
    IsMaxTBandIn S D (CellOnSide simple side) m cT yT →
      (∃ i, yT (Fin.last m) ∈ sideArc D cell dart bot i) ∨
        ∃ i, D.pairing.edge (yT 0) ∈ sideArc D cell dart bot i

namespace CombRegion

variable (Γ : CombRegion S D)

/-- The cells of a comb. -/
def cells : Finset D.Cell := Finset.univ.filter (CellOnSide Γ.simple Γ.side)

lemma mem_cells {c : D.Cell} : c ∈ Γ.cells ↔ CellOnSide Γ.simple Γ.side c := by
  simp [cells]

/-- The subdiagram of the comb. -/
abbrev toDiagram : Diagram P (D.sideWord Γ.path Γ.side) := subdiagram Γ.simple Γ.side Γ.ext

/-- The **height** of a comb: the number of cells of its handle. -/
def height : ℕ := Γ.len

/-- A maximal θ-band of the comb oriented toward the handle: its last θ-edge lies on `bot(Q)`. -/
def IsTowardHandle (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart) : Prop :=
  IsMaxTBandIn S D (CellOnSide Γ.simple Γ.side) m cT yT ∧
    ∃ i, yT (Fin.last m) ∈ sideArc D Γ.cell Γ.dart Γ.bot i

/-- The comb has **basic width** at most `b`: every maximal θ-band has a base of length at most
`b`. -/
def BasicWidthLE (b : ℕ) : Prop :=
  ∀ (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart)
    (h : IsMaxTBandIn S D (CellOnSide Γ.simple Γ.side) m cT yT), (tBase h.1).length ≤ b

/-- The bases of the maximal θ-bands of the comb read toward the handle satisfy `p`. -/
def AllBases (p : List (Fin (S.N + 1) × Bool) → Prop) : Prop :=
  ∀ (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart) (h : Γ.IsTowardHandle m cT yT),
    p (tBase h.1.1)

/-- **Tight combs** (W20 §8.5, W25 §9.6): (C1) some maximal θ-band has a tight base read toward the
handle, and (C2) every maximal θ-band has a tight base or a base without tight prefix. -/
def IsTight : Prop :=
  (∃ (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart) (h : Γ.IsTowardHandle m cT yT),
    TightBase.IsTight (tBase h.1.1)) ∧
  Γ.AllBases fun B => TightBase.IsTight B ∨ ∀ B', B' <+: B → ¬ TightBase.IsTight B'

/-- **Strongly tight combs**: (C1) and (C2') no base read toward the handle has a tight proper
prefix. The proof of W20 Lemma 8.9 (W25 Lemma 9.21) produces such a comb. -/
def IsStronglyTight : Prop :=
  (∃ (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart) (h : Γ.IsTowardHandle m cT yT),
    TightBase.IsTight (tBase h.1.1)) ∧
  Γ.AllBases fun B => ∀ B', B' <+: B → B' ≠ B → ¬ TightBase.IsTight B'

/-- A strongly tight comb is tight. -/
theorem IsStronglyTight.isTight {Γ : CombRegion S D} (h : Γ.IsStronglyTight) : Γ.IsTight := by
  refine ⟨h.1, fun m cT yT hT => ?_⟩
  by_cases ht : TightBase.IsTight (tBase hT.1.1)
  · exact Or.inl ht
  · refine Or.inr fun B' hB' ht' => ?_
    by_cases he : B' = tBase hT.1.1
    · exact ht (he ▸ ht')
    · exact h.2 m cT yT hT B' hB' he ht'

/-- **The bases of a strongly tight comb, read toward the handle, have length at most
`K₀ = 2(N + 1) + 1`**, the number of base letters `Q_i^{±1}` plus one (W25 §9.7 uses this bound for
tight combs; the printed condition (C2) does not give it for words in general, see
`TightBase.not_forall_tight_length_le`). -/
theorem IsStronglyTight.length_le {Γ : CombRegion S D} (h : Γ.IsStronglyTight) {m : ℕ}
    {cT : Fin m → D.Cell} {yT : Fin (m + 1) → D.Dart} (hT : Γ.IsTowardHandle m cT yT) :
    (tBase hT.1.1).length ≤ 2 * (S.N + 1) + 1 := by
  have := TightBase.length_le_of_not_tight_proper_prefix (h.2 m cT yT hT)
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm] using this

/-- A maximal θ-band of a comb read in the other direction: the reverse of a band ending on `bot(Q)`
at its start. -/
def IsAwayFromHandle (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart) : Prop :=
  IsMaxTBandIn S D (CellOnSide Γ.simple Γ.side) m cT yT ∧
    ∃ i, D.pairing.edge (yT 0) ∈ sideArc D Γ.cell Γ.dart Γ.bot i

/-- Every maximal θ-band of a comb is oriented toward the handle or away from it. -/
theorem toward_or_away {m : ℕ} {cT : Fin m → D.Cell} {yT : Fin (m + 1) → D.Dart}
    (h : IsMaxTBandIn S D (CellOnSide Γ.simple Γ.side) m cT yT) :
    Γ.IsTowardHandle m cT yT ∨ Γ.IsAwayFromHandle m cT yT := by
  rcases Γ.ends m cT yT h with h' | h'
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩

/-- **Subcombs** (W20 §8.5, W25 §9.6): a comb of `D` whose handle is a maximal q-band of `D` and
divides `D` into two parts, one of which is the comb: every edge of the contour of the comb lies on
`bot(Q)` or on the contour of `D`. -/
def IsSubcomb : Prop :=
  D.IsMaximal (qLetters S) Γ.len Γ.cell Γ.dart ∧
    ∀ c ∈ Γ.cells, ∀ x ∈ D.cellDarts c, (∀ c' ∈ Γ.cells, D.pairing.edge x ∉ D.cellDarts c') →
      D.pairing.edge x ∈ D.outside ∨ (∃ i, x ∈ sideArc D Γ.cell Γ.dart Γ.bot i) ∨
        x = D.pairing.edge (Γ.dart 0) ∨ x = Γ.dart (Fin.last Γ.len)

variable [DecidableEq Y] in
/-- **Derivative subcombs** (W20 §8.5, W25 §9.6). A comb `Γ'` inside the comb `Γ` whose handle `B` is
a q-band of `Γ` is derivative if, on every maximal θ-band of `Γ` crossing `B` and read toward the
handle `C` of `Γ`, the cells strictly between `B` and `C` are not (θ, q)-cells. -/
def IsDerivative (Γ' : CombRegion S D) : Prop :=
  (∀ c ∈ Γ'.cells, c ∈ Γ.cells) ∧
  ∀ (m : ℕ) (cT : Fin m → D.Cell) (yT : Fin (m + 1) → D.Dart), Γ.IsTowardHandle m cT yT →
    ∀ (j j' : Fin m) (i : Fin Γ'.len) (i' : Fin Γ.len), cT j = Γ'.cell i → cT j' = Γ.cell i' →
      ∀ t : Fin m, j < t → t < j' → ¬ IsTQCell D (cT t)

end CombRegion

end SDiagram

end

end BurnsideDehn
