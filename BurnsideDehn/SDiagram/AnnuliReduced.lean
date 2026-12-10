/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.AnnuliClosed

/-!
# Lemma 7.1 for dipole-free diagrams over `M(S)`

W25 Lemma 7.1 (Wagner, arXiv:2509.17841) and W20 Lemma 6.1 (Wagner, arXiv:2010.05381) for every
dipole-free diagram over `M(S)` (the stand-in for the papers' reduced diagrams), without any
further hypothesis: no θ-, q-, a-, `(θ, q)`- or `(θ, a)`-annuli; a θ-band and a q-band (an a-band)
have at most one common cell; maximal θ- and q-bands start and end on the contour.

The files `AnnuliTheta`, `AnnuliQ`, `AnnuliCross`, `AnnuliA` prove the core steps for dipole-free
diagrams that are connected and have nonempty contour, and derive the statements for minimal
diagrams. Here connectivity comes from `components_of_dipoleFree` (a dipole-free diagram over
`M(S)` has no closed components, `AnnuliClosed`), and a dipole-free diagram over `M(S)` with empty
contour has no darts (`isEmpty_dart_of_dipoleFree`), so the statements hold for it trivially.

## Main results

* `no_tAnnulus_of_dipoleFree'`, `no_qAnnulus_of_dipoleFree'`, `no_aAnnulus_of_dipoleFree'`:
  no θ-, q- and a-annuli.
* `no_crossAnnulus_of_dipoleFree`, `no_crossAnnulusA_of_dipoleFree`: no `(θ, q)`- and
  `(θ, a)`-annuli (without the papers' condition on the corner cells).
* `tBand_qBand_cross_at_most_once_of_dipoleFree`, `tBand_aBand_cross_at_most_once_of_dipoleFree`:
  a θ-band and a q-band (an a-band) have at most one common cell.
* `exists_maximal_tBand_of_dipoleFree`, `exists_maximal_qBand_of_dipoleFree`: every θ-edge
  (q-edge) lies on a maximal θ-band (q-band), which starts and ends on the contour.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-! ### Annuli -/

/-- **No θ-annuli** (W25 Lemma 7.1(5), W20 Lemma 6.1): a dipole-free diagram over `M(S)` has no
θ-annulus. -/
theorem no_tAnnulus_of_dipoleFree' (hD : D.DipoleFree) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsTAnnulus D m cell y := by
  intro hA0
  by_cases ho : D.outside = []
  · exact (isEmpty_dart_of_dipoleFree hD ho).elim (y 0)
  · obtain ⟨m, cell, y, hA, s, hs, hfree⟩ := exists_innermost (components_of_dipoleFree hD ho) ho
      (forall_isBandCell_t (mRels_subset ∅)) ⟨m, cell, y, hA0⟩
    have hnone : ∀ c, ¬ CellInside hA s c := fun c hc => by
      obtain ⟨u, hu, -, -, -, huZ, -⟩ := isBandCell_t_of_mPres (S := S) c
      exact hfree c hc u hu huZ
    exact no_tAnnulus_of_dipoleFree hD hA hs hnone

/-- **No q-annuli** (W25 Lemma 7.1(4), W20 Lemma 6.1): a dipole-free diagram over `M(S)` has no
q-annulus. -/
theorem no_qAnnulus_of_dipoleFree' (hD : D.DipoleFree) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsQAnnulus D m cell y := by
  intro hA0
  by_cases ho : D.outside = []
  · exact (isEmpty_dart_of_dipoleFree hD ho).elim (y 0)
  · obtain ⟨m, cell, y, hA, s, hs, hfree⟩ := exists_innermost (components_of_dipoleFree hD ho) ho
      (forall_isBandCell_q (mRels_subset ∅)) ⟨m, cell, y, hA0⟩
    exact no_qAnnulus_of_dipoleFree hD (no_tAnnulus_of_dipoleFree' hD) hA hs hfree

/-- **No a-annuli** (W25 Lemma 7.1(3), W20 Lemma 6.1): a dipole-free diagram over `M(S)` has no
a-annulus (an a-band consisting of `(θ, a)`-cells, as in the papers). -/
theorem no_aAnnulus_of_dipoleFree' (hD : D.DipoleFree) (a : Y) (m : ℕ) (cell : Fin m → D.Cell)
    (y : Fin (m + 1) → D.Dart) : ¬ IsAAnnulus D a m cell y := by
  intro hA
  by_cases ho : D.outside = []
  · exact (isEmpty_dart_of_dipoleFree hD ho).elim (y 0)
  · exact no_aAnnulus_of_dipoleFree hD (no_tAnnulus_of_dipoleFree' hD)
      (components_of_dipoleFree hD ho) ho hA

/-! ### Crossings -/

/-- **A θ-band and a q-band cross at most once** (W25 Lemma 7.1, W20 Lemma 6.1): in a dipole-free
diagram over `M(S)`, a θ-band and a q-band have at most one common cell. -/
theorem tBand_qBand_cross_at_most_once_of_dipoleFree (hD : D.DipoleFree)
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : IsTBand D m₁ cell₁ y₁) (hB₂ : IsQBand D m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  by_cases ho : D.outside = []
  · exact (isEmpty_cell_of_dipoleFree hD ho).elim (cell₁ i)
  have hconn := components_of_dipoleFree hD ho
  have hnoT := no_tAnnulus_of_dipoleFree' hD
  have hnoQ := no_qAnnulus_of_dipoleFree' hD
  obtain ⟨M, cQ, yQ, i₀, hle, hQ, hQ0, hQl, hcells⟩ :=
    hB₂.exists_extension (forall_isBandCell_q hP) hnoQ
  classical
  by_contra hne
  -- two crossings of the θ-band with `Q`, consecutive along the θ-band
  let Sx : ℕ → Prop := fun n => ∃ a, ∃ (ha : a + n + 1 < m₁),
    (∃ q, cell₁ ⟨a, by omega⟩ = cQ q) ∧ ∃ q, cell₁ ⟨a + n + 1, ha⟩ = cQ q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i'.val - i.val - 1, i.val, by omega, ⟨_, h.trans (hcells j)⟩,
        ⟨_, (congrArg cell₁
          (Fin.ext (by show i.val + (i'.val - i.val - 1) + 1 = i'.val; omega))).trans
          (h'.trans (hcells j'))⟩⟩
    · exact ⟨i.val - i'.val - 1, i'.val, by omega, ⟨_, h'.trans (hcells j')⟩,
        ⟨_, (congrArg cell₁
          (Fin.ext (by show i'.val + (i.val - i'.val - 1) + 1 = i.val; omega))).trans
          (h.trans (hcells j))⟩⟩
  obtain ⟨a, ha, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩ := Nat.find_spec hS
  set n := Nat.find hS with hn
  have hmin : ∀ t, 0 < t → t ≤ n → ∀ ht : a + t < m₁, ∀ q, cell₁ ⟨a + t, ht⟩ ≠ cQ q := by
    intro t ht0 htn ht q hq
    have : Sx (t - 1) := ⟨a, by omega, ⟨ja, hja⟩, ⟨q, by convert hq using 3; omega⟩⟩
    have := Nat.find_min' hS this
    omega
  have hjne : ja ≠ jb := by
    intro hj
    rw [hj, ← hjb] at hja
    have := congrArg Fin.val (hB₁.injective hja)
    simp only at this
    omega
  have hseg := hB₁.segment a (n + 1) (by omega)
  have hs0 : cell₁ ⟨a + ((0 : Fin (n + 1 + 1)) : ℕ), by omega⟩ = cell₁ ⟨a, by omega⟩ :=
    congrArg cell₁ (Fin.ext (by simp))
  have hsl : cell₁ ⟨a + ((Fin.last (n + 1) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
      cell₁ ⟨a + n + 1, ha⟩ :=
    congrArg cell₁ (Fin.ext (by show a + (n + 1) = a + n + 1; omega))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
  · exact no_crossBigon' hD hnoT hconn ho hQ hQ0 hQl hlt hseg (hs0.trans hja)
      (hsl.trans hjb) (fun p hp h1 h2 q => hmin p h1 (by omega) (by omega) q)
  · have hT0 : cell₁ ⟨a + ((Fin.rev (0 : Fin (n + 1 + 1)) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
        cQ jb := by
      rw [← hjb]
      exact congrArg cell₁ (Fin.ext (by show a + (n + 1 + 1 - (0 + 1)) = a + n + 1; omega))
    have hTl : cell₁ ⟨a + ((Fin.rev (Fin.last (n + 1)) : Fin (n + 1 + 1)) : ℕ), by omega⟩ =
        cQ ja := by
      rw [← hja]
      exact congrArg cell₁ (Fin.ext (by show a + (n + 1 + 1 - (n + 1 + 1)) = a; omega))
    exact no_crossBigon' hD hnoT hconn ho hQ hQ0 hQl hlt hseg.reverse hT0 hTl
      (fun p hp h1 h2 q hq => hmin (n + 1 - p) (by omega) (by omega) (by omega) q
        ((congrArg cell₁
          (Fin.ext (by show a + (n + 1 - p) = a + (n + 1 + 1 - (p + 1)); omega))).trans hq))

/-- **No `(θ, q)`-annuli** (W25 Lemma 7.1(1), W20 Lemma 6.1): a dipole-free diagram over `M(S)`
contains no θ-band segment and q-band segment, each of at least two cells, having exactly their
first and last cells in common. No condition on the corner cells is needed. -/
theorem no_crossAnnulus_of_dipoleFree (hD : D.DipoleFree) (m₁ : ℕ) (cell₁ : Fin (m₁ + 2) → D.Cell)
    (y₁ : Fin (m₁ + 3) → D.Dart) (m₂ : ℕ) (cell₂ : Fin (m₂ + 2) → D.Cell)
    (y₂ : Fin (m₂ + 3) → D.Dart) :
    ¬ D.IsCrossAnnulus (tLetters S) (qLetters S) m₁ cell₁ y₁ m₂ cell₂ y₂ := by
  rintro ⟨hB₁, hB₂, hends, -⟩
  have hne : (0 : Fin (m₁ + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rcases hends with ⟨h0, hl⟩ | ⟨h0, hl⟩
  · exact hne (tBand_qBand_cross_at_most_once_of_dipoleFree hD hB₁ hB₂ h0 hl)
  · exact hne (tBand_qBand_cross_at_most_once_of_dipoleFree hD hB₁ hB₂ h0 hl)

/-- **A θ-band and an a-band cross at most once** (W25 Lemma 7.1, W20 Lemma 6.1): in a dipole-free
diagram over `M(S)`, a θ-band and an a-band have at most one common cell. -/
theorem tBand_aBand_cross_at_most_once_of_dipoleFree (hD : D.DipoleFree) {a : Y}
    {m₁ : ℕ} {cell₁ : Fin m₁ → D.Cell} {y₁ : Fin (m₁ + 1) → D.Dart}
    {m₂ : ℕ} {cell₂ : Fin m₂ → D.Cell} {y₂ : Fin (m₂ + 1) → D.Dart}
    (hB₁ : IsTBand D m₁ cell₁ y₁) (hB₂ : IsABand D a m₂ cell₂ y₂)
    {i i' : Fin m₁} {j j' : Fin m₂} (h : cell₁ i = cell₂ j) (h' : cell₁ i' = cell₂ j') :
    i = i' := by
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  by_cases ho : D.outside = []
  · exact (isEmpty_cell_of_dipoleFree hD ho).elim (cell₁ i)
  have hconn := components_of_dipoleFree hD ho
  have hnoT := no_tAnnulus_of_dipoleFree' hD
  obtain ⟨M, cT, yT, i₀, hle, hT, hT0, hTl, hcells⟩ :=
    hB₁.exists_extension (forall_isBandCell_t hP) hnoT
  by_contra hne
  have hjne : j ≠ j' := by
    rintro rfl
    exact hne (hB₁.injective (h.trans h'.symm))
  classical
  -- two crossings of the a-band with `T`, consecutive along the a-band
  let Sx : ℕ → Prop := fun n => ∃ b, ∃ (hb : b + n + 1 < m₂),
    (∃ q, cell₂ ⟨b, by omega⟩ = cT q) ∧ ∃ q, cell₂ ⟨b + n + 1, hb⟩ = cT q
  have hS : ∃ n, Sx n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · exact ⟨j'.val - j.val - 1, j.val, by omega, ⟨_, h.symm.trans (hcells i)⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j.val + (j'.val - j.val - 1) + 1 = j'.val; omega))).trans
          (h'.symm.trans (hcells i'))⟩⟩
    · exact ⟨j.val - j'.val - 1, j'.val, by omega, ⟨_, h'.symm.trans (hcells i')⟩,
        ⟨_, (congrArg cell₂
          (Fin.ext (by show j'.val + (j.val - j'.val - 1) + 1 = j.val; omega))).trans
          (h.symm.trans (hcells i))⟩⟩
  obtain ⟨b, hb, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := Nat.find_spec hS
  set n := Nat.find hS with hn
  have hmin : ∀ t (_ : 0 < t) (_ : t < n + 1) q, cell₂ ⟨b + t, by omega⟩ ≠ cT q := by
    intro t ht0 htn q hq
    have : Sx (t - 1) := ⟨b, by omega, ⟨qa, hqa⟩, ⟨q, by convert hq using 3; omega⟩⟩
    have := Nat.find_min' hS this
    omega
  have hqne : qa ≠ qb := by
    intro hq
    rw [hq, ← hqb] at hqa
    have := congrArg Fin.val (hB₂.1.injective hqa)
    simp only at this
    omega
  have hqa' := qa.isLt
  have hqb' := qb.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqne) with hlt | hlt
  · exact no_crossBigonA hD hnoT hconn ho hT hT0 hTl (q₀ := qa.val)
      (n := qb.val - qa.val - 1) (by omega) hB₂ (j₀ := b) (k := n + 1) (by omega) hb hqa
      (hqb.trans (congrArg cT
        (Fin.ext (by show qb.val = qa.val + (qb.val - qa.val - 1) + 1; omega))))
      hmin
  · have hR0 : (fun i : Fin (M + 1) => D.pairing.edge (yT i.rev)) 0 ∈ D.outside := by
      show D.pairing.edge (yT (Fin.rev 0)) ∈ D.outside
      rw [Fin.rev_zero]
      exact hTl
    have hRl : D.pairing.edge ((fun i : Fin (M + 1) => D.pairing.edge (yT i.rev)) (Fin.last M)) ∈
        D.outside := by
      show D.pairing.edge (D.pairing.edge (yT (Fin.rev (Fin.last M)))) ∈ D.outside
      rw [D.pairing.edge_edge, Fin.rev_last]
      exact hT0
    exact no_crossBigonA hD hnoT hconn ho hT.reverse hR0 hRl
      (q₀ := M - (qa.val + 1)) (n := qa.val - qb.val - 1) (by omega) hB₂ (j₀ := b) (k := n + 1)
      (by omega) hb
      (hqa.trans (congrArg cT (Fin.ext (by show qa.val = M - (M - (qa.val + 1) + 1); omega))))
      (hqb.trans (congrArg cT (Fin.ext
        (by show qb.val = M - (M - (qa.val + 1) + (qa.val - qb.val - 1) + 1 + 1); omega))))
      (fun t h0 h1 q => hmin t h0 h1 q.rev)

/-- **No `(θ, a)`-annuli** (W25 Lemma 7.1(2), W20 Lemma 6.1): a dipole-free diagram over `M(S)`
contains no θ-band segment and a-band segment of `(θ, a)`-cells, each of at least two cells, having
exactly their first and last cells in common. No condition on the corner cells is needed. -/
theorem no_crossAnnulusA_of_dipoleFree (hD : D.DipoleFree) (a : Y) (m₁ : ℕ)
    (cell₁ : Fin (m₁ + 2) → D.Cell) (y₁ : Fin (m₁ + 3) → D.Dart) (m₂ : ℕ)
    (cell₂ : Fin (m₂ + 2) → D.Cell) (y₂ : Fin (m₂ + 3) → D.Dart)
    (hA : ∀ i, IsTACell D (cell₂ i)) :
    ¬ D.IsCrossAnnulus (tLetters S) (aLetters S a) m₁ cell₁ y₁ m₂ cell₂ y₂ := by
  rintro ⟨hB₁, hB₂, hends, -⟩
  have hne : (0 : Fin (m₁ + 2)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rcases hends with ⟨h0, hl⟩ | ⟨h0, hl⟩
  · exact hne (tBand_aBand_cross_at_most_once_of_dipoleFree hD hB₁ ⟨hB₂, hA⟩ h0 hl)
  · exact hne (tBand_aBand_cross_at_most_once_of_dipoleFree hD hB₁ ⟨hB₂, hA⟩ h0 hl)

/-! ### Maximal bands -/

/-- **Maximal θ-bands** (W25 Lemma 7.1, W20 Lemma 6.1): in a dipole-free diagram over `M(S)`, every
θ-edge lies on a maximal θ-band, which starts and ends on the contour. -/
theorem exists_maximal_tBand_of_dipoleFree (hD : D.DipoleFree) {x : D.Dart}
    (hx : D.IsZDart (tLetters S) x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal (tLetters S) m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside :=
  exists_maximal_tBand (mRels_subset ∅) (no_tAnnulus_of_dipoleFree' hD) hx

/-- **Maximal q-bands** (W25 Lemma 7.1, W20 Lemma 6.1): in a dipole-free diagram over `M(S)`, every
q-edge lies on a maximal q-band, which starts and ends on the contour. -/
theorem exists_maximal_qBand_of_dipoleFree (hD : D.DipoleFree) {x : D.Dart}
    (hx : D.IsZDart (qLetters S) x) :
    ∃ (m : ℕ) (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) (i : Fin (m + 1)),
      D.IsMaximal (qLetters S) m cell y ∧ y i = x ∧ y 0 ∈ D.outside ∧
        D.pairing.edge (y (Fin.last m)) ∈ D.outside :=
  exists_maximal_qBand (mRels_subset ∅) (no_qAnnulus_of_dipoleFree' hD) hx

end SDiagram

end

end BurnsideDehn
