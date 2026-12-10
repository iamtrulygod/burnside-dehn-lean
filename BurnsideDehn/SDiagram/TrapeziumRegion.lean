/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Subdiagram
import BurnsideDehn.SDiagram.GWeightConvex
import BurnsideDehn.SDiagram.AnnuliOmegaAnnulus

/-!
# Trapezia and a-trapezia as subdiagrams, and their q-convexity

W25 (Wagner, arXiv:2509.17841) §7.3 and §9.3, W20 (Wagner, arXiv:2010.05381) §6.3 and §8.4. A
trapezium or an a-trapezium `Γ` inside a diagram `Δ` is bounded by a contour `p₁⁻¹ q₁ p₂ q₂⁻¹`: the
`pᵢ` are sides of q-bands of `Γ`, and `q₁`, `q₂` are subpaths of the outer sides of the bottom and
the top θ-bands of `Γ`. An a-trapezium may contain a-cells, so it is not a stack of θ-bands as in
`SpTrapezium` (which describes a whole diagram as a trapezium).

`TrapeziumRegion` describes such a subdiagram by its contour, a simple closed path in `Δ`, and the
side `side` of the path without the exterior face (`Diagram.Subdiagram`); its cells are the cells on
that side (`TrapeziumRegion.cells`). The shape of the contour is recorded through its edges: every
edge of the contour, seen from a cell of `Γ`, lies on a side of a q-band (`p₁`, `p₂`) or on the
outer side of the bottom or top θ-band (`q₁`, `q₂`).

The cells of such a region meet every q-band of `Δ` in an interval (`TrapeziumRegion.isQConvex`):
a q-band leaving and re-entering `Γ` would cross the bottom or the top θ-band twice, against
`IsSPres.anyTBand_qBand_cross_at_most_once`. The abstract form is `isQConvex_of_boundary`: a set of
cells whose q-edges towards the rest of the diagram all lie on the outer sides of two θ-bands. With
`wtG_le_sum_gData_of_convex` this gives W25 Lemma 9.12 for any family of such subdiagrams as special
subdiagrams (`wtG_le_sum_trapezia`); which a-trapezia are special (big or impeding) depends on the
machine and stays a parameter.

## Main results

* `BurnsideDehn.SDiagram.isQConvex_of_boundary`: the cells of a region whose boundary q-edges lie on
  the outer sides of two θ-bands meet every q-band in an interval.
* `BurnsideDehn.SDiagram.TrapeziumRegion.isQConvex`: trapezia and a-trapezia (as subdiagrams) are
  q-convex.
* `BurnsideDehn.SDiagram.wtG_le_sum_trapezia`, `BurnsideDehn.SDiagram.wtG_le_sum_trapezia_capGw`:
  W25 Lemma 9.12 (W20 Lemma 8.10) with special subdiagrams taken from any family of trapezium
  regions.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open Diagram MapCut

/-- A property that holds at `i` and fails at `j > i` changes from true to false somewhere in
between. -/
lemma exists_flip {p : ℕ → Prop} {i j : ℕ} (hij : i < j) (hi : p i) (hj : ¬ p j) :
    ∃ a, i ≤ a ∧ a < j ∧ p a ∧ ¬ p (a + 1) := by
  by_contra h
  push Not at h
  have key : ∀ t, i + t ≤ j → p (i + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hi
    | succ t ih =>
      intro ht
      exact h (i + t) (by omega) (by omega) (ih (by omega))
  exact hj (by simpa [show i + (j - i) = j by omega] using key (j - i) (by omega))

/-- A property that holds at `i` holds on a run starting at `0` or just after a failure. -/
lemma exists_start {p : ℕ → Prop} {i : ℕ} (hi : p i) :
    ∃ e ≤ i, p e ∧ (e = 0 ∨ ¬ p (e - 1)) := by
  induction i with
  | zero => exact ⟨0, le_rfl, hi, Or.inl rfl⟩
  | succ n ih =>
    by_cases h : p n
    · obtain ⟨e, he, hpe, h'⟩ := ih h
      exact ⟨e, by omega, hpe, h'⟩
    · exact ⟨n + 1, le_rfl, hi, Or.inr (by simpa using h)⟩

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {P : Presentation S.Gen} {D : Diagram P w}

/-- **Regions bounded by two θ-bands are q-convex.** Let `Γ` be a set of cells without hubs or disks
(every cell of `Γ` with a q-edge is a q-band cell), and suppose that every q-edge of a cell of `Γ`
whose other side is not a cell of `Γ` lies on the outer side `sT b` of one of two θ-bands `T b`
(`b = false, true`: the bottom and the top of a trapezium). Then `Γ` meets every q-band in an
interval. A q-band that leaves `Γ` and comes back crosses `T false ∪ T true` when it first enters
`Γ`, when it leaves and when it comes back; two of these crossings are on the same θ-band, so they
are the same cell, which would carry both of its q-edges on one side of the θ-band. -/
theorem isQConvex_of_boundary (hP : IsSPres S P) (hD : D.DipoleFree) (Γ : Finset D.Cell)
    {mT : Bool → ℕ} {cT : (b : Bool) → Fin (mT b) → D.Cell}
    {yT : (b : Bool) → Fin (mT b + 1) → D.Dart} (hT : ∀ b, IsTBand D (mT b) (cT b) (yT b))
    (sT : Bool → Bool)
    (hZ : ∀ c ∈ Γ, ∀ x ∈ D.cellDarts c, D.IsZDart (qLetters S) x → D.IsBandCell (qLetters S) c)
    (hbd : ∀ c ∈ Γ, ∀ x ∈ D.cellDarts c, D.IsZDart (qLetters S) x →
      (∀ c' ∈ Γ, D.pairing.edge x ∉ D.cellDarts c') →
        ∃ b j, cT b j = c ∧ x ∈ sideArc D (cT b) (yT b) (sT b) j) :
    IsQConvex D Γ := by
  intro m cell y hB i j k hij hjk hi hk
  by_contra hj
  have hij' : i.val < j.val := by
    refine lt_of_le_of_ne hij fun h => ?_
    have : i = j := Fin.ext h
    subst this
    exact hj hi
  have hjk' : j.val < k.val := by
    refine lt_of_le_of_ne hjk fun h => ?_
    have : j = k := Fin.ext h
    subst this
    exact hj hk
  obtain ⟨N, cB, yB, off, hoff, hMA, hc⟩ :=
    IsBand.exists_maximal_or_annulus (Z := qLetters S) hB
  rcases hMA with hM | hA
  swap
  · exact hP.no_qAnnulus hD _ _ _ hA
  have hQ : IsQBand D N cB yB := hM.1
  let p : ℕ → Prop := fun t => ∃ h : t < N, cB ⟨t, h⟩ ∈ Γ
  have hpi : p (off + i.val) := by
    rw [hc i] at hi
    exact ⟨_, hi⟩
  have hpj : ¬ p (off + j.val) := by
    rintro ⟨h, hh⟩
    apply hj
    rw [hc j]
    exact hh
  have hpk : p (off + k.val) := by
    rw [hc k] at hk
    exact ⟨_, hk⟩
  -- crossing a θ-band twice
  have hcross : ∀ b (j j' : Fin (mT b)) (t t' : ℕ) (ht : t < N) (ht' : t' < N),
      cT b j = cB ⟨t, ht⟩ → cT b j' = cB ⟨t', ht'⟩ → t = t' := by
    intro b j j' t t' ht ht' h h'
    have := hP.anyTBand_qBand_cross_at_most_once hD (hT b) hQ h h'
    subst this
    exact congrArg Fin.val (hQ.injective (h.symm.trans h'))
  -- leaving `Γ`
  have hexit : ∀ a (ha : a + 1 < N), cB ⟨a, by omega⟩ ∈ Γ → ¬ p (a + 1) →
      ∃ b jj, cT b jj = cB ⟨a, by omega⟩ ∧
        yB ⟨a + 1, by omega⟩ ∈ sideArc D (cT b) (yT b) (sT b) jj := by
    intro a ha hca hna
    have hst := hQ.step ⟨a, by omega⟩
    have hst' := hQ.step ⟨a + 1, ha⟩
    refine hbd _ hca _ hst.mem' hst.isZ' fun c' hc' hm => hna ⟨ha, ?_⟩
    have := D.cell_eq_of_mem _ _ _ hm hst'.mem
    rw [← this]
    exact hc'
  -- entering `Γ`
  have hentry : ∀ a (ha : a < N), cB ⟨a, ha⟩ ∈ Γ → (a = 0 ∨ ¬ p (a - 1)) →
      ∃ b jj, cT b jj = cB ⟨a, ha⟩ ∧
        D.pairing.edge (yB ⟨a, by omega⟩) ∈ sideArc D (cT b) (yT b) (sT b) jj := by
    intro a ha hca hna
    have hst := hQ.step ⟨a, ha⟩
    refine hbd _ hca _ hst.mem (isZDart_edge.mpr (hQ.isZ _)) fun c' hc' hm => ?_
    rw [D.pairing.edge_edge] at hm
    rcases a with _ | a
    · rcases hM.start_cases with ho | ⟨c'', hc'', hnb⟩
      · exact D.not_mem_outside _ _ hm ho
      · have := D.cell_eq_of_mem _ _ _ hm hc''
        subst this
        exact hnb (hZ _ hc' _ hm (hQ.isZ _))
    · have hna' : ¬ p a := by
        rcases hna with h | h
        · omega
        · simpa using h
      have hst' := hQ.step ⟨a, by omega⟩
      have := D.cell_eq_of_mem _ _ _ hm hst'.mem'
      exact hna' ⟨by omega, this ▸ hc'⟩
  -- the three crossings
  obtain ⟨a₁, ha₁, ha₁', hpa₁, hna₁⟩ := exists_flip (by omega) hpi hpj
  obtain ⟨a₂, ha₂, ha₂', hna₂, hpa₂⟩ :=
    exists_flip (p := fun t => ¬ p t) (by omega : off + j.val < off + k.val) hpj (not_not.mpr hpk)
  rw [not_not] at hpa₂
  obtain ⟨e, he, hpe, hne⟩ := exists_start hpi
  obtain ⟨hN₁, hca₁⟩ := hpa₁
  obtain ⟨hN₂, hca₂⟩ := hpa₂
  obtain ⟨hNe, hce⟩ := hpe
  obtain ⟨b₁, j₁, hj₁, hx₁⟩ := hexit a₁ (by omega) hca₁ hna₁
  obtain ⟨b₂, j₂, hj₂, -⟩ := hentry (a₂ + 1) hN₂ hca₂ (Or.inr (by simpa using hna₂))
  obtain ⟨b₃, j₃, hj₃, hx₃⟩ := hentry e hNe hce hne
  have h12 : b₁ ≠ b₂ := by
    rintro rfl
    have := hcross b₁ j₁ j₂ a₁ (a₂ + 1) (by omega) hN₂ hj₁ hj₂
    omega
  have h32 : b₃ ≠ b₂ := by
    rintro rfl
    have := hcross b₃ j₃ j₂ e (a₂ + 1) hNe hN₂ hj₃ hj₂
    omega
  have h31 : b₃ = b₁ := by
    revert h12 h32
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp
  subst h31
  have hea : e = a₁ := hcross b₃ j₃ j₁ e a₁ hNe (by omega) hj₃ hj₁
  subst hea
  have hjj : j₃ = j₁ := (hT b₃).injective (hj₃.trans hj₁.symm)
  subst hjj
  have hst := hQ.step ⟨e, hNe⟩
  have hTQ : IsTQCell D (cT b₃ j₃) := by
    rw [hj₃]
    exact hP.isTQCell_of_isBandCell_q hst.isBandCell
  have heq := OneOf.eq_of_mem (IsTBand.oneOf_q_of_isTQCell (hT b₃) hTQ (sT b₃)) hx₃ hx₁
    (isZDart_edge.mpr (hQ.isZ _)) (hQ.isZ _)
  exact hst.ne heq

/-- **Trapezia and a-trapezia as subdiagrams** (W25 §7.3 and §9.3, W20 §6.3 and §8.4). The cells of
the subdiagram are the cells on the side `side` of the simple closed path `path` (its contour
`p₁⁻¹ q₁ p₂ q₂⁻¹`), which does not contain the exterior face. The θ-bands `band false` and
`band true` are its bottom and top θ-bands, with outer sides `outer false` and `outer true`. Every
edge of the contour, seen from a cell of the subdiagram, lies on a side of a q-band (`p₁`, `p₂`) or
on the outer side of the bottom or top θ-band (`q₁`, `q₂`). -/
structure TrapeziumRegion (S : SMachine Q Y R) [DecidableEq Y] {P : Presentation S.Gen}
    {w : Word S.Gen} (D : Diagram P w) where
  /-- The length of the contour. -/
  k : ℕ
  /-- The contour, a simple closed path. -/
  path : Fin k → D.Dart
  simple : SimpleClosedPath D.pairing k path
  /-- The side of the contour where the subdiagram lies. -/
  side : Bool
  ext : ∀ x ∈ D.outside, ¬ OnSide simple side (Sum.inl x)
  /-- The lengths of the bottom (`false`) and top (`true`) θ-bands. -/
  len : Bool → ℕ
  /-- The cells of the bottom and top θ-bands. -/
  cell : (b : Bool) → Fin (len b) → D.Cell
  /-- The θ-edges of the bottom and top θ-bands. -/
  dart : (b : Bool) → Fin (len b + 1) → D.Dart
  band : ∀ b, IsTBand D (len b) (cell b) (dart b)
  /-- The outer sides of the bottom and top θ-bands. -/
  outer : Bool → Bool
  contour : ∀ (i : Fin k) (x : D.Dart), (x = path i ∨ x = D.pairing.edge (path i)) →
    ∀ c, CellOnSide simple side c → x ∈ D.cellDarts c →
      (∃ (m : ℕ) (cq : Fin m → D.Cell) (yq : Fin (m + 1) → D.Dart) (j : Fin m) (t : Bool),
        IsQBand D m cq yq ∧ cq j = c ∧ x ∈ sideArc D cq yq t j) ∨
      ∃ b j, cell b j = c ∧ x ∈ sideArc D (cell b) (dart b) (outer b) j

namespace TrapeziumRegion

variable (T : TrapeziumRegion S D)

/-- The cells of a trapezium region. -/
def cells : Finset D.Cell := Finset.univ.filter (CellOnSide T.simple T.side)

lemma mem_cells {c : D.Cell} : c ∈ T.cells ↔ CellOnSide T.simple T.side c := by
  simp [cells]

/-- The region has no hubs and no disks: its cells with q-edges are q-band cells. -/
def NoHub : Prop :=
  ∀ c ∈ T.cells, ∀ x ∈ D.cellDarts c, D.IsZDart (qLetters S) x → D.IsBandCell (qLetters S) c

/-- A q-edge of a cell of a trapezium region whose other side is not in the region lies on the
outer side of the bottom or top θ-band. -/
theorem boundary_q {c : D.Cell} (hc : c ∈ T.cells) {x : D.Dart} (hx : x ∈ D.cellDarts c)
    (hxq : D.IsZDart (qLetters S) x) (hno : ∀ c' ∈ T.cells, D.pairing.edge x ∉ D.cellDarts c') :
    ∃ b j, T.cell b j = c ∧ x ∈ sideArc D (T.cell b) (T.dart b) (T.outer b) j := by
  have hcs : CellOnSide T.simple T.side c := (T.mem_cells).mp hc
  have hxs : OnSide T.simple T.side (Sum.inl x) := hcs x hx
  have hpath : ∃ i, x = T.path i ∨ x = D.pairing.edge (T.path i) := by
    rcases dart_cases (M := D.pairing) (g := T.path) x with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨hg, he⟩
    · exact ⟨i, Or.inl hi.symm⟩
    · exact ⟨i, Or.inr hi.symm⟩
    · exfalso
      have h1 : OnSide T.simple T.side (Sum.inl (D.pairing.edge x)) := by
        have := (onSide_edge T.simple T.side (Sum.inl x)).mpr hxs
        rwa [cut_edge, cutEdge_inl_other hg he] at this
      by_cases ho : D.pairing.edge x ∈ D.outside
      · exact T.ext _ ho h1
      · obtain ⟨c', hc'⟩ := D.exists_cell _ ho
        exact hno c' ((T.mem_cells).mpr (cellOnSide_of_mem T.simple hc' h1)) hc'
  obtain ⟨i, hi⟩ := hpath
  rcases T.contour i x hi c hcs hx with ⟨m, cq, yq, j, t, hq, hcj, hxa⟩ | h
  · exfalso
    subst hcj
    obtain ⟨hm, h1, h2⟩ := hq.mem_sideArc hxa
    rcases (hq.step j).only x hm hxq with h | h
    · exact h1 h
    · exact h2 h
  · exact h

/-- **Trapezia and a-trapezia are q-convex**: in a dipole-free diagram over an `IsSPres`
presentation, the cells of a trapezium region without hubs and disks meet every q-band in an
interval. -/
theorem isQConvex (hP : IsSPres S P) (hD : D.DipoleFree) (hZ : T.NoHub) : IsQConvex D T.cells :=
  isQConvex_of_boundary hP hD T.cells T.band T.outer hZ fun _ hc _ hx hxq hno =>
    T.boundary_q hc hx hxq hno

/-- Over `M_Ω(S)` every trapezium region is without hubs and disks. -/
theorem noHub_of_mΩ {Ω : Set (FreeGroup Y)} (hP : P.rels ⊆ mΩRels S Ω) : T.NoHub :=
  fun c _ x hx hxq => forall_isBandCell_q hP c x hx hxq

/-- **Trapezia and a-trapezia in diagrams over `M_Ω(S)` are q-convex.** -/
theorem isQConvex_mΩ {Ω : Set (FreeGroup Y)} (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree) :
    IsQConvex D T.cells :=
  T.isQConvex (isSPres_of_subset hP) hD (T.noHub_of_mΩ hP)

end TrapeziumRegion

/-- **W25 Lemma 9.12 (W20 Lemma 8.10) for special trapezium regions.** In a dipole-free diagram over
an `IsSPres` presentation, take as special subdiagrams the cell sets of the trapezium regions
satisfying `Spec` (in the papers: big and impeding a-trapezia, a machine-specific choice), without
hubs and disks, with nonnegative G-weights `gw`. If every cell of `U` lies in one of the `Ui i ⊆ U`
and any two of the `Ui` meet, if at all, in the cells of a q-band, then
`wt_G(U) ≤ ∑ᵢ wt_G(Ui i)`. -/
theorem wtG_le_sum_trapezia {δ C₁ : ℝ} {f₂ : ℝ → ℝ} (hC : 0 ≤ C₁)
    (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) (hP : IsSPres S P) (hD : D.DipoleFree)
    [DecidableEq D.Cell] (Spec : TrapeziumRegion S D → Prop) (hZ : ∀ T, Spec T → T.NoHub)
    {gw : Finset D.Cell → ℝ} (hgw : ∀ T, Spec T → 0 ≤ gw T.cells)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset D.Cell) (Ui : ι → Finset D.Cell)
    (hsub : ∀ i, Ui i ⊆ U) (hcov : ∀ c ∈ U, ∃ i, c ∈ Ui i)
    (hint : ∀ i j, i ≠ j → (Ui i ∩ Ui j).Nonempty → IsQBandCells D (Ui i ∩ Ui j)) :
    (gData δ C₁ f₂ D (fun s => ∃ T, Spec T ∧ T.cells = s) gw).wtG U ≤
      ∑ i, (gData δ C₁ f₂ D (fun s => ∃ T, Spec T ∧ T.cells = s) gw).wtG (Ui i) := by
  refine wtG_le_sum_gData_of_convex hC hf hf0 D ?_ ?_ U Ui hsub hcov hint
  · rintro s ⟨T, hT, rfl⟩
    exact hgw T hT
  · rintro s ⟨T, hT, rfl⟩
    exact T.isQConvex hP hD (hZ T hT)

/-- **W25 Lemma 9.12 (W20 Lemma 8.10) for special a-trapezia over `M_Ω(S)`**, with the papers'
G-weight `min(wt(Γ)/2, B(Γ))` of a special subdiagram `Γ` (`GWeight.capGw`) for any nonnegative
bound `B`: the only remaining parameters are which trapezium regions are special and the bound. -/
theorem wtG_le_sum_trapezia_capGw {δ C₁ : ℝ} {f₂ : ℝ → ℝ} (hC : 0 ≤ C₁)
    (hf : MonotoneOn f₂ (Set.Ici 0)) (hf0 : 0 ≤ f₂ 0) {Ω : Set (FreeGroup Y)}
    (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree) [DecidableEq D.Cell]
    (Spec : TrapeziumRegion S D → Prop) {B : Finset D.Cell → ℝ} (hB : ∀ s, 0 ≤ B s)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset D.Cell) (Ui : ι → Finset D.Cell)
    (hsub : ∀ i, Ui i ⊆ U) (hcov : ∀ c ∈ U, ∃ i, c ∈ Ui i)
    (hint : ∀ i j, i ≠ j → (Ui i ∩ Ui j).Nonempty → IsQBandCells D (Ui i ∩ Ui j)) :
    (gData δ C₁ f₂ D (fun s => ∃ T, Spec T ∧ T.cells = s)
        (GWeight.capGw (fun c => relWt S δ C₁ f₂ (D.relator c)) B)).wtG U ≤
      ∑ i, (gData δ C₁ f₂ D (fun s => ∃ T, Spec T ∧ T.cells = s)
        (GWeight.capGw (fun c => relWt S δ C₁ f₂ (D.relator c)) B)).wtG (Ui i) :=
  wtG_le_sum_trapezia hC hf hf0 (isSPres_of_subset hP) hD Spec (fun T _ => T.noHub_of_mΩ hP)
    (fun _ _ => GWeight.capGw_nonneg (fun _ => relWt_nonneg hC hf hf0 _) (hB _)) U Ui hsub hcov hint

end SDiagram

end

end BurnsideDehn
