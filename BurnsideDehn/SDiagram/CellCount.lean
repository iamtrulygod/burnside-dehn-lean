/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Dipole
import BurnsideDehn.Diagram.Paste

/-!
# Counting cells by their relators

The signatures of W20 (Wagner, arXiv:2010.05381) §9.1 and W25 (Wagner, arXiv:2509.17841) §10.1 count
the cells of a diagram of each kind (disks, (θ, t)-cells, (θ, q)-cells, a-cells). The kind of a cell
depends only on its relator, so this file counts the cells whose relator satisfies a predicate `p`
(`Diagram.cellCount`) and follows the counts through the two operations the papers use:

* removing a dipole ("making the necessary cancellations") removes two cells and keeps the others
  with their relators (`Diagram.IsDipole.exists_remove`, a version of
  `Diagram.IsDipole.exists_area_add_two` that records the cells), so no count goes up and every
  diagram can be made dipole-free without raising any count (`Diagram.exists_dipoleFree_le`);
* cutting out the subdiagram on one side of a simple closed path and pasting in a diagram `E` with
  the same contour label changes every count by `cellCount E p - cellCount Γ p`
  (`Diagram.exists_paste_cellCount`).

## Main results

* `BurnsideDehn.Diagram.exists_dipoleFree_le`: a dipole-free diagram with the same contour label,
  no larger counts and no larger area.
* `BurnsideDehn.Diagram.exists_paste_cellCount`: cut-and-paste with all counts.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm MapCut

universe u
variable {X : Type u}

noncomputable section

namespace Diagram
variable {P : Presentation X} {w : Word X}

/-- The number of cells of `D` whose relator satisfies `p`. -/
def cellCount (D : Diagram P w) (p : Word X → Prop) : ℕ :=
  Nat.card {c : D.Cell // p (D.relator c)}

lemma cellCount_le_area (D : Diagram P w) (p : Word X → Prop) : D.cellCount p ≤ D.area := by
  rw [cellCount, area, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

lemma cellCount_true (D : Diagram P w) : D.cellCount (fun _ => True) = D.area := by
  rw [cellCount, area, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)

lemma cellCount_eq_zero (D : Diagram P w) {p : Word X → Prop} :
    D.cellCount p = 0 ↔ ∀ c, ¬ p (D.relator c) := by
  classical
  rw [cellCount, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  exact ⟨fun h c hc => h.false ⟨c, hc⟩, fun h => ⟨fun c => h c.1 c.2⟩⟩

lemma cellCount_mono (D : Diagram P w) {p q : Word X → Prop} (h : ∀ r, p r → q r) :
    D.cellCount p ≤ D.cellCount q :=
  Nat.card_le_card_of_injective (fun c => ⟨c.1, h _ c.2⟩) fun _ _ hab => by
    simp only [Subtype.mk.injEq] at hab
    exact Subtype.ext hab

variable {D : Diagram P w}

/-- **Removing a dipole, with its cells**: the same contour label, and the cells of `D` other than
`c₁` and `c₂`, with their relators. This is the construction of `IsDipole.exists_area_add_two`. -/
theorem IsDipole.exists_remove {c₁ c₂ : D.Cell} {d : D.Dart} (h : D.IsDipole c₁ c₂ d) :
    ∃ E : Diagram P w, ∃ e : E.Cell ≃ {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂},
      ∀ c, E.relator c = D.relator (e c).1 := by
  classical
  obtain ⟨hne, hm1, hm2, hlen, hmir⟩ := h
  set f := D.pairing.face with hfdef
  set d' := D.pairing.edge d with hd'
  set xs := D.cellDarts c₁ with hxs
  set ys := (D.cellDarts c₂).reverse with hys
  set n := xs.length with hn
  have hxb : IsBoundary f xs := D.cellDarts_isBoundary c₁
  have hyb : IsBoundary f⁻¹ ys := (D.cellDarts_isBoundary c₂).reverse
  have hyl : ys.length = n := by
    rw [hys, List.length_reverse]
    exact hlen.symm
  obtain ⟨i₀, hi₀, hdi⟩ := List.getElem_of_mem hm1
  obtain ⟨j₀, hj₀, hdj⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm2 : d' ∈ ys)
  have hn0 : 0 < n := by omega
  -- the two faces, parametrized by `Fin n`
  let a : Fin n → D.Dart := fun i => (f ^ (i : ℕ)) d
  let b : Fin n → D.Dart := fun i => (f⁻¹ ^ (i : ℕ)) d'
  have ha : ∀ k : ℕ, (f ^ k) d = xs[(i₀ + k) % n]'(Nat.mod_lt _ hn0) := by
    intro k
    rw [← hdi, isBoundary_pow_apply_getElem hxb]
  have hb : ∀ k : ℕ, (f⁻¹ ^ k) d' = ys[(j₀ + k) % n]'(by rw [hyl]; exact Nat.mod_lt _ hn0) := by
    intro k
    rw [← hdj, isBoundary_pow_apply_getElem hyb]
    simp only [hyl]
  have ha_mem : ∀ i, a i ∈ xs := fun i => by simp only [a, ha]; exact List.getElem_mem _
  have hb_mem : ∀ i, b i ∈ D.cellDarts c₂ := fun i => by
    simp only [b, hb]; exact List.mem_reverse.mp (List.getElem_mem _)
  have hF : PictureMap.OppositeFaces f (finRotate n) a b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, finRotate_sameCycle⟩
    · intro i j hij
      simp only [a, ha] at hij
      exact Fin.ext (mod_inj_of_lt i.isLt j.isLt ((List.Nodup.getElem_inj_iff hxb.nodup).mp hij))
    · intro i j hij
      simp only [b, hb] at hij
      exact Fin.ext (mod_inj_of_lt i.isLt j.isLt ((List.Nodup.getElem_inj_iff hyb.nodup).mp hij))
    · intro i j hij
      exact hne (D.cell_eq_of_mem c₁ c₂ _ (ha_mem i) (hij ▸ hb_mem j))
    · intro i
      simp only [a]
      rw [← Perm.mul_apply, ← pow_succ', ha, ha, val_finRotate]
      simp only [Nat.add_mod_mod]
    · intro i
      simp only [b]
      have h1 : (f⁻¹ ^ ((finRotate n i : ℕ))) d' = f⁻¹ ((f⁻¹ ^ (i : ℕ)) d') := by
        have h2 : f⁻¹ ((f⁻¹ ^ (i : ℕ)) d') = (f⁻¹ ^ ((i : ℕ) + 1)) d' := by
          rw [pow_succ', Perm.mul_apply]
        rw [h2, hb, hb, val_finRotate]
        simp only [Nat.add_mod_mod]
      rw [h1, Perm.inv_def, Equiv.apply_symm_apply]
  obtain ⟨N, hNf, hNr, hNg, -, hNab⟩ := D.pairing.isolate_dipole hF ⟨0, hn0⟩
    (by
      show D.pairing.edge ((f ^ 0) d) = (f⁻¹ ^ 0) d'
      simp only [pow_zero, Perm.one_apply]
      rfl) D.respects D.genusZero invLetter_invLetter (fun i => hmir i)
  -- every side of the two cells is an `a i` or a `b i`
  have hxa : ∀ x ∈ xs, ∃ i, a i = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    refine ⟨⟨(k + n - i₀) % n, Nat.mod_lt _ hn0⟩, ?_⟩
    simp only [a, ha]
    congr 1
    rw [Nat.add_mod_mod, show i₀ + (k + n - i₀) = k + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  have hyb' : ∀ y ∈ D.cellDarts c₂, ∃ i, b i = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr hy : y ∈ ys)
    rw [hyl] at hk
    refine ⟨⟨(k + n - j₀) % n, Nat.mod_lt _ hn0⟩, ?_⟩
    simp only [b, hb]
    congr 1
    have hj₀' : j₀ < n := by rw [← hyl]; exact hj₀
    rw [Nat.add_mod_mod, show j₀ + (k + n - j₀) = k + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  let Q : D.Dart → Prop := fun x => x ∉ xs ∧ x ∉ D.cellDarts c₂
  have hQf : ∀ x, Q (N.face x) ↔ Q x := by
    intro x
    rw [hNf, ← hfdef]
    have h1 : ∀ zs : List D.Dart, IsBoundary f zs → (f x ∈ zs ↔ x ∈ zs) := fun zs hz =>
      ⟨fun hm => hz.mem_of_sameCycle hm (SameCycle.refl f x).apply_left, hz.invariant⟩
    simp only [Q, h1 xs hxb, h1 _ (D.cellDarts_isBoundary c₂)]
  have hNba : ∀ i, N.edge (b i) = a i := fun i => by rw [← hNab i, N.edge_edge]
  have hQe : ∀ x, Q (N.edge x) ↔ Q x := by
    have h1 : ∀ x, Q x → Q (N.edge x) := by
      intro x hx
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨i, hi⟩ := hxa _ hm
        apply hx.2
        rw [← N.edge_edge x, ← hi, hNab]
        exact hb_mem i
      · obtain ⟨i, hi⟩ := hyb' _ hm
        apply hx.1
        rw [← N.edge_edge x, ← hi, hNba]
        exact ha_mem i
    intro x
    refine ⟨fun hx => ?_, h1 x⟩
    have := h1 _ hx
    rwa [N.edge_edge] at this
  have hout : ∀ x ∈ D.outside, Q x := fun x hx =>
    ⟨fun hm => D.not_mem_outside c₁ x hm hx, fun hm => D.not_mem_outside c₂ x hm hx⟩
  have hcellQ : ∀ c : {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂}, ∀ x ∈ D.cellDarts c.1, Q x :=
    fun c x hx => ⟨fun hm => c.2.1 (D.cell_eq_of_mem _ _ x hx hm),
      fun hm => c.2.2 (D.cell_eq_of_mem _ _ x hx hm)⟩
  let M := N.restrict Q hQf hQe
  have hMf : ∀ (zs : List D.Dart) (hz : ∀ x ∈ zs, Q x), IsBoundary f zs →
      IsBoundary M.face (zs.attachWith Q hz) := fun zs hz hzb =>
    hzb.lift hz M.face (fun x _ => by
      change N.face x = f x
      rw [hNf])
  let E : Diagram P w :=
    { Dart := {x // Q x}
      pairing := M
      genusZero := by convert N.restrict_genusZero Q hNg hQf hQe
      label := D.label ∘ Subtype.val
      paired := fun x => hNr.2 x.val
      outside := D.outside.attachWith Q hout
      boundary := hMf _ hout D.boundary
      word := (List.attachWith_map_val hout).trans D.contour_label
      interior := interior_of_cells (P := P)
        (fun c : {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂} => (D.cellDarts c.1).attachWith Q (hcellQ c))
        (fun c => hMf _ _ (D.cellDarts_isBoundary c.1))
        (by
          intro x hx
          have hxo : x.val ∉ D.outside := fun hm => hx ((List.mem_attachWith _ x).mpr hm)
          obtain ⟨c, hc⟩ := D.exists_cell x.val hxo
          refine ⟨⟨c, fun he => x.2.1 (show x.val ∈ D.cellDarts c₁ from he ▸ hc),
            fun he => x.2.2 (show x.val ∈ D.cellDarts c₂ from he ▸ hc)⟩, ?_⟩
          exact (List.mem_attachWith _ x).mpr hc)
        (fun c => D.relator c.1) (fun c => D.relator_mem c.1) (fun c => D.inverted c.1)
        (fun c => by
          simpa only [Function.comp_def, List.attachWith_map_val] using D.cellLabel_eq' c.1)
      Cell := {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂}
      cellDarts := fun c => (D.cellDarts c.1).attachWith Q (hcellQ c)
      cellDarts_isBoundary := fun c => hMf _ _ (D.cellDarts_isBoundary c.1)
      cellDarts_ne_nil := fun c hc => by
        apply D.cellDarts_ne_nil c.1
        have h' := congrArg List.length hc
        simp only [List.length_attachWith, List.length_nil] at h'
        exact List.eq_nil_of_length_eq_zero h'
      not_mem_outside := fun c x hx ho =>
        D.not_mem_outside c.1 x.val ((List.mem_attachWith _ x).mp hx)
          ((List.mem_attachWith _ x).mp ho)
      exists_cell := by
        intro x hx
        have hxo : x.val ∉ D.outside := fun hm => hx ((List.mem_attachWith _ x).mpr hm)
        obtain ⟨c, hc⟩ := D.exists_cell x.val hxo
        refine ⟨⟨c, fun he => x.2.1 (show x.val ∈ D.cellDarts c₁ from he ▸ hc),
            fun he => x.2.2 (show x.val ∈ D.cellDarts c₂ from he ▸ hc)⟩, ?_⟩
        exact (List.mem_attachWith _ x).mpr hc
      cell_eq_of_mem := fun c c' x hx hx' => Subtype.ext (D.cell_eq_of_mem c.1 c'.1 x.val
        ((List.mem_attachWith _ x).mp hx) ((List.mem_attachWith _ x).mp hx'))
      relator := fun c => D.relator c.1
      relator_mem := fun c => D.relator_mem c.1
      inverted := fun c => D.inverted c.1
      cellLabel_eq' := fun c => by
        simpa only [Function.comp_def, List.attachWith_map_val] using D.cellLabel_eq' c.1 }
  exact ⟨E, Equiv.refl _, fun _ => rfl⟩

/-- Removing a dipole lowers the area by `2` and no count goes up. -/
theorem IsDipole.exists_remove_le {c₁ c₂ : D.Cell} {d : D.Dart} (h : D.IsDipole c₁ c₂ d) :
    ∃ E : Diagram P w, E.area + 2 = D.area ∧ ∀ p, E.cellCount p ≤ D.cellCount p := by
  classical
  obtain ⟨E, e, he⟩ := h.exists_remove
  refine ⟨E, ?_, fun p => ?_⟩
  · have h1 : E.area = Fintype.card {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂} := Fintype.card_congr e
    have hc : Fintype.card {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂} + 2 = D.area := by
      rw [Fintype.card_subtype, area]
      have hne := h.ne
      have hsub : (Finset.univ.filter fun c : D.Cell => c ≠ c₁ ∧ c ≠ c₂) =
          (Finset.univ.erase c₁).erase c₂ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        tauto
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have h2' : 2 ≤ Fintype.card D.Cell := by
        have := Finset.card_le_univ ({c₁, c₂} : Finset D.Cell)
        rwa [Finset.card_pair hne] at this
      omega
    omega
  · rw [cellCount, cellCount]
    exact Nat.card_le_card_of_injective (fun c => ⟨(e c.1).1, by rw [← he]; exact c.2⟩)
      fun a b hab => by
        simp only [Subtype.mk.injEq] at hab
        exact Subtype.ext (e.injective (Subtype.ext hab))

/-- **Making the necessary cancellations**: every diagram can be turned into a dipole-free diagram
with the same contour label, no larger area and no larger count of cells of any kind. -/
theorem exists_dipoleFree_le (D : Diagram P w) :
    ∃ E : Diagram P w, E.DipoleFree ∧ E.area ≤ D.area ∧ ∀ p, E.cellCount p ≤ D.cellCount p := by
  suffices key : ∀ n, ∀ D : Diagram P w, D.area ≤ n →
      ∃ E : Diagram P w, E.DipoleFree ∧ E.area ≤ D.area ∧ ∀ p, E.cellCount p ≤ D.cellCount p from
    key _ D le_rfl
  intro n
  induction n with
  | zero =>
    intro D hD
    by_cases hdf : D.DipoleFree
    · exact ⟨D, hdf, le_rfl, fun _ => le_rfl⟩
    · simp only [DipoleFree, not_forall, not_not] at hdf
      obtain ⟨c₁, c₂, d, h⟩ := hdf
      obtain ⟨E, hE, -⟩ := h.exists_remove_le
      omega
  | succ n ih =>
    intro D hD
    by_cases hdf : D.DipoleFree
    · exact ⟨D, hdf, le_rfl, fun _ => le_rfl⟩
    · simp only [DipoleFree, not_forall, not_not] at hdf
      obtain ⟨c₁, c₂, d, h⟩ := hdf
      obtain ⟨E, hE, hc⟩ := h.exists_remove_le
      obtain ⟨F, hF, hFa, hFc⟩ := ih E (by omega)
      exact ⟨F, hF, by omega, fun p => (hFc p).trans (hc p)⟩

section Paste

variable {k : ℕ} {g : Fin k → D.Dart} (hγ : SimpleClosedPath D.pairing k g) (s : Bool)
  (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x))

/-- The number of cells on side `s` of a simple closed path whose relator satisfies `p`: the count
of the subdiagram. -/
lemma cellCount_subdiagram (p : Word X → Prop) :
    (subdiagram hγ s hext).cellCount p =
      Nat.card {c : D.Cell // CellOnSide hγ s c ∧ p (D.relator c)} :=
  Nat.card_congr
    { toFun := fun c => ⟨c.1.1, c.1.2, c.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The cells off side `s` and the cells on side `s` make up all cells. -/
lemma cellCount_split (p : Word X → Prop) :
    Nat.card {c : D.Cell // ¬ CellOnSide hγ s c ∧ p (D.relator c)} +
      (subdiagram hγ s hext).cellCount p = D.cellCount p := by
  classical
  rw [cellCount_subdiagram, cellCount]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    exact h1.1 h2.1

/-- **Cut and paste, with counts** (W20 §9.1, the surgery behind Lemmas 9.1, 9.2 and 9.9). Replacing
the subdiagram `Γ` on side `s` of a simple closed path (with the exterior face on the other side) by
any diagram `E` with the contour label of `Γ` gives a diagram with the contour label of `D` in which,
for every kind `p` of cells, `count(D') + count(Γ) = count(D) + count(E)`. -/
theorem exists_paste_cellCount (E : Diagram P (D.sideWord g s)) :
    ∃ D' : Diagram P w, ∀ p : Word X → Prop,
      D'.cellCount p + (subdiagram hγ s hext).cellCount p = D.cellCount p + E.cellCount p := by
  obtain ⟨D', e, he, -⟩ := exists_paste hγ s hext E
  refine ⟨D', fun p => ?_⟩
  have h1 : D'.cellCount p =
      Nat.card {c : D.Cell // ¬ CellOnSide hγ s c ∧ p (D.relator c)} + E.cellCount p := by
    rw [cellCount, cellCount, ← Nat.card_sum]
    let q : ({c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell) → Prop :=
      Sum.elim (fun c => p (D.relator c.1)) (fun c => p (E.relator c))
    have e1 : {c : D'.Cell // p (D'.relator c)} ≃ {z // q z} :=
      e.subtypeEquiv fun c => by
        rw [he c]
        generalize e c = z
        rcases z with c' | c' <;> rfl
    have e2 : {z // q z} ≃ {c : {c : D.Cell // ¬ CellOnSide hγ s c} // p (D.relator c.1)} ⊕
        {c : E.Cell // p (E.relator c)} := Equiv.subtypeSum
    have e3 : {c : {c : D.Cell // ¬ CellOnSide hγ s c} // p (D.relator c.1)} ≃
        {c : D.Cell // ¬ CellOnSide hγ s c ∧ p (D.relator c)} :=
      { toFun := fun c => ⟨c.1.1, c.1.2, c.2⟩
        invFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr (e1.trans (e2.trans (Equiv.sumCongr e3 (Equiv.refl _))))
  rw [h1, ← cellCount_split hγ s hext p]
  omega

end Paste

end Diagram

end

end BurnsideDehn
