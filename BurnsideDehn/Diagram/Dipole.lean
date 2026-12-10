/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.VanKampen
import OAI.Geometry.HyperbolicGroups.DipoleSwitch

/-!
# Dipoles and dipole-free diagrams

A dipole is a pair of distinct cells `Π₁`, `Π₂` sharing an edge `e` such that the labels of their
contours, read from a common vertex `O` of `e`, are mutually inverse. These are the cancellable
pairs of cells of Wagner, arXiv:2010.05381, §2.1, in the case where the path `t` joining the two
base vertices is the trivial path at `O`.

A dipole can be removed without changing the contour label: openai/math's `isolate_dipole`
re-pairs the sides of the two cells with each other by crosswise switches, which detaches the two
cells as a closed sphere, and that component is then deleted. So a diagram of minimal area has no
dipole, and every word equal to `1` in `G` is the contour label of a dipole-free diagram of minimal
area.

Being dipole-free is weaker than being reduced in the sense of W20 §2.1, which also excludes
cancellable pairs joined by a nontrivial path `t` with `Lab(t) = 1` in `F(X)`.

## Main definitions

* `BurnsideDehn.Diagram.IsDipole`: the cells `Π₁ ∋ d` and `Π₂ ∋ edge d` form a dipole along `d`.
* `BurnsideDehn.Diagram.DipoleFree`: no dipoles.

## Main results

* `BurnsideDehn.Diagram.IsDipole.exists_area_add_two`: removing a dipole.
* `BurnsideDehn.Diagram.dipoleFree_of_area_le`: a diagram of minimal area is dipole-free.
* `BurnsideDehn.Diagram.exists_dipoleFree`: every word equal to `1` in `G` is the contour label of
  a dipole-free diagram of minimal area.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

/-- The `interior` field of a word picture follows from cell data as stored in a `Diagram`. -/
lemma interior_of_cells {P : Presentation X} {Dart : Type} [DecidableEq Dart] {f : Perm Dart}
    {label : Dart → X × Bool} {outside : List Dart} {Cell : Type} (cellDarts : Cell → List Dart)
    (hb : ∀ c, IsBoundary f (cellDarts c)) (hcov : ∀ x, x ∉ outside → ∃ c, x ∈ cellDarts c)
    (relator : Cell → Word X) (hrel : ∀ c, relator c ∈ P.rels) (inverted : Cell → Bool)
    (hlab : ∀ c, FreeGroup.invRev ((cellDarts c).map label) = signedWord (relator c) (inverted c)) :
    ∀ x, x ∉ outside → ∃ xs : List Dart,
      IsBoundary f xs ∧ x ∈ xs ∧ SymmetricRelator P.rels (xs.map label) := by
  intro x hx
  obtain ⟨c, hc⟩ := hcov x hx
  refine ⟨cellDarts c, hb c, hc, ?_⟩
  have h := hlab c
  cases hi : inverted c with
  | false =>
    rw [hi, signedWord_false] at h
    exact Or.inr (h ▸ hrel c)
  | true =>
    rw [hi, signedWord_true] at h
    have h' : (cellDarts c).map label = relator c := FreeGroup.invRev_injective h
    exact Or.inl (h' ▸ hrel c)

lemma val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma val_finRotate_pow {n : ℕ} (i : Fin n) (k : ℕ) :
    ((finRotate n ^ k) i : ℕ) = (i + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma finRotate_sameCycle {n : ℕ} (i j : Fin n) : (finRotate n).SameCycle i j := by
  refine ⟨((j : ℕ) + n - i : ℕ), ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  rw [val_finRotate_pow]
  have h1 : (i : ℕ) + ((j : ℕ) + n - i) = j + n := by have := i.isLt; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma mod_inj_of_lt {n c i j : ℕ} (hi : i < n) (hj : j < n) (h : (c + i) % n = (c + j) % n) :
    i = j := by
  have h' : i % n = j % n := Nat.ModEq.add_left_cancel' c h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

/-- Iterating `f` from an entry of an enumerated face walks along the list cyclically. -/
lemma isBoundary_pow_apply_getElem {D : Type*} [DecidableEq D] {f : Perm D} {xs : List D}
    (h : IsBoundary f xs) (i : ℕ) (hi : i < xs.length) (k : ℕ) :
    (f ^ k) xs[i] = xs[(i + k) % xs.length]'(Nat.mod_lt _ (by omega)) := by
  rw [h.iterate (List.getElem_mem hi), List.formPerm_pow_apply_getElem _ h.nodup]

namespace Diagram
variable {P : Presentation X} {w : Word X} (D : Diagram P w)

/-- The cells `c₁` and `c₂` form a dipole along the dart `d` (cancellable cells of W20 §2.1, with
the trivial path `t`): they are distinct, `d` lies on `c₁` and the opposite side `edge d` on `c₂`,
their boundaries have the same length, and walking around `c₂` backwards from `edge d` meets the
inverses of the letters met walking around `c₁` forwards from `d`. Equivalently, the contour labels
of `c₁` and `c₂` read from the start vertex of `d` are mutually inverse words. -/
structure IsDipole (c₁ c₂ : D.Cell) (d : D.Dart) : Prop where
  ne : c₁ ≠ c₂
  mem_left : d ∈ D.cellDarts c₁
  mem_right : D.pairing.edge d ∈ D.cellDarts c₂
  length_eq : (D.cellDarts c₁).length = (D.cellDarts c₂).length
  label_mirror : ∀ i : ℕ, D.label ((D.pairing.face⁻¹ ^ i) (D.pairing.edge d)) =
    invLetter (D.label ((D.pairing.face ^ i) d))

/-- A diagram is dipole-free if no two cells form a dipole. This is weaker than being reduced in
the sense of W20 §2.1, which excludes all cancellable pairs. -/
def DipoleFree : Prop := ∀ c₁ c₂ d, ¬ D.IsDipole c₁ c₂ d

variable {D}

/-- Removing a dipole: the same contour label with two cells fewer. -/
theorem IsDipole.exists_area_add_two {c₁ c₂ : D.Cell} {d : D.Dart} (h : D.IsDipole c₁ c₂ d) :
    ∃ E : Diagram P w, E.area + 2 = D.area := by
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
  refine ⟨E, ?_⟩
  change Fintype.card {c : D.Cell // c ≠ c₁ ∧ c ≠ c₂} + 2 = Fintype.card D.Cell
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter fun c : D.Cell => c ≠ c₁ ∧ c ≠ c₂) =
      (Finset.univ.erase c₁).erase c₂ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    tauto
  rw [he, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h2 : 2 ≤ Fintype.card D.Cell := by
    have := Finset.card_le_univ ({c₁, c₂} : Finset D.Cell)
    rwa [Finset.card_pair hne] at this
  omega

/-- A diagram of minimal area among the diagrams with the same contour label has no dipole. -/
theorem dipoleFree_of_area_le (hmin : ∀ E : Diagram P w, D.area ≤ E.area) : D.DipoleFree := by
  intro c₁ c₂ d h
  obtain ⟨E, hE⟩ := h.exists_area_add_two
  have := hmin E
  omega

/-- Every word equal to `1` in `G` is the contour label of a dipole-free van Kampen diagram of
minimal area (W20 §2.1, strengthened van Kampen lemma, with "reduced" weakened to "dipole-free"). -/
theorem exists_dipoleFree (h : P.IsNull w) :
    ∃ D : Diagram P w, D.DipoleFree ∧ D.area = P.area w := by
  obtain ⟨D, hD⟩ := Presentation.exists_diagram_area_eq h
  refine ⟨D, dipoleFree_of_area_le fun E => ?_, hD⟩
  rw [hD]
  exact Presentation.area_le E

end Diagram

end BurnsideDehn
