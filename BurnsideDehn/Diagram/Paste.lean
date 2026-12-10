/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Subdiagram
import OAI.Geometry.HyperbolicGroups.FaceSplit
import OAI.Geometry.HyperbolicGroups.DipoleSwitch

/-!
# Cutting out a subdiagram and pasting in another diagram

Let `Δ` be a van Kampen diagram, `γ` a simple closed path in `Δ`, and `Γ` the subdiagram on the
side `s` of `γ` not containing the exterior face (`BurnsideDehn.Diagram.subdiagram`). Any diagram
`Γ'` with the same contour label as `Γ` can replace `Γ`: the result is a diagram with the contour
label of `Δ`, whose cells are the cells of `Δ` outside `Γ` and the cells of `Γ'`. This is the
surgery used throughout W20 and W25 (for example to replace a subdiagram by one of smaller area).

The gluing is done with openai/math's dipole isolation (`PictureMap.isolate_dipole`): we take the
disjoint union of the rest of `Δ` (with a hole bounded by the new face of the cut on the other
side) and `Γ'`, make the hole and the exterior face of `Γ'` a pair of opposite faces by re-pairing
their sides crosswise, and delete the resulting sphere. The first re-pairing joins two different
components; `BurnsideDehn.MapCut.switch_genusZero_of_not_components` shows that it preserves genus
zero.

## Main results

* `BurnsideDehn.MapCut.switch_genusZero_of_not_components`: re-pairing two sides lying in different
  components preserves genus zero.
* `BurnsideDehn.Diagram.exists_paste`: cutting out a subdiagram and pasting in another diagram with
  the same contour label.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u
variable {X : Type u}

noncomputable section

namespace MapCut

section Conj
variable {D : Type*} [DecidableEq D] [Fintype D] (M : PictureMap D)

lemma perm_inv_apply_self (τ : Perm D) (x : D) : τ⁻¹ (τ x) = x := by
  rw [Perm.inv_def, Equiv.symm_apply_apply]

lemma perm_apply_inv_self (τ : Perm D) (x : D) : τ (τ⁻¹ x) = x := by
  rw [Perm.inv_def, Equiv.apply_symm_apply]

/-- Relabelling the darts of a map by a permutation `τ`. -/
def conj (τ : Perm D) : PictureMap D where
  face := τ * M.face * τ⁻¹
  edge := τ * M.edge * τ⁻¹
  edge_sq := by
    calc τ * M.edge * τ⁻¹ * (τ * M.edge * τ⁻¹) = τ * (M.edge * M.edge) * τ⁻¹ := by group
      _ = 1 := by rw [M.edge_sq]; group
  edge_ne := fun d h => M.edge_ne (τ⁻¹ d) (by
    have h' := congrArg (fun y => τ⁻¹ y) h
    simpa only [Perm.mul_apply, perm_inv_apply_self] using h')

lemma conj_vertex (τ : Perm D) : (conj M τ).vertex = τ * M.vertex * τ⁻¹ := by
  simp only [PictureMap.vertex, conj]
  group

lemma conj_components (τ : Perm D) : (conj M τ).components = M.components.comap (fun x => τ⁻¹ x) := by
  apply le_antisymm
  · apply (conj M τ).components_le
    · intro x
      show M.components (τ⁻¹ x) (τ⁻¹ ((τ * M.face * τ⁻¹) x))
      simp only [Perm.mul_apply, perm_inv_apply_self]
      exact M.face_le_components SameCycle.rfl.apply_right
    · intro x
      show M.components (τ⁻¹ x) (τ⁻¹ ((τ * M.edge * τ⁻¹) x))
      simp only [Perm.mul_apply, perm_inv_apply_self]
      exact M.edge_le_components SameCycle.rfl.apply_right
  · intro x y h
    have key : M.components ≤ (conj M τ).components.comap τ := by
      apply M.components_le
      · intro z
        show (conj M τ).components (τ z) (τ (M.face z))
        have he : (conj M τ).face (τ z) = τ (M.face z) := by
          simp only [conj, Perm.mul_apply, perm_inv_apply_self]
        rw [← he]
        exact (conj M τ).face_le_components SameCycle.rfl.apply_right
      · intro z
        show (conj M τ).components (τ z) (τ (M.edge z))
        have he : (conj M τ).edge (τ z) = τ (M.edge z) := by
          simp only [conj, Perm.mul_apply, perm_inv_apply_self]
        rw [← he]
        exact (conj M τ).edge_le_components SameCycle.rfl.apply_right
    have h2 : (conj M τ).components (τ (τ⁻¹ x)) (τ (τ⁻¹ y)) :=
      key (show M.components (τ⁻¹ x) (τ⁻¹ y) from h)
    rwa [perm_apply_inv_self, perm_apply_inv_self] at h2

variable {M}

lemma conj_genusZero (hM : M.GenusZero) (τ : Perm D) : (conj M τ).GenusZero := by
  have hv : cycles (conj M τ).vertex = cycles M.vertex := by
    rw [conj_vertex, cycles_conjugate]
  have hf : cycles (conj M τ).face = cycles M.face := cycles_conjugate _ _
  have hc : Nat.card (Quotient (conj M τ).components) = Nat.card (Quotient M.components) := by
    rw [conj_components]
    exact card_quotient_comap_of_forall
      (fun y => ⟨τ y, by rw [perm_inv_apply_self]⟩)
  change M.euler = _ at hM
  change (conj M τ).euler = _
  unfold PictureMap.euler at hM ⊢
  rw [hv, hf, hc]
  exact hM

/-- Re-pairing two sides `a`, `b` lying in different components preserves genus zero. The switch
is a relabelling of the map obtained by splicing the faces of `face⁻¹ a` and `face⁻¹ b` (a
connected sum) and then splitting the merged face at `a` and `b`. -/
theorem switch_genusZero_of_not_components (hM : M.GenusZero) {a b : D}
    (h : ¬ M.components a b) : (M.switch a b).GenusZero := by
  set f := M.face with hfdef
  have hab : a ≠ b := fun he => h (he ▸ M.components.refl' a)
  have hfa : M.components (f⁻¹ a) a :=
    M.face_le_components ⟨1, by rw [zpow_one]; exact perm_apply_inv_self f a⟩
  have hfb : M.components (f⁻¹ b) b :=
    M.face_le_components ⟨1, by rw [zpow_one]; exact perm_apply_inv_self f b⟩
  have h1 : ¬ M.components (f⁻¹ a) (f⁻¹ b) := fun h' =>
    h (M.components.trans' (M.components.symm' hfa) (M.components.trans' h' hfb))
  have hK1 := M.splice_genusZero hM _ _ h1
  have hn : ¬ f.SameCycle (f⁻¹ a) (f⁻¹ b) := fun h' => h1 (M.face_le_components h')
  set K1 := M.splice (f⁻¹ a) (f⁻¹ b) with hK1def
  have e1 : K1.face (f⁻¹ a) = b := by
    show f (swap (f⁻¹ a) (f⁻¹ b) (f⁻¹ a)) = b
    rw [swap_apply_left, perm_apply_inv_self]
  have e2 : K1.face (f⁻¹ b) = a := by
    show f (swap (f⁻¹ a) (f⁻¹ b) (f⁻¹ b)) = a
    rw [swap_apply_right, perm_apply_inv_self]
  have h3 : K1.face.SameCycle (f⁻¹ a) (f⁻¹ b) := sameCycle_after_swap_right f hn
  have hs : K1.face.SameCycle a b := by
    have ha : K1.face.SameCycle (f⁻¹ b) a := by
      rw [← e2]
      exact SameCycle.rfl.apply_right
    have hb : K1.face.SameCycle (f⁻¹ a) b := by
      rw [← e1]
      exact SameCycle.rfl.apply_right
    exact ha.symm.trans (h3.symm.trans hb)
  have hK := K1.split_genusZero hK1 a b hab hs
  have he : M.switch a b = conj (K1.splice a b) (swap a b) := by
    apply PictureMap.ext
    · show f = swap a b * (f * swap (f⁻¹ a) (f⁻¹ b) * swap a b) * (swap a b)⁻¹
      rw [swap_apply_apply f⁻¹ a b, inv_inv, swap_inv]
      simp only [mul_assoc, mul_inv_cancel_left, swap_mul_self, mul_one, swap_mul_self_mul]
    · show swap a b * M.edge * swap a b = swap a b * M.edge * (swap a b)⁻¹
      rw [swap_inv]
  rw [he]
  exact conj_genusZero hK _

end Conj

end MapCut

namespace Diagram

open MapCut

variable {P : Presentation X} {w : Word X} {D : Diagram P w} {k : ℕ} {g : Fin k → D.Dart}
  (hγ : SimpleClosedPath D.pairing k g) (s : Bool)

lemma not_onSide_of_not_cellOnSide {c : D.Cell} (hc : ¬ CellOnSide hγ s c) :
    ∀ x ∈ D.cellDarts c, ¬ OnSide hγ s (Sum.inl x) :=
  fun _ hx h => hc (cellOnSide_of_mem hγ hx h)

lemma holeDart_not_onSide (i : Fin k) : ¬ OnSide hγ s (Sum.inr (holeDart s i)) := by
  intro h
  have h' := (onSide_inr_iff hγ s _ _).mp h
  cases s <;> exact Bool.noConfusion h'

variable (hext : ∀ x ∈ D.outside, ¬ OnSide hγ s (Sum.inl x))
include hext

/-- **Cutting and pasting.** Let `Γ = subdiagram hγ s hext` be the subdiagram on the side `s` of a
simple closed path not containing the exterior face, and let `E` be any diagram with the same
contour label as `Γ`. Replacing `Γ` by `E` gives a diagram `D'` with the contour label of `D`;
its cells are the cells of `D` not in `Γ` (with their relators) and the cells of `E`. In
particular `Area(D') + Area(Γ) = Area(D) + Area(E)`. -/
theorem exists_paste (E : Diagram P (D.sideWord g s)) :
    ∃ D' : Diagram P w, ∃ e : D'.Cell ≃ {c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell,
      (∀ c, D'.relator c = Sum.elim (fun c => D.relator c.1) E.relator (e c)) ∧
      D'.area + (subdiagram hγ s hext).area = D.area + E.area := by
  -- the rest of the diagram, with a hole
  set Q : D.Dart ⊕ Bool × Fin k → Prop := fun z => ¬ OnSide hγ s z with hQ
  have hQf : ∀ z, Q ((cut hγ).face z) ↔ Q z := fun z => not_congr (onSide_face hγ s z)
  have hQe : ∀ z, Q ((cut hγ).edge z) ↔ Q z := fun z => not_congr (onSide_edge hγ s z)
  set R := (cut hγ).restrict Q hQf hQe with hR
  have hRg : R.GenusZero := by
    convert (cut hγ).restrict_genusZero Q (cut_genusZero hγ D.genusZero) hQf hQe
  -- the disjoint union with `E`
  set S := R.sum E.pairing with hS
  have hSg : S.GenusZero := by
    convert R.sum_genusZero E.pairing hRg E.genusZero
  let labS : {z // Q z} ⊕ E.Dart → X × Bool := Sum.elim (fun z => D.cutLabel g z.val) E.label
  have hSr : S.Respects labS (fun _ => ()) invLetter := by
    refine ⟨fun _ => rfl, ?_⟩
    rintro (z | e)
    · exact cutLabel_edge hγ z.val
    · exact E.paired e
  -- the two faces to be glued
  have hlen : E.outside.length = k := by
    rw [← List.length_map (f := E.label), E.word, length_sideWord]
  have hlt : ∀ i : Fin k, i.val < E.outside.length := fun i => by rw [hlen]; exact i.isLt
  let a : Fin k → {z // Q z} ⊕ E.Dart := fun i => Sum.inr (E.outside[i.val]'(hlt i))
  have hbQ : ∀ i, Q (Sum.inr (holeDart s i)) := holeDart_not_onSide hγ s
  let b : Fin k → {z // Q z} ⊕ E.Dart := fun i => Sum.inl ⟨Sum.inr (holeDart s i), hbQ i⟩
  have hlab_a : ∀ i : Fin k, labS (a i) = D.cutLabel g (Sum.inr (sideDart s i)) := by
    intro i
    have h := congrArg (fun l : Word X => l[i.val]?) E.word
    simp only [List.getElem?_map, List.getElem?_eq_getElem (hlt i), Option.map_some] at h
    have h2 : (D.sideWord g s)[i.val]? = some (D.cutLabel g (Sum.inr (sideDart s i))) := by
      simp [sideWord, sideList]
    rw [h2] at h
    exact Option.some.inj h
  have hop : ∀ i, labS (b i) = invLetter (labS (a i)) := by
    intro i
    rw [hlab_a]
    exact cutLabel_holeDart D g s i
  have hF : PictureMap.OppositeFaces S.face (finRotate k) a b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, finRotate_sameCycle⟩
    · intro i j hij
      have hij' := Sum.inr.inj hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff E.boundary.nodup).mp hij')
    · intro i j hij
      have h1 := congrArg Subtype.val (Sum.inl.inj hij)
      exact sideIndex_injective s (congrArg Prod.snd (Sum.inr.inj h1))
    · intro i j hij
      exact Sum.inr_ne_inl hij
    · intro i
      show Sum.inr (E.pairing.face (E.outside[i.val]'(hlt i))) = Sum.inr _
      congr 1
      have h := isBoundary_pow_apply_getElem E.boundary i.val (hlt i) 1
      rw [pow_one] at h
      rw [h]
      congr 1
      rw [val_finRotate, hlen]
    · intro i
      show Sum.inl (⟨(cut hγ).face (Sum.inr (holeDart s (finRotate k i))), _⟩ : {z // Q z}) =
        Sum.inl ⟨Sum.inr (holeDart s i), _⟩
      congr 2
      rw [cut_face, Equiv.sumCongr_apply, Sum.map_inr, turn_holeDart]
  -- the seed: pair `a 0` with `b 0`
  have hk : 0 < k := hγ.pos
  set i₀ : Fin k := ⟨0, hk⟩
  set u := S.edge (a i₀) with hu
  set S' := S.switch u (b i₀) with hS'
  have hS'g : S'.GenusZero := by
    apply switch_genusZero_of_not_components hSg
    intro h
    exact R.sum_not_components E.pairing _ _ (S.components.symm' h)
  have hS'r : S'.Respects labS (fun _ => ()) invLetter := by
    apply PictureMap.switch_respects hSr
    rw [hu, hSr.2, hop]
  have hseed : S'.edge (a i₀) = b i₀ := by
    have h1 : S'.edge (b i₀) = a i₀ := by
      rw [hS', PictureMap.switch_edge_b_of_ne, hu, S.edge_edge]
      rw [hu, S.edge_edge]
      exact Sum.inr_ne_inl
    rw [← h1, S'.edge_edge]
  obtain ⟨N, hNf, hNr, hNg, -, hNab⟩ := S'.isolate_dipole hF i₀ hseed hS'r hS'g
    invLetter_invLetter hop
  have hNf' : N.face = S.face := hNf
  have hNba : ∀ i, N.edge (b i) = a i := fun i => by rw [← hNab i, N.edge_edge]
  -- delete the sphere made of the two glued faces
  set T : {z // Q z} ⊕ E.Dart → Prop := fun x => (¬ ∃ i, x = a i) ∧ ¬ ∃ i, x = b i with hT
  have ha_face : ∀ x, (∃ i, N.face x = a i) ↔ ∃ i, x = a i := by
    intro x
    rw [hNf']
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨(finRotate k).symm i, S.face.injective ?_⟩
      rw [hi, hF.a_face, Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      exact ⟨finRotate k i, hF.a_face i⟩
  have hb_face : ∀ x, (∃ i, N.face x = b i) ↔ ∃ i, x = b i := by
    intro x
    rw [hNf']
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨finRotate k i, S.face.injective ?_⟩
      rw [hi, hF.b_face]
    · rintro ⟨i, rfl⟩
      refine ⟨(finRotate k).symm i, ?_⟩
      rw [← hF.b_face ((finRotate k).symm i), Equiv.apply_symm_apply]
  have hTf : ∀ x, T (N.face x) ↔ T x := by
    intro x
    simp only [hT, ha_face, hb_face]
  have hTe : ∀ x, T (N.edge x) ↔ T x := by
    intro x
    have h1 : (∃ i, N.edge x = a i) ↔ ∃ i, x = b i := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [← N.edge_edge x, hi, hNab]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, hNba i⟩
    have h2 : (∃ i, N.edge x = b i) ↔ ∃ i, x = a i := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [← N.edge_edge x, hi, hNba]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, hNab i⟩
    simp only [hT, h1, h2]
    tauto
  set F := N.restrict T hTf hTe with hFdef
  have liftR : ∀ (zs : List (D.Dart ⊕ Bool × Fin k)) (hz : ∀ z ∈ zs, Q z),
      IsBoundary (cut hγ).face zs → IsBoundary R.face (zs.attachWith Q hz) :=
    fun _ hz hb => hb.lift hz _ (fun _ _ => rfl)
  have liftF : ∀ (xs : List ({z // Q z} ⊕ E.Dart)) (hx : ∀ x ∈ xs, T x),
      IsBoundary S.face xs → IsBoundary F.face (xs.attachWith T hx) :=
    fun _ hx hb => hb.lift hx _ (fun x _ => by
      change N.face x = S.face x
      rw [hNf'])
  have mapS : ∀ zs : List {z // Q z}, IsBoundary R.face zs →
      IsBoundary S.face (zs.map Sum.inl) :=
    fun _ hb => hb.map Sum.inl Sum.inl_injective (fun _ => rfl)
  have mapE : ∀ es : List E.Dart, IsBoundary E.pairing.face es →
      IsBoundary S.face (es.map Sum.inr) :=
    fun _ hb => hb.map Sum.inr Sum.inr_injective (fun _ => rfl)
  -- the contour
  have hO1 : ∀ z ∈ D.outside.map Sum.inl, Q z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hext x hx
  set outS := ((D.outside.map Sum.inl).attachWith Q hO1).map
    (Sum.inl : {z // Q z} → {z // Q z} ⊕ E.Dart) with houtS
  have mem_outS : ∀ x, x ∈ outS ↔ ∃ y ∈ D.outside, ∃ h, x = Sum.inl ⟨Sum.inl y, h⟩ := by
    intro x
    rw [houtS, List.mem_map]
    constructor
    · rintro ⟨⟨z, hz⟩, hm, rfl⟩
      rw [List.mem_attachWith, List.mem_map] at hm
      obtain ⟨y, hy, hyz⟩ := hm
      simp only at hyz
      subst hyz
      exact ⟨y, hy, hz, rfl⟩
    · rintro ⟨y, hy, h, rfl⟩
      refine ⟨⟨Sum.inl y, h⟩, ?_, rfl⟩
      rw [List.mem_attachWith, List.mem_map]
      exact ⟨y, hy, rfl⟩
  have hTout : ∀ x ∈ outS, T x := by
    intro x hx
    obtain ⟨y, -, h, rfl⟩ := (mem_outS x).mp hx
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact Sum.inl_ne_inr hi
    · rintro ⟨i, hi⟩
      have h1 := congrArg Subtype.val (Sum.inl.inj hi)
      exact Sum.inl_ne_inr h1
  -- the cells
  let cellR : {c : D.Cell // ¬ CellOnSide hγ s c} → List ({z // Q z} ⊕ E.Dart) := fun c =>
    (((D.cellDarts c.1).map Sum.inl).attachWith Q (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact not_onSide_of_not_cellOnSide hγ s c.2 x hx)).map Sum.inl
  have mem_cellR : ∀ c x, x ∈ cellR c ↔ ∃ y ∈ D.cellDarts c.1, ∃ h, x = Sum.inl ⟨Sum.inl y, h⟩ := by
    intro c x
    simp only [cellR]
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨z, hz⟩, hm, rfl⟩
      rw [List.mem_attachWith, List.mem_map] at hm
      obtain ⟨y, hy, hyz⟩ := hm
      simp only at hyz
      subst hyz
      exact ⟨y, hy, hz, rfl⟩
    · rintro ⟨y, hy, h, rfl⟩
      refine ⟨⟨Sum.inl y, h⟩, ?_, rfl⟩
      rw [List.mem_attachWith, List.mem_map]
      exact ⟨y, hy, rfl⟩
  have hTcellR : ∀ c, ∀ x ∈ cellR c, T x := by
    intro c x hx
    obtain ⟨y, -, h, rfl⟩ := (mem_cellR c x).mp hx
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact Sum.inl_ne_inr hi
    · rintro ⟨i, hi⟩
      have h1 := congrArg Subtype.val (Sum.inl.inj hi)
      exact Sum.inl_ne_inr h1
  have hTcellE : ∀ c : E.Cell, ∀ x ∈ (E.cellDarts c).map Sum.inr, T x := by
    intro c x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      apply E.not_mem_outside c e he
      rw [Sum.inr.inj hi]
      exact List.getElem_mem _
    · rintro ⟨i, hi⟩
      exact Sum.inr_ne_inl hi
  let cellDartsF : {c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell → List {x // T x} := fun c =>
    Sum.elim (fun c => (cellR c).attachWith T (hTcellR c))
      (fun c => ((E.cellDarts c).map Sum.inr).attachWith T (hTcellE c)) c
  have hcellF_b : ∀ c, IsBoundary F.face (cellDartsF c) := by
    rintro (c | c)
    · exact liftF _ _ (mapS _ (liftR _ _ ((D.cellDarts_isBoundary c.1).map Sum.inl
        Sum.inl_injective (fun _ => rfl))))
    · exact liftF _ _ (mapE _ (E.cellDarts_isBoundary c))
  have mem_cellF : ∀ c (x : {x // T x}), x ∈ cellDartsF c ↔
      Sum.elim (fun c => x.val ∈ cellR c) (fun c => x.val ∈ (E.cellDarts c).map Sum.inr) c := by
    rintro (c | c) x <;> exact List.mem_attachWith _ _
  have hcov : ∀ x : {x // T x}, x ∉ outS.attachWith T hTout → ∃ c, x ∈ cellDartsF c := by
    rintro ⟨x, hTx⟩ hx
    have hx' : x ∉ outS := fun hm => hx ((List.mem_attachWith _ _).mpr hm)
    rcases x with ⟨z, hz⟩ | e
    · rcases z with y | ⟨bb, i⟩
      · have hyo : y ∉ D.outside := fun hm => hx' ((mem_outS _).mpr ⟨y, hm, hz, rfl⟩)
        obtain ⟨c, hc⟩ := D.exists_cell y hyo
        have hc' : ¬ CellOnSide hγ s c := fun h => hz (h y hc)
        refine ⟨Sum.inl ⟨c, hc'⟩, (mem_cellF _ _).mpr ?_⟩
        exact (mem_cellR _ _).mpr ⟨y, hc, hz, rfl⟩
      · exfalso
        have hbb : bb ≠ s := fun h => hz ((onSide_inr_iff hγ s bb i).mpr h)
        have hbb' : bb = !s := by
          cases s <;> cases bb
          · exact absurd rfl hbb
          · rfl
          · rfl
          · exact absurd rfl hbb
        apply hTx.2
        refine ⟨sideIndex s i, ?_⟩
        simp only [b, holeDart, sideIndex_sideIndex, hbb']
    · have heo : e ∉ E.outside := by
        intro hm
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
        apply hTx.1
        refine ⟨⟨j, by rw [← hlen]; exact hj⟩, ?_⟩
        simp only [a, hje]
      obtain ⟨c, hc⟩ := E.exists_cell e heo
      exact ⟨Sum.inr c, (mem_cellF _ _).mpr (List.mem_map.mpr ⟨e, hc, rfl⟩)⟩
  let relF : {c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell → Word X :=
    Sum.elim (fun c => D.relator c.1) E.relator
  let invF : {c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell → Bool :=
    Sum.elim (fun c => D.inverted c.1) E.inverted
  have hrelF : ∀ c, relF c ∈ P.rels := by
    rintro (c | c)
    · exact D.relator_mem c.1
    · exact E.relator_mem c
  have hlabF : ∀ c, FreeGroup.invRev ((cellDartsF c).map (labS ∘ Subtype.val)) =
      signedWord (relF c) (invF c) := by
    rintro (c | c)
    · simpa only [cellDartsF, cellR, relF, invF, Sum.elim_inl, Function.comp_def,
        List.attachWith_map_val, List.map_map, labS, cutLabel_inl] using D.cellLabel_eq' c.1
    · simpa only [cellDartsF, relF, invF, Sum.elim_inr, Function.comp_def,
        List.attachWith_map_val, List.map_map, labS] using E.cellLabel_eq' c
  let D' : Diagram P w :=
    { Dart := {x // T x}
      pairing := F
      genusZero := by convert N.restrict_genusZero T hNg hTf hTe
      label := labS ∘ Subtype.val
      paired := fun x => hNr.2 x.val
      outside := outS.attachWith T hTout
      boundary := liftF _ _ (mapS _ (liftR _ _ (D.boundary.map Sum.inl Sum.inl_injective
        (fun _ => rfl))))
      word := by
        simp only [houtS, Function.comp_def, List.attachWith_map_val, List.map_map, labS,
          Sum.elim_inl, cutLabel_inl]
        exact D.contour_label
      interior := interior_of_cells (P := P) cellDartsF hcellF_b hcov relF hrelF invF hlabF
      Cell := {c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell
      cellDarts := cellDartsF
      cellDarts_isBoundary := hcellF_b
      cellDarts_ne_nil := by
        rintro (c | c) hc
        · apply D.cellDarts_ne_nil c.1
          have h' := congrArg List.length hc
          simp only [cellDartsF, cellR, Sum.elim_inl, List.length_attachWith, List.length_map,
            List.length_nil] at h'
          exact List.eq_nil_of_length_eq_zero h'
        · apply E.cellDarts_ne_nil c
          have h' := congrArg List.length hc
          simp only [cellDartsF, Sum.elim_inr, List.length_attachWith, List.length_map,
            List.length_nil] at h'
          exact List.eq_nil_of_length_eq_zero h'
      not_mem_outside := by
        intro c x hx ho
        have ho' := (List.mem_attachWith _ _).mp ho
        obtain ⟨y, hy, h, hxy⟩ := (mem_outS _).mp ho'
        rcases c with c | c
        · obtain ⟨y', hy', h', hxy'⟩ := (mem_cellR c _).mp ((mem_cellF _ _).mp hx)
          rw [hxy] at hxy'
          have := Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj hxy'))
          subst this
          exact D.not_mem_outside c.1 y hy' hy
        · obtain ⟨e, -, he⟩ := List.mem_map.mp ((mem_cellF _ _).mp hx)
          rw [hxy] at he
          exact Sum.inr_ne_inl he
      exists_cell := hcov
      cell_eq_of_mem := by
        intro c c' x hx hx'
        rcases c with c | c <;> rcases c' with c' | c'
        · obtain ⟨y, hy, h, hxy⟩ := (mem_cellR c _).mp ((mem_cellF _ _).mp hx)
          obtain ⟨y', hy', h', hxy'⟩ := (mem_cellR c' _).mp ((mem_cellF _ _).mp hx')
          rw [hxy] at hxy'
          have := Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj hxy'))
          subst this
          exact congrArg Sum.inl (Subtype.ext (D.cell_eq_of_mem c.1 c'.1 y hy hy'))
        · obtain ⟨y, -, h, hxy⟩ := (mem_cellR c _).mp ((mem_cellF _ _).mp hx)
          obtain ⟨e, -, he⟩ := List.mem_map.mp ((mem_cellF _ _).mp hx')
          rw [hxy] at he
          exact absurd he Sum.inr_ne_inl
        · obtain ⟨e, -, he⟩ := List.mem_map.mp ((mem_cellF _ _).mp hx)
          obtain ⟨y, -, h, hxy⟩ := (mem_cellR c' _).mp ((mem_cellF _ _).mp hx')
          rw [hxy] at he
          exact absurd he Sum.inr_ne_inl
        · obtain ⟨e, he, hxe⟩ := List.mem_map.mp ((mem_cellF _ _).mp hx)
          obtain ⟨e', he', hxe'⟩ := List.mem_map.mp ((mem_cellF _ _).mp hx')
          rw [← hxe'] at hxe
          cases Sum.inr.inj hxe
          exact congrArg Sum.inr (E.cell_eq_of_mem c c' e he he')
      relator := relF
      relator_mem := hrelF
      inverted := invF
      cellLabel_eq' := hlabF }
  refine ⟨D', Equiv.refl _, fun c => rfl, ?_⟩
  have h1 := area_subdiagram_add hγ s hext
  change Fintype.card ({c : D.Cell // ¬ CellOnSide hγ s c} ⊕ E.Cell) + _ = _ + E.area
  rw [Fintype.card_sum]
  unfold area at h1 ⊢
  omega

end Diagram

end

end BurnsideDehn
