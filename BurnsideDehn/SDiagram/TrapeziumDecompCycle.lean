/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompSides

/-!
# The darts inside a cycle of faces

For a cycle of faces (`Diagram.IsFaceCycle`), the darts of its faces on side `false`, read along
the cycle (`Diagram.IsFaceCycle.falseList`):

* have no repetitions (`IsFaceCycle.falseList_nodup`);
* are paired among themselves by the edges if all other faces lie on side `true`
  (`IsFaceCycle.closedUnder`);
* are never paired across each other (`IsFaceCycle.nonCrossing`): if `x, y, edge x, edge y`
  appeared in this order, the cycle cut short by the edge `x | edge x` would separate `y` from
  `edge y`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u

noncomputable section

local infixl:50 " <+ " => List.Sublist

namespace Diagram

open MapCut SDiagram

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

lemma mem_arc_of_mem_rev {xs : List D.Dart} (hn : xs.Nodup) {u v z : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (hz : z ∈ arc xs u v) : v ∈ arc xs z u := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hz
  rw [hA] at hr
  rw [arc_eq_of_rotate_wrap hn (N₂ := []) (O := A₁) (N₁ := A₂ ++ v :: arc xs v u)
    (by rw [hr]; simp)]
  simp

variable {k : ℕ} {face : Fin k → Option D.Cell} {g : Fin k → D.Dart}

namespace IsFaceCycle

variable (hF : D.IsFaceCycle k face g)
include hF

lemma mem_of_mem_faceArc {s : Bool} {i : Fin k} {x : D.Dart} (hx : x ∈ faceArc D face g s i) :
    x ∈ D.faceDarts (face i) ∧ x ≠ inDart D g i ∧ x ≠ g i := by
  have hn := (faceDarts_isBoundary (D := D) (face i)).nodup
  cases s
  · exact mem_arc (hF.mem_inDart i) hn hx
  · obtain ⟨h1, h2, h3⟩ := mem_arc (hF.mem i) hn hx
    exact ⟨h1, h3, h2⟩

lemma not_path_of_mem_faceArc {s : Bool} {i : Fin k} {x : D.Dart}
    (hx : x ∈ faceArc D face g s i) : (∀ j, g j ≠ x) ∧ ∀ j, D.pairing.edge (g j) ≠ x := by
  obtain ⟨h1, h2, h3⟩ := hF.mem_of_mem_faceArc hx
  exact hF.not_path h1 h2 h3

lemma g_injective : Function.Injective g := fun a b h =>
  hF.injective (faceDarts_eq_of_mem (hF.mem a) (h ▸ hF.mem b))

/-- The darts of the faces of a cycle on side `false`, read along the cycle. -/
def falseList (_hF : D.IsFaceCycle k face g) : List D.Dart :=
  (List.ofFn fun i => faceArc D face g false i).flatten

lemma mem_falseList {x : D.Dart} : x ∈ hF.falseList ↔ ∃ i, x ∈ faceArc D face g false i :=
  mem_flatten_ofFn

lemma falseList_nodup : hF.falseList.Nodup := by
  unfold falseList
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact arc_nodup _ (faceDarts_isBoundary (face i)).nodup _ _
  · rw [List.pairwise_ofFn]
    intro i j hij
    rw [List.disjoint_left]
    intro x hx hx'
    have := hF.injective (faceDarts_eq_of_mem (hF.mem_of_mem_faceArc hx).1
      (hF.mem_of_mem_faceArc hx').1)
    exact (ne_of_lt hij) this

/-- **The darts inside a cycle are paired among themselves** when all the other faces lie
outside. -/
theorem closedUnder
    (hout : ∀ f, (∀ i, face i ≠ f) → ∀ x ∈ D.faceDarts f, Side hF.dualPath true (Sum.inl x)) :
    ClosedUnder D.pairing.edge hF.falseList := by
  intro x hx
  obtain ⟨i, hi⟩ := (hF.mem_falseList).mp hx
  have hs := hF.side_faceArc false i hi
  obtain ⟨hg, he⟩ := hF.not_path_of_mem_faceArc hi
  have hs' := (side_iff_of_components _ (hF.components_edge hg he)).mp hs
  obtain ⟨f, hf⟩ : ∃ f, D.pairing.edge x ∈ D.faceDarts f := by
    by_cases ho : D.pairing.edge x ∈ D.outside
    · exact ⟨none, ho⟩
    · obtain ⟨c, hc⟩ := D.exists_cell _ ho
      exact ⟨some c, hc⟩
  by_cases hfi : ∃ i', face i' = f
  · obtain ⟨i', rfl⟩ := hfi
    have h1 : D.pairing.edge x ≠ inDart D g i' := by
      intro h
      exact hg _ (D.pairing.edge.injective h).symm
    have h2 : D.pairing.edge x ≠ g i' := by
      intro h
      apply he i'
      rw [← h, D.pairing.edge_edge]
    exact (hF.mem_falseList).mpr ⟨i', hF.mem_faceArc_of_side hf h1 h2 hs'⟩
  · push Not at hfi
    exact absurd (hout f hfi _ hf) (fun h => not_side_both hF.dualPath dual_genusZero' hs' h)

end IsFaceCycle

/-- The cycle of faces `p, …, q` of a cycle, closed up by a dart `ex` of the face `q` whose edge
lies on the face `p`. -/
theorem IsFaceCycle.sub (hF : D.IsFaceCycle k face g) {p q : Fin k} (hpq : p.val ≤ q.val)
    {x : D.Dart} (hx : x ∈ D.faceDarts (face p))
    (hxp : (∀ j, g j ≠ x) ∧ ∀ j, D.pairing.edge (g j) ≠ x)
    (hex : D.pairing.edge x ∈ D.faceDarts (face q))
    (hexp : (∀ j, g j ≠ D.pairing.edge x) ∧ ∀ j, D.pairing.edge (g j) ≠ D.pairing.edge x) :
    D.IsFaceCycle (q.val - p.val + 1)
      (fun i => face ⟨p.val + i.val, by have := i.isLt; have := q.isLt; omega⟩)
      (fun i => if h : i.val < q.val - p.val then g ⟨p.val + i.val, by have := q.isLt; omega⟩
        else D.pairing.edge x) where
  pos := by omega
  mem i := by
    by_cases h : i.val < q.val - p.val
    · simp only [h, ↓reduceDIte]
      exact hF.mem _
    · simp only [h, ↓reduceDIte]
      have e : (⟨p.val + i.val, by have := i.isLt; have := q.isLt; omega⟩ : Fin k) = q :=
        Fin.ext (by have := i.isLt; simp; omega)
      rw [e]
      exact hex
  mem_edge i := by
    have hv := val_finRotate i
    by_cases h : i.val < q.val - p.val
    · simp only [h, ↓reduceDIte]
      have h1 := hF.mem_edge ⟨p.val + i.val, by have := q.isLt; omega⟩
      have hv' := val_finRotate (⟨p.val + i.val, by have := q.isLt; omega⟩ : Fin k)
      have e1 : (finRotate k ⟨p.val + i.val, by have := q.isLt; omega⟩) =
          ⟨p.val + (finRotate (q.val - p.val + 1) i).val, by
            have := (finRotate (q.val - p.val + 1) i).isLt; have := q.isLt; omega⟩ := by
        apply Fin.ext
        rw [hv']
        show (p.val + i.val + 1) % k = p.val + (finRotate (q.val - p.val + 1) i).val
        rw [hv, Nat.mod_eq_of_lt (by have := q.isLt; omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [e1] at h1
      exact h1
    · simp only [h, ↓reduceDIte, D.pairing.edge_edge]
      have e1 : (⟨p.val + (finRotate (q.val - p.val + 1) i).val, by
            have := (finRotate (q.val - p.val + 1) i).isLt; have := q.isLt; omega⟩ : Fin k) =
          p := by
        apply Fin.ext
        simp only
        rw [hv]
        have : i.val + 1 = q.val - p.val + 1 := by have := i.isLt; omega
        rw [this, Nat.mod_self]
        simp
      rw [e1]
      exact hx
  injective a b h := by
    have := hF.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  edge_ne a b := by
    by_cases ha : a.val < q.val - p.val <;> by_cases hb : b.val < q.val - p.val <;>
      simp only [ha, hb, ↓reduceDIte, D.pairing.edge_edge]
    · exact hF.edge_ne _ _
    · exact hexp.2 _
    · exact (hxp.1 _).symm
    · exact (D.pairing.edge_ne x).symm

/-- **The darts inside a cycle are never paired across each other.** -/
theorem IsFaceCycle.nonCrossing (hF : D.IsFaceCycle k face g) :
    NonCrossing D.pairing.edge hF.falseList := by
  intro x y h
  have hn := hF.falseList_nodup
  set F := fun i => faceArc D face g false i with hFdef
  have hL : hF.falseList = (List.ofFn F).flatten := rfl
  rw [hL] at h hn
  have h4 : [x, y, D.pairing.edge x, D.pairing.edge y].Nodup := h.nodup hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
  obtain ⟨⟨hxy, hxex, hxey⟩, ⟨hyex, hyey⟩, hexey, -⟩ := h4
  have hmem : ∀ z ∈ [x, y, D.pairing.edge x, D.pairing.edge y], ∃ i, z ∈ F i :=
    fun z hz => mem_flatten_ofFn.mp (h.subset hz)
  obtain ⟨p, hp⟩ := hmem x (by simp)
  obtain ⟨ty, hty⟩ := hmem y (by simp)
  obtain ⟨q, hq⟩ := hmem (D.pairing.edge x) (by simp)
  obtain ⟨te, hte⟩ := hmem (D.pairing.edge y) (by simp)
  have s1 : [x, y] <+ (List.ofFn F).flatten :=
    (List.Sublist.cons_cons x (List.Sublist.cons_cons y (List.nil_sublist _))).trans h
  have s2 : [y, D.pairing.edge x] <+ (List.ofFn F).flatten :=
    (List.Sublist.cons x (List.Sublist.cons_cons y (List.Sublist.cons_cons _
      (List.nil_sublist _)))).trans h
  have s3 : [x, D.pairing.edge x] <+ (List.ofFn F).flatten :=
    (List.Sublist.cons_cons x (List.Sublist.cons y (List.Sublist.cons_cons _
      (List.nil_sublist _)))).trans h
  have s4 : [D.pairing.edge x, D.pairing.edge y] <+ (List.ofFn F).flatten :=
    (List.Sublist.cons x (List.Sublist.cons y (List.Sublist.cons_cons _
      (List.Sublist.cons_cons _ (List.nil_sublist _))))).trans h
  obtain ⟨o1, b1⟩ := ofFn_flatten_pair hn hp hty s1
  obtain ⟨o2, b2⟩ := ofFn_flatten_pair hn hty hq s2
  obtain ⟨o3, b3⟩ := ofFn_flatten_pair hn hp hq s3
  obtain ⟨o4, b4⟩ := ofFn_flatten_pair hn hq hte s4
  have hpq : p.val ≤ q.val := o3
  have hxp := hF.not_path_of_mem_faceArc hp
  have hexp := hF.not_path_of_mem_faceArc hq
  have hyp := hF.not_path_of_mem_faceArc hty
  have hFp := hF.mem_of_mem_faceArc hp
  have hFq := hF.mem_of_mem_faceArc hq
  have hF' := hF.sub hpq hFp.1 hxp hFq.1 hexp
  -- the faces and darts of the short cycle
  set k' := q.val - p.val + 1 with hk'
  set face' : Fin k' → Option D.Cell :=
    fun i => face ⟨p.val + i.val, by have := i.isLt; have := q.isLt; omega⟩ with hface'
  set g' : Fin k' → D.Dart := fun i => if h : i.val < q.val - p.val then
    g ⟨p.val + i.val, by have := q.isLt; omega⟩ else D.pairing.edge x with hg'
  have hn' : ∀ i : Fin k, (D.faceDarts (face i)).Nodup := fun i =>
    (faceDarts_isBoundary (face i)).nodup
  -- incoming darts of the short cycle
  have hin0 : inDart D g' ⟨0, by omega⟩ = x := by
    unfold inDart
    have hz := val_finRotate_symm_zero (k := k') ⟨0, by omega⟩ rfl
    have : ¬ ((finRotate k').symm ⟨0, by omega⟩).val < q.val - p.val := by omega
    simp only [hg', this, ↓reduceDIte, D.pairing.edge_edge]
  have hin : ∀ (i : Fin k') (hi : 0 < i.val),
      inDart D g' i = inDart D g ⟨p.val + i.val, by have := i.isLt; have := q.isLt; omega⟩ := by
    intro i hi
    unfold inDart
    have hz := val_finRotate_symm_of_pos i hi
    have hz' := val_finRotate_symm_of_pos (k := k)
      ⟨p.val + i.val, by have := i.isLt; have := q.isLt; omega⟩ (by show 0 < p.val + i.val; omega)
    have hlt : ((finRotate k').symm i).val < q.val - p.val := by
      have := i.isLt; omega
    simp only [hg', hlt, ↓reduceDIte]
    congr 2
    apply Fin.ext
    rw [hz']
    simp only
    omega
  have hfp : face' ⟨0, by omega⟩ = face p := by simp [hface']
  have hfq : face' ⟨q.val - p.val, by omega⟩ = face q := by
    simp only [hface']
    congr 1
    exact Fin.ext (by simp; omega)
  have hgq : g' ⟨q.val - p.val, by omega⟩ = D.pairing.edge x := by simp [hg']
  -- `y` lies on side `false` of the short cycle
  have hyS : Side hF'.dualPath false (Sum.inl y) := by
    rcases Nat.lt_or_ge p.val ty.val with h1 | h1
    · rcases Nat.lt_or_ge ty.val q.val with h2 | h2
      · -- a whole face in between
        have hi : 0 < ty.val - p.val := by omega
        apply hF'.side_faceArc false ⟨ty.val - p.val, by omega⟩
        simp only [faceArc_false]
        rw [hin _ hi]
        have e1 : (⟨p.val + (ty.val - p.val), by have := q.isLt; omega⟩ : Fin k) = ty :=
          Fin.ext (by simp; omega)
        have e2 : g' ⟨ty.val - p.val, by omega⟩ = g ty := by
          simp only [hg']
          rw [dite_eq_left (show ty.val - p.val < q.val - p.val by omega)]
          exact congrArg g e1
        rw [e2]
        simp only [hface', e1]
        exact hty
      · have hyq : ty = q := Fin.ext (by have := o2; rw [Fin.le_def] at this; omega)
        subst hyq
        have hb := b2 rfl
        apply hF'.side_faceArc false ⟨ty.val - p.val, by omega⟩
        simp only [faceArc_false]
        rw [hin ⟨ty.val - p.val, by omega⟩ (show 0 < ty.val - p.val by omega)]
        have e1 : (⟨p.val + (ty.val - p.val), by have := ty.isLt; omega⟩ : Fin k) = ty :=
          Fin.ext (by simp; omega)
        simp only [hface', e1]
        rw [show g' ⟨ty.val - p.val, by omega⟩ = D.pairing.edge x from hgq]
        exact mem_arc_of_pair_sublist₂ (hn' ty) (hF.mem_inDart ty) (hF.mem ty)
          (hF.edge_ne _ _) hb
    · have hyp' : ty = p := Fin.ext (by have := o1; rw [Fin.le_def] at this; omega)
      subst hyp'
      have hb := b1 rfl
      apply hF'.side_faceArc false ⟨0, by omega⟩
      simp only [faceArc_false]
      rw [hin0]
      rw [show face' ⟨0, by omega⟩ = face ty from hfp]
      by_cases hq' : ty.val < q.val
      · have e2 : g' ⟨0, by omega⟩ = g ty := by
          simp only [hg']
          rw [dite_eq_left (show (0 : ℕ) < q.val - ty.val by omega)]
          rfl
        rw [e2]
        exact mem_arc_of_pair_sublist₁ (hn' ty) (hF.mem_inDart ty) (hF.mem ty)
          (hF.edge_ne _ _) hb
      · have hqy : q = ty := Fin.ext (by omega)
        subst hqy
        have e2 : g' ⟨0, by omega⟩ = D.pairing.edge x := by
          simp only [hg']
          rw [dite_eq_right (by simp)]
        rw [e2]
        exact mem_arc_of_pair_sublist₃ (hn' q) (hF.mem_inDart q) (hF.mem q)
          (hF.edge_ne _ _) hb (b2 rfl)
  -- darts off the short path
  have hoff : ∀ z, (∀ j, g j ≠ z) → (∀ j, D.pairing.edge (g j) ≠ z) → z ≠ D.pairing.edge x →
      z ≠ x → (∀ j, g' j ≠ z) ∧ ∀ j, D.pairing.edge (g' j) ≠ z := by
    intro z h1 h2 h3 h4
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simp only [hg']
      split_ifs
      · exact h1 _
      · exact h3.symm
    · simp only [hg']
      split_ifs
      · exact h2 _
      · rw [D.pairing.edge_edge]
        exact h4.symm
  have hyoff := hoff y hyp.1 hyp.2 hyex (Ne.symm hxy)
  have heyS : Side hF'.dualPath false (Sum.inl (D.pairing.edge y)) :=
    (side_iff_of_components _ (hF'.components_edge hyoff.1 hyoff.2)).mp hyS
  -- `edge y` lies on side `true` of the short cycle
  have heyT : Side hF'.dualPath true (Sum.inl (D.pairing.edge y)) := by
    rcases Nat.lt_or_ge q.val te.val with h1 | h1
    · -- the faces after `q` lie on side `true`
      have hgq' : Side hF'.dualPath true (Sum.inl (g q)) := by
        apply hF'.side_faceArc true ⟨q.val - p.val, by omega⟩
        simp only [faceArc_true]
        rw [show face' ⟨q.val - p.val, by omega⟩ = face q from hfq, hgq]
        by_cases hpq' : p.val < q.val
        · rw [hin ⟨q.val - p.val, by omega⟩ (show 0 < q.val - p.val by omega)]
          have e1 : (⟨p.val + (q.val - p.val), by have := q.isLt; omega⟩ : Fin k) = q :=
            Fin.ext (show p.val + (q.val - p.val) = q.val by omega)
          rw [e1]
          exact mem_arc_of_mem_rev (hn' q) (hF.mem_inDart q) (hF.mem q) (hF.edge_ne _ _) hq
        · have hpq'' : p = q := Fin.ext (by omega)
          subst hpq''
          have e0 : (⟨p.val - p.val, by omega⟩ : Fin k') = ⟨0, by omega⟩ := Fin.ext (by simp)
          rw [e0, hin0]
          exact mem_arc_of_pair_sublist₆ (hn' p) (hF.mem_inDart p) (hF.mem p) (hF.edge_ne _ _)
            (b3 rfl)
      have hgoff : ∀ t : Fin k, q.val ≤ t.val → (∀ j, g' j ≠ g t) ∧
          ∀ j, D.pairing.edge (g' j) ≠ g t := by
        intro t ht
        refine ⟨fun j => ?_, fun j => ?_⟩
        · simp only [hg']
          split_ifs with hj
          · intro h
            have := hF.g_injective h
            simp only [Fin.ext_iff] at this
            omega
          · exact fun h => hexp.1 t h.symm
        · simp only [hg']
          split_ifs with hj
          · exact hF.edge_ne _ _
          · rw [D.pairing.edge_edge]
            exact fun h => hxp.1 t h.symm
      have hstep : ∀ (t : Fin k) (ht : q.val < t.val),
          Side hF'.dualPath true (Sum.inl (g ⟨t.val - 1, by omega⟩)) →
          ∀ z ∈ D.faceDarts (face t), Side hF'.dualPath true (Sum.inl z) := by
        intro t ht hs z hz
        have ho := hgoff ⟨t.val - 1, by omega⟩ (by show q.val ≤ t.val - 1; omega)
        have hs' := (side_iff_of_components _ (hF'.components_edge ho.1 ho.2)).mp hs
        have hmem := hF.mem_edge ⟨t.val - 1, by omega⟩
        have e : finRotate k ⟨t.val - 1, by omega⟩ = t := by
          apply Fin.ext
          rw [val_finRotate]
          show (t.val - 1 + 1) % k = t.val
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [e] at hmem
        have hnot : ∀ i : Fin k', face' i ≠ face t := by
          intro i h
          have := hF.injective h
          have hi := i.isLt
          simp only [Fin.ext_iff] at this
          omega
        exact (side_iff_of_components _ (hF'.components_of_not_mem hnot hmem hz)).mp hs'
      have hall : ∀ n, ∀ t : Fin k, t.val = q.val + 1 + n →
          ∀ z ∈ D.faceDarts (face t), Side hF'.dualPath true (Sum.inl z) := by
        intro n
        induction n with
        | zero =>
          intro t ht
          apply hstep t (by omega)
          have e : (⟨t.val - 1, by omega⟩ : Fin k) = q := Fin.ext (by show t.val - 1 = q.val; omega)
          rw [e]
          exact hgq'
        | succ n ih =>
          intro t ht
          apply hstep t (by omega)
          exact ih ⟨t.val - 1, by omega⟩ (by show t.val - 1 = q.val + 1 + n; omega) _ (hF.mem _)
      exact hall (te.val - q.val - 1) te (by omega) _ (hF.mem_of_mem_faceArc hte).1
    · have hte : te = q := Fin.ext (by have := o4; rw [Fin.le_def] at this; omega)
      subst hte
      have hb := b4 rfl
      apply hF'.side_faceArc true ⟨te.val - p.val, by omega⟩
      simp only [faceArc_true]
      rw [show face' ⟨te.val - p.val, by omega⟩ = face te from hfq, hgq]
      by_cases hpq' : p.val < te.val
      · rw [hin ⟨te.val - p.val, by omega⟩ (show 0 < te.val - p.val by omega)]
        have e1 : (⟨p.val + (te.val - p.val), by have := te.isLt; omega⟩ : Fin k) = te :=
          Fin.ext (show p.val + (te.val - p.val) = te.val by omega)
        rw [e1]
        exact mem_arc_of_pair_sublist₄ (hn' te) (hF.mem_inDart te) (hF.mem te)
          (hF.edge_ne _ _) hb
      · have hpq'' : p = te := Fin.ext (by omega)
        subst hpq''
        have e0 : (⟨p.val - p.val, by omega⟩ : Fin k') = ⟨0, by omega⟩ := Fin.ext (by simp)
        rw [e0, hin0]
        exact mem_arc_of_pair_sublist₅ (hn' p) (hF.mem_inDart p) (hF.mem p) (hF.edge_ne _ _)
          (b3 rfl) hb
  exact not_side_both hF'.dualPath dual_genusZero' heyS heyT

end Diagram

end

end BurnsideDehn
