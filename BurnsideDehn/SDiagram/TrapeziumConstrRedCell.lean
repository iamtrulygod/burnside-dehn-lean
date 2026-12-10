/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrRedFold

/-!
# Mirror cells of strips

Two cells with the shape of the cells of a strip (`Diagram.Shape`: a left dart, a bottom, a right
dart and a top, where only the two side darts carry letters of a given kind) can be mirror images
across an edge only in a few ways, read off from the position of the edge:

* across the right dart of one and the left dart of the other, the two bottoms and the two tops
  are mutually inverse (`Diagram.Shape.mirror_rt`);
* across a bottom dart of one and a top dart of the other, the two right letters are inverse
  (`Diagram.Shape.mirror_bt`);
* across two bottom darts, or two top darts, the parts of the sides around the two darts are
  mutually inverse, and so are the bottoms and the tops (`Diagram.Shape.mirror_bb`,
  `Diagram.Shape.mirror_tt`).

`Diagram.mk_midCells_eq_one` turns a freely trivial word between two such darts of the sides of a
row of cells into a freely trivial word along the cells strictly between them.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures

universe u
variable {X : Type u}

noncomputable section

namespace Diagram

variable {P : Presentation X}

/-! ### Lists -/

section Lists

/-- In a list without repetitions, the rotation starting at a given entry is unique. -/
lemma isRotated_cons_unique {α : Type*} {L : List α} (hL : L.Nodup) {a : α} {U U' : List α}
    (h : L ~r a :: U) (h' : L ~r a :: U') : U = U' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have e := rotate_eq_of_head?_eq hL (k := k) (k' := k') (a := a) (by rw [hk]; rfl)
    (by rw [hk']; rfl)
  rw [hk, hk'] at e
  exact (List.cons.inj e).2

/-- A list without repetitions is split at an entry in only one way. -/
lemma append_cons_inj_of_nodup {α : Type*} {A B A' B' : List α} {x : α}
    (h : (A ++ x :: B).Nodup) (e : A ++ x :: B = A' ++ x :: B') : A = A' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => simpa using e
    | cons y A' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp at h
  | cons y A ih =>
    cases A' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp at h
    | cons y' A' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨h1, h2⟩ := ih (List.nodup_cons.mp h).2 e
      exact ⟨by rw [h1], h2⟩

/-- If a list read backwards gives the inverse letters of another, it is the formal inverse. -/
lemma map_eq_invRev_of_reverse {α : Type*} {lab : α → X × Bool} {L L' : List α}
    (h : L'.reverse.map lab = L.map fun x => invLetter (lab x)) :
    L'.map lab = FreeGroup.invRev (L.map lab) := by
  rw [← List.reverse_reverse (L'.map lab), ← List.map_reverse, h, FreeGroup.invRev, List.map_map]
  rfl

lemma mk_mul_mk_invRev (L : List (X × Bool)) :
    FreeGroup.mk L * FreeGroup.mk (FreeGroup.invRev L) = 1 := by
  rw [← FreeGroup.inv_mk, mul_inv_cancel]

lemma mk_invRev_mul_mk (L : List (X × Bool)) :
    FreeGroup.mk (FreeGroup.invRev L) * FreeGroup.mk L = 1 := by
  rw [← FreeGroup.inv_mk, inv_mul_cancel]

/-- The cells strictly between `a` and `b`. -/
def midCells {α : Type*} (g : ℕ → List α) (a b : ℕ) : List α :=
  ((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap g

lemma flatMap_range_split {α : Type*} (g : ℕ → List α) {M i : ℕ} (hi : i < M) :
    (List.range M).flatMap g = (List.range i).flatMap g ++ g i ++ midCells g i M := by
  have hM : M = i + 1 + (M - (i + 1)) := by omega
  conv_lhs => rw [hM]
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append]
  simp [midCells]

lemma midCells_split {α : Type*} (g : ℕ → List α) {a b M : ℕ} (hab : a < b) (hb : b < M) :
    midCells g a M = midCells g a b ++ g b ++ midCells g b M := by
  unfold midCells
  have h : M - (a + 1) = b - (a + 1) + 1 + (M - (b + 1)) := by omega
  rw [h, List.range_add, List.range_succ, List.map_append, List.map_append, List.flatMap_append,
    List.flatMap_append]
  have e1 : a + 1 + (b - (a + 1)) = b := by omega
  have e2 : (List.map (fun k => a + 1 + k)
      (List.map (fun k => b - (a + 1) + 1 + k) (List.range (M - (b + 1))))) =
      (List.range (M - (b + 1))).map fun k => b + 1 + k := by
    rw [List.map_map]
    exact List.map_congr_left fun k _ => by simp only [Function.comp_apply]; omega
  rw [e2]
  simp [e1]

/-- **A freely trivial word between two mirrored darts of a row of cells.** Let the sides of a row
of cells be listed by `g`, let `d` (in cell `i`) and `e` (in cell `i'`) be darts with a freely
trivial word between them, and suppose the part after `d` cancels the part before `e` and the
part after `e` cancels the part before `d`. Then the word along the cells strictly between `i`
and `i'` is freely trivial. -/
theorem mk_midCells_eq_one {α : Type*} (lab : α → X × Bool) (g : ℕ → List α) {M i i' : ℕ}
    (hnd : ((List.range M).flatMap g).Nodup) (hi : i < M) (hi' : i' < M) (hne : i ≠ i')
    {d e : α} {P S P' S' : List α} (hg : g i = P ++ d :: S) (hg' : g i' = P' ++ e :: S')
    (h₁ : FreeGroup.mk (S.map lab) * FreeGroup.mk (P'.map lab) = 1)
    (h₂ : FreeGroup.mk (S'.map lab) * FreeGroup.mk (P.map lab) = 1)
    (hp : RedPair lab ((List.range M).flatMap g) d e) :
    (i < i' ∧ FreeGroup.mk ((midCells g i i').map lab) = 1) ∨
      (i' < i ∧ FreeGroup.mk ((midCells g i' i).map lab) = 1) := by
  have core : ∀ {i i' : ℕ} {d e : α} {P S P' S' : List α}, i < M → i' < M → i ≠ i' →
      g i = P ++ d :: S → g i' = P' ++ e :: S' →
      FreeGroup.mk (S.map lab) * FreeGroup.mk (P'.map lab) = 1 →
      OPair lab ((List.range M).flatMap g) d e →
      i < i' ∧ FreeGroup.mk ((midCells g i i').map lab) = 1 := by
    intro i i' d e P S P' S' hi hi' hne hg hg' h₁ hp
    obtain ⟨Z₁, Z₂, Z₃, hZ, hm⟩ := hp
    have hsplit : (List.range M).flatMap g =
        ((List.range i).flatMap g ++ P) ++ d :: (S ++ midCells g i M) := by
      rw [flatMap_range_split g hi, hg]
      simp
    rw [hsplit] at hnd
    have hZ' := hZ
    rw [hsplit] at hZ'
    obtain ⟨-, hB⟩ := append_cons_inj_of_nodup hnd hZ'
    have hlt : i < i' := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso
        have he1 : e ∈ (List.range i).flatMap g ++ P := by
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i', List.mem_range.mpr h, ?_⟩)
          rw [hg']
          simp
        have he2 : e ∈ S ++ midCells g i M := by
          rw [hB]
          simp
        have := (List.nodup_append.mp hnd).2.2 _ he1 _ (List.mem_cons_of_mem _ he2)
        exact this rfl
    refine ⟨hlt, ?_⟩
    have hB' : S ++ midCells g i M = (S ++ midCells g i i' ++ P') ++ e :: (S' ++ midCells g i' M) := by
      rw [midCells_split g hlt hi', hg']
      simp
    have hnd' : (Z₂ ++ e :: Z₃).Nodup := by
      rw [← hB]
      exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    rw [hB'] at hB
    obtain ⟨hZ₂, -⟩ := append_cons_inj_of_nodup hnd' hB.symm
    rw [hZ₂] at hm
    simp only [List.map_append] at hm
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk] at hm
    have hP' : FreeGroup.mk (P'.map lab) = (FreeGroup.mk (S.map lab))⁻¹ :=
      eq_inv_of_mul_eq_one_right h₁
    rw [hP'] at hm
    generalize FreeGroup.mk (S.map lab) = a at hm
    generalize FreeGroup.mk ((midCells g i i').map lab) = b at hm ⊢
    calc b = a⁻¹ * (a * b * a⁻¹) * a := by group
      _ = 1 := by rw [hm]; group
  rcases hp with hp | hp
  · exact Or.inl (core hi hi' hne hg hg' h₁ hp)
  · exact Or.inr (core hi' hi (Ne.symm hne) hg' hg h₂ hp)

end Lists

/-! ### Mirror cells of strips -/

section Shape

variable {w : Word X} {D : Diagram P w} {σ σ' : CellSpec X} {c c' : D.Cell}
  {lt rt lt' rt' : D.Dart} {Bs Ts Bs' Ts' : List D.Dart}

/-- The letters of the two side darts of a cell are of kind `κ`, the letters of its bottom and its
top are not. -/
def CellSpec.Sep (κ : X → Bool) (σ : CellSpec X) : Prop :=
  κ σ.tl.1 = true ∧ κ σ.tr.1 = true ∧ (∀ x ∈ σ.B, κ x.1 = false) ∧ ∀ x ∈ σ.T, κ x.1 = false

lemma Shape.rot_rt (h : Shape D σ c lt rt Bs Ts) : D.cellDarts c ~r rt :: (Ts ++ lt :: Bs) :=
  h.rot.trans (List.isRotated_append (l := lt :: Bs) (l' := rt :: Ts))

lemma Shape.rot_bot (h : Shape D σ c lt rt Bs Ts) {P S : List D.Dart} {d : D.Dart}
    (hB : Bs = P ++ d :: S) : D.cellDarts c ~r d :: (S ++ rt :: (Ts ++ lt :: P)) := by
  refine h.rot.trans ?_
  rw [hB]
  have := List.isRotated_append (l := lt :: P) (l' := d :: (S ++ rt :: Ts))
  simpa using this

lemma Shape.rot_top (h : Shape D σ c lt rt Bs Ts) {P S : List D.Dart} {d : D.Dart}
    (hT : Ts = P ++ d :: S) : D.cellDarts c ~r d :: (S ++ lt :: (Bs ++ rt :: P)) := by
  refine h.rot.trans ?_
  rw [hT]
  have := List.isRotated_append (l := lt :: (Bs ++ rt :: P)) (l' := d :: S)
  simpa using this

lemma Shape.kind_bot (h : Shape D σ c lt rt Bs Ts) {κ : X → Bool} (hs : σ.Sep κ) :
    ∀ x ∈ Bs, κ (D.label x).1 = false := fun _x hx =>
  hs.2.2.1 _ (h.bot ▸ List.mem_map_of_mem hx)

lemma Shape.kind_top (h : Shape D σ c lt rt Bs Ts) {κ : X → Bool} (hs : σ.Sep κ) :
    ∀ x ∈ Ts, κ (D.label x).1 = false := fun x hx => by
  have hm : invLetter (D.label x) ∈ σ.T := by
    rw [← h.top, FreeGroup.invRev, List.mem_reverse, List.mem_map]
    exact ⟨D.label x, List.mem_map_of_mem hx, rfl⟩
  exact hs.2.2.2 (invLetter (D.label x)) hm

lemma Shape.kind_lt (h : Shape D σ c lt rt Bs Ts) {κ : X → Bool} (hs : σ.Sep κ) :
    κ (D.label lt).1 = true := by
  rw [h.label_lt]; exact hs.1

lemma Shape.kind_rt (h : Shape D σ c lt rt Bs Ts) {κ : X → Bool} (hs : σ.Sep κ) :
    κ (D.label rt).1 = true := by
  rw [h.label_rt]; exact hs.2.1

lemma MirrorAt.labels {c₁ c₂ : D.Cell} {d e : D.Dart} (h : D.MirrorAt c₁ c₂ d e)
    {U₁ U₂ : List D.Dart} (h₁ : D.cellDarts c₁ ~r d :: U₁) (h₂ : D.cellDarts c₂ ~r e :: U₂) :
    U₂.reverse.map D.label = U₁.map fun x => invLetter (D.label x) := by
  obtain ⟨-, V₁, V₂, g₁, g₂, g⟩ := h
  rw [isRotated_cons_unique (D.cellDarts_isBoundary c₁).nodup h₁ g₁,
    isRotated_cons_unique (D.cellDarts_isBoundary c₂).nodup h₂ g₂]
  exact g

lemma MirrorAt.symm {c₁ c₂ : D.Cell} {d e : D.Dart} (h : D.MirrorAt c₁ c₂ d e) :
    D.MirrorAt c₂ c₁ e d := by
  obtain ⟨hne, U₁, U₂, h₁, h₂, h₃⟩ := h
  refine ⟨hne.symm, U₂, U₁, h₂, h₁, ?_⟩
  have e1 : U₁.map D.label = (U₂.reverse.map D.label).map invLetter := by
    rw [h₃, List.map_map]
    exact List.map_congr_left fun x _ => (invLetter_invLetter _).symm
  rw [List.map_reverse, e1, List.map_map, ← List.map_reverse, List.reverse_reverse]
  rfl

lemma Mirror.symm {c₁ c₂ : D.Cell} {d : D.Dart} (h : D.Mirror c₁ c₂ d) :
    D.Mirror c₂ c₁ (D.pairing.edge d) := by
  unfold Mirror
  rw [D.pairing.edge_edge]
  exact MirrorAt.symm h

lemma kind_invLetter {κ : X → Bool} {a : X × Bool} (h : κ a.1 = true) :
    κ (invLetter a).1 = true := h

lemma kind_inv {κ : X → Bool} {L : List D.Dart} (h : ∀ x ∈ L, κ (D.label x).1 = false) :
    NoneOf κ (L.map fun x => invLetter (D.label x)) := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact h x hx

lemma kind_map {κ : X → Bool} {L : List D.Dart} (h : ∀ x ∈ L, κ (D.label x).1 = false) :
    NoneOf κ (L.map D.label) := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact h x hx

lemma kind_rev {κ : X → Bool} {L : List D.Dart} (h : ∀ x ∈ L, κ (D.label x).1 = false) :
    NoneOf κ (L.reverse.map D.label) :=
  kind_map fun x hx => h x (List.mem_reverse.mp hx)

variable {κ : X → Bool}

/-- **Mirror images across a right and a left dart**: the bottoms and the tops are inverse. -/
theorem Shape.mirror_rt (h₁ : Shape D σ c lt rt Bs Ts) (h₂ : Shape D σ' c' lt' rt' Bs' Ts')
    (s₁ : σ.Sep κ) (s₂ : σ'.Sep κ) (hm : D.MirrorAt c c' rt lt') :
    σ'.B = FreeGroup.invRev σ.B ∧ σ'.T = FreeGroup.invRev σ.T := by
  have e := hm.labels h₁.rot_rt h₂.rot
  have e' : Ts'.reverse.map D.label ++ D.label rt' :: Bs'.reverse.map D.label =
      Ts.map (fun x => invLetter (D.label x)) ++
        invLetter (D.label lt) :: Bs.map (fun x => invLetter (D.label x)) := by
    simpa using e
  obtain ⟨hT, -, hB⟩ := decomp_unique (kind_rev (h₂.kind_top s₂)) (kind_inv (h₁.kind_top s₁))
    (h₂.kind_rt s₂) (kind_invLetter (h₁.kind_lt s₁)) e'
  refine ⟨?_, ?_⟩
  · rw [← h₂.bot, ← h₁.bot]
    exact map_eq_invRev_of_reverse hB
  · rw [← h₂.top, ← h₁.top, map_eq_invRev_of_reverse hT]

/-- **Mirror images across a bottom and a top dart**: the right letters are inverse. -/
theorem Shape.mirror_bt (h₁ : Shape D σ c lt rt Bs Ts) (h₂ : Shape D σ' c' lt' rt' Bs' Ts')
    (s₁ : σ.Sep κ) (s₂ : σ'.Sep κ) {d e : D.Dart} (hd : d ∈ Bs) (he : e ∈ Ts')
    (hm : D.MirrorAt c c' d e) : σ'.tr = invLetter σ.tr := by
  obtain ⟨P, S, hB⟩ := List.append_of_mem hd
  obtain ⟨P', S', hT⟩ := List.append_of_mem he
  have e := hm.labels (h₁.rot_bot hB) (h₂.rot_top hT)
  have e' : P'.reverse.map D.label ++ D.label rt' ::
      (Bs'.reverse.map D.label ++ D.label lt' :: S'.reverse.map D.label) =
      S.map (fun x => invLetter (D.label x)) ++ invLetter (D.label rt) ::
        (Ts.map (fun x => invLetter (D.label x)) ++
          invLetter (D.label lt) :: P.map fun x => invLetter (D.label x)) := by
    simpa using e
  have hP' : ∀ x ∈ P', κ (D.label x).1 = false :=
    fun x hx => h₂.kind_top s₂ x (by rw [hT]; simp [hx])
  have hS : ∀ x ∈ S, κ (D.label x).1 = false :=
    fun x hx => h₁.kind_bot s₁ x (by rw [hB]; simp [hx])
  obtain ⟨-, hz, -⟩ := decomp_unique (kind_rev hP') (kind_inv hS) (h₂.kind_rt s₂)
    (kind_invLetter (h₁.kind_rt s₁)) e'
  rw [← h₂.label_rt, ← h₁.label_rt]
  exact hz

/-- **Mirror images across two bottom darts.** -/
theorem Shape.mirror_bb (h₁ : Shape D σ c lt rt Bs Ts) (h₂ : Shape D σ' c' lt' rt' Bs' Ts')
    (s₁ : σ.Sep κ) (s₂ : σ'.Sep κ) {d e : D.Dart} {P S P' S' : List D.Dart}
    (hB : Bs = P ++ d :: S) (hB' : Bs' = P' ++ e :: S')
    (hde : D.label e = invLetter (D.label d)) (hm : D.MirrorAt c c' d e) :
    FreeGroup.mk (S.map D.label) * FreeGroup.mk (P'.map D.label) = 1 ∧
      FreeGroup.mk (S'.map D.label) * FreeGroup.mk (P.map D.label) = 1 ∧
      σ'.B = FreeGroup.invRev σ.B ∧ σ'.T = FreeGroup.invRev σ.T := by
  have e := hm.labels (h₁.rot_bot hB) (h₂.rot_bot hB')
  have e' : P'.reverse.map D.label ++ D.label lt' ::
      (Ts'.reverse.map D.label ++ D.label rt' :: S'.reverse.map D.label) =
      S.map (fun x => invLetter (D.label x)) ++ invLetter (D.label rt) ::
        (Ts.map (fun x => invLetter (D.label x)) ++
          invLetter (D.label lt) :: P.map fun x => invLetter (D.label x)) := by
    simpa using e
  have hP' : ∀ x ∈ P', κ (D.label x).1 = false :=
    fun x hx => h₂.kind_bot s₂ x (by rw [hB']; simp [hx])
  have hS : ∀ x ∈ S, κ (D.label x).1 = false :=
    fun x hx => h₁.kind_bot s₁ x (by rw [hB]; simp [hx])
  obtain ⟨e1, -, e2⟩ := decomp_unique (kind_rev hP') (kind_inv hS) (h₂.kind_lt s₂)
    (kind_invLetter (h₁.kind_rt s₁)) e'
  obtain ⟨e3, -, e4⟩ := decomp_unique (kind_rev (h₂.kind_top s₂)) (kind_inv (h₁.kind_top s₁))
    (h₂.kind_rt s₂) (kind_invLetter (h₁.kind_lt s₁)) e2
  have f1 := map_eq_invRev_of_reverse e1
  have f3 := map_eq_invRev_of_reverse e3
  have f4 := map_eq_invRev_of_reverse e4
  refine ⟨by rw [f1]; exact mk_mul_mk_invRev _, by rw [f4]; exact mk_invRev_mul_mk _, ?_, ?_⟩
  · rw [← h₂.bot, ← h₁.bot, hB, hB']
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons, f1, f4, hde]
    simp [FreeGroup.invRev, invLetter]
  · rw [← h₂.top, ← h₁.top, f3]

/-- **Mirror images across two top darts** (the tops read backwards). -/
theorem Shape.mirror_tt (h₁ : Shape D σ c lt rt Bs Ts) (h₂ : Shape D σ' c' lt' rt' Bs' Ts')
    (s₁ : σ.Sep κ) (s₂ : σ'.Sep κ) {d e : D.Dart} {P S P' S' : List D.Dart}
    (hT : Ts.reverse = P ++ d :: S) (hT' : Ts'.reverse = P' ++ e :: S')
    (hde : D.label e = invLetter (D.label d)) (hm : D.MirrorAt c c' d e) :
    FreeGroup.mk (S.map fun x => invLetter (D.label x)) *
        FreeGroup.mk (P'.map fun x => invLetter (D.label x)) = 1 ∧
      FreeGroup.mk (S'.map fun x => invLetter (D.label x)) *
        FreeGroup.mk (P.map fun x => invLetter (D.label x)) = 1 ∧
      σ'.B = FreeGroup.invRev σ.B ∧ σ'.T = FreeGroup.invRev σ.T := by
  have hT₀ : Ts = S.reverse ++ d :: P.reverse := by
    rw [← List.reverse_reverse Ts, hT]; simp
  have hT₀' : Ts' = S'.reverse ++ e :: P'.reverse := by
    rw [← List.reverse_reverse Ts', hT']; simp
  have e := hm.labels (h₁.rot_top hT₀) (h₂.rot_top hT₀')
  have e' : S'.map D.label ++ D.label rt' ::
      (Bs'.reverse.map D.label ++ D.label lt' :: P'.map D.label) =
      P.reverse.map (fun x => invLetter (D.label x)) ++ invLetter (D.label lt) ::
        (Bs.map (fun x => invLetter (D.label x)) ++
          invLetter (D.label rt) :: S.reverse.map fun x => invLetter (D.label x)) := by
    simpa using e
  have hS' : ∀ x ∈ S', κ (D.label x).1 = false :=
    fun x hx => h₂.kind_top s₂ x (by rw [hT₀']; simp [hx])
  have hP : ∀ x ∈ P.reverse, κ (D.label x).1 = false :=
    fun x hx => h₁.kind_top s₁ x (by rw [hT₀]; simp [List.mem_reverse.mp hx])
  obtain ⟨e1, -, e2⟩ := decomp_unique (kind_map hS') (kind_inv hP) (h₂.kind_rt s₂)
    (kind_invLetter (h₁.kind_lt s₁)) e'
  obtain ⟨e3, -, e4⟩ := decomp_unique (kind_rev (h₂.kind_bot s₂)) (kind_inv (h₁.kind_bot s₁))
    (h₂.kind_lt s₂) (kind_invLetter (h₁.kind_rt s₁)) e2
  have f3 := map_eq_invRev_of_reverse e3
  -- the parts around the two darts
  have g1 : P'.map (fun x => invLetter (D.label x)) =
      FreeGroup.invRev (S.map fun x => invLetter (D.label x)) := by
    have : P'.map (fun x => invLetter (D.label x)) = (P'.map D.label).map invLetter := by
      rw [List.map_map]; rfl
    rw [this, e4]
    simp [FreeGroup.invRev, invLetter, List.map_reverse, Function.comp_def]
  have g2 : S'.map (fun x => invLetter (D.label x)) =
      FreeGroup.invRev (P.map fun x => invLetter (D.label x)) := by
    have : S'.map (fun x => invLetter (D.label x)) = (S'.map D.label).map invLetter := by
      rw [List.map_map]; rfl
    rw [this, e1]
    simp [FreeGroup.invRev, invLetter, List.map_reverse, Function.comp_def]
  refine ⟨by rw [g1]; exact mk_mul_mk_invRev _, by rw [g2]; exact mk_invRev_mul_mk _, ?_, ?_⟩
  · rw [← h₂.bot, ← h₁.bot]
    exact f3
  · rw [← h₂.top, ← h₁.top, hT₀, hT₀']
    simp only [List.map_append, List.map_cons, hde, List.map_reverse, e1, e4]
    simp [FreeGroup.invRev, invLetter, List.map_reverse, Function.comp_def]

end Shape

end Diagram

end

end BurnsideDehn
