/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrRedBand
import BurnsideDehn.SDiagram.TrapeziumConstr

/-!
# Stacks of bands of a reduced computation have no mirror cells

A stack of θ-bands (`SDiagram.Stack`) whose inner edges are of the kinds produced by the gluing
(`SDiagram.EdgeCls`: inside a band between consecutive cells, between the bottom of a band and
the top of the next one, or between two darts of one side of a band with a freely trivial word
between them) and whose bands are the bands of the steps of the computation (`SDiagram.RStack`)
has no mirror cells, hence no dipoles, as soon as no two consecutive rules of the history are
mutually inverse (`SDiagram.RStack.noMirror`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

noncomputable section

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

section Defs

variable {α : Type*}

/-- The bottom darts of the band `j`, cell by cell. -/
def bsAll (m : ℕ → ℕ) (Bs : ℕ → ℕ → List α) (j : ℕ) : List α :=
  (List.range (m j + 1)).flatMap (Bs j)

/-- The top darts of the band `j`, cell by cell, each top read backwards. -/
def tsAll (m : ℕ → ℕ) (Ts : ℕ → ℕ → List α) (j : ℕ) : List α :=
  (List.range (m j + 1)).flatMap fun i => (Ts j i).reverse

variable {X : Type*} {P : Presentation X} {w : Word X}

/-- The kinds of inner edges of a stack of bands `0, …, n`: between the right dart of a cell and
the left dart of the next cell of a band, between the bottom of a band and the top of the next
band, or between two darts of one side of a band with a freely trivial word between them. -/
def EdgeCls (D : Diagram P w) (n : ℕ) (m : ℕ → ℕ) (lt rt : ℕ → ℕ → D.Dart)
    (Bs Ts : ℕ → ℕ → List D.Dart) (d : D.Dart) : Prop :=
  (∃ j ≤ n, ∃ i < m j, (d = rt j i ∧ D.pairing.edge d = lt j (i + 1)) ∨
      (d = lt j (i + 1) ∧ D.pairing.edge d = rt j i)) ∨
  (∃ j < n, (d ∈ bsAll m Bs j ∧ D.pairing.edge d ∈ tsAll m Ts (j + 1)) ∨
      (d ∈ tsAll m Ts (j + 1) ∧ D.pairing.edge d ∈ bsAll m Bs j)) ∨
  (∃ j ≤ n, RedPair D.label (bsAll m Bs j) d (D.pairing.edge d)) ∨
  (∃ j ≤ n, RedPair (fun x => invLetter (D.label x)) (tsAll m Ts j) d (D.pairing.edge d))

lemma nodup_flatMap_cells {D : Diagram P w} {M : ℕ} (c : ℕ → D.Cell) (g : ℕ → List D.Dart)
    (hinj : ∀ i < M, ∀ j < M, c i = c j → i = j) (hg : ∀ i < M, (g i).Nodup)
    (hm : ∀ i < M, ∀ x ∈ g i, x ∈ D.cellDarts (c i)) : ((List.range M).flatMap g).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => hg i (List.mem_range.mp hi), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
  rw [List.mem_range] at hi hj
  intro x hx hx'
  exact hij (hinj i hi j hj (D.cell_eq_of_mem _ _ x (hm i hi x hx) (hm j hj x hx')))

lemma invRev_map_label {β : Type*} (lab : β → X × Bool) (L : List β) :
    FreeGroup.invRev (L.map lab) = L.reverse.map fun x => invLetter (lab x) := by
  simp [FreeGroup.invRev, List.map_reverse, invLetter]

end Defs

section RStack

variable (S : SMachine Q Y R) [DecidableEq Y] {P : Presentation S.Gen}

/-- A **stack of the bands of a computation**: a stack of θ-bands whose band `j` is the band of the
rule `θf j` along the written-out form of a word `V₀ j` admitted by it, whose bottom contour piece
lies on the top of band `0`, and whose inner edges are of the kinds of `EdgeCls`. -/
structure RStack {w : Word S.Gen} (D : Diagram P w) (n : ℕ) (Wf : ℕ → SMachineEmulation.Word Q Y)
    (θf : ℕ → R × Bool) extends Stack S D n Wf θf where
  V₀ : ℕ → SMachineEmulation.Word Q Y
  adm : ∀ j ≤ n, (S.rule (θf j).1).Admits (V₀ j)
  glen : ∀ j ≤ n, (gSpell S (V₀ j)).length = m j + 1
  σ_eq : ∀ j ≤ n, σ j = bandσ S (θf j).1 (!(θf j).2) (gSpell S (V₀ j)) (stLetter S ((V₀ j).l 0))
  bt_infix : ∃ A B, tsAll m Ts 0 = A ++ Bt ++ B
  cls : ∀ c x, x ∈ D.cellDarts c → ∀ c', D.pairing.edge x ∈ D.cellDarts c' →
    EdgeCls D n m lt rt Bs Ts x

variable {S}

section NoMirror

variable {w : Word S.Gen} {D : Diagram P w} {n : ℕ} {Wf : ℕ → SMachineEmulation.Word Q Y}
  {θf : ℕ → R × Bool} (st : RStack S D n Wf θf)

lemma RStack.shape {j : ℕ} (hj : j ≤ n) {i : ℕ} (hi : i < st.m j + 1) :
    Shape D (st.σ j i) (st.c j i) (st.lt j i) (st.rt j i) (st.Bs j i) (st.Ts j i) :=
  (st.strip j hj).shape i hi

lemma RStack.sep {j : ℕ} (hj : j ≤ n) {i : ℕ} (hi : i < st.m j + 1) :
    (st.σ j i).Sep (isT S) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (st.facts j hj).1 i hi
  exact ⟨h1, h2, h3, h4⟩

lemma RStack.σ_apply {j : ℕ} (hj : j ≤ n) (k : ℕ) :
    st.σ j k = bandSpec S (θf j).1 (!(θf j).2)
      ((gSpell S (st.V₀ j)).getD k (stLetter S ((st.V₀ j).l 0))) :=
  congrFun (st.σ_eq j hj) k

/-- Two cells `a < b` of one band whose bottoms and tops are inverse, with a freely trivial side
between them, do not exist. -/
lemma RStack.band_pair_false {j : ℕ} (hj : j ≤ n) {a b : ℕ} (hab : a < b) (hb : b < st.m j + 1)
    (hB : (st.σ j b).B = FreeGroup.invRev (st.σ j a).B)
    (hT : (st.σ j b).T = FreeGroup.invRev (st.σ j a).T)
    (hmid : FreeGroup.mk (((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap
        fun k => (st.σ j k).B) = 1 ∨
      FreeGroup.mk (((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap
        fun k => (st.σ j k).T) = 1) : False := by
  have hlen := st.glen j hj
  set dflt := stLetter S ((st.V₀ j).l 0)
  have hb' : b < (gSpell S (st.V₀ j)).length := by omega
  have ga : (gSpell S (st.V₀ j)).getD a dflt = (gSpell S (st.V₀ j))[a] :=
    List.getD_eq_getElem _ _ (by omega)
  have gb : (gSpell S (st.V₀ j)).getD b dflt = (gSpell S (st.V₀ j))[b] :=
    List.getD_eq_getElem _ _ hb'
  rw [st.σ_apply hj b, st.σ_apply hj a, ga, gb] at hB hT
  have key : ∀ (u v : S.Gen × Bool), [v] = FreeGroup.invRev [u] → v = invLetter u := by
    intro u v h
    simpa [FreeGroup.invRev, invLetter] using h
  have hinv : (gSpell S (st.V₀ j))[b] = invLetter ((gSpell S (st.V₀ j))[a]'(by omega)) := by
    cases h : (θf j).2
    · simp only [bandSpec, h, Bool.not_false, Bool.cond_true] at hB
      exact key _ _ hB
    · simp only [bandSpec, h, Bool.not_true, Bool.cond_false] at hT
      exact key _ _ hT
  rcases hmid with hmid | hmid
  · simp only [st.σ_apply hj, bandSpec] at hmid
    exact band_mirror_false (st.adm j hj) _ dflt hab hb' hinv hmid
  · simp only [st.σ_apply hj, bandSpec] at hmid
    have e : ∀ (t : Bool) (x : S.Gen × Bool),
        cond t (decoLetter S (S.rule (θf j).1) x) [x] =
          cond (!t) [x] (decoLetter S (S.rule (θf j).1) x) := by
      intro t x; cases t <;> rfl
    simp only [e] at hmid
    exact band_mirror_false (st.adm j hj) _ dflt hab hb' hinv hmid

lemma RStack.mem_cell_bot {j : ℕ} (hj : j ≤ n) {i : ℕ} (hi : i < st.m j + 1) {x : D.Dart}
    (hx : x ∈ st.Bs j i) : x ∈ D.cellDarts (st.c j i) :=
  (st.shape hj hi).mem (by simp [hx])

lemma RStack.mem_cell_top {j : ℕ} (hj : j ≤ n) {i : ℕ} (hi : i < st.m j + 1) {x : D.Dart}
    (hx : x ∈ st.Ts j i) : x ∈ D.cellDarts (st.c j i) :=
  (st.shape hj hi).mem (by simp [hx])

lemma RStack.nodup_bsAll {j : ℕ} (hj : j ≤ n) : (bsAll st.m st.Bs j).Nodup :=
  nodup_flatMap_cells (st.c j) (st.Bs j) (st.strip j hj).inj
    (fun _i hi => (List.nodup_append.mp (List.nodup_cons.mp (st.shape hj hi).nodup).2).1)
    (fun _i hi _x hx => st.mem_cell_bot hj hi hx)

lemma RStack.nodup_tsAll {j : ℕ} (hj : j ≤ n) : (tsAll st.m st.Ts j).Nodup :=
  nodup_flatMap_cells (st.c j) (fun i => (st.Ts j i).reverse) (st.strip j hj).inj
    (fun _i hi => List.nodup_reverse.mpr
      (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp
        (st.shape hj hi).nodup).2).2.1).2)
    (fun _i hi _x hx => st.mem_cell_top hj hi (List.mem_reverse.mp hx))

lemma RStack.mid_bot {j : ℕ} (hj : j ≤ n) {a b : ℕ} (hb : b < st.m j + 1) :
    (midCells (st.Bs j) a b).map D.label =
      ((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap fun k => (st.σ j k).B := by
  rw [midCells, List.map_flatMap]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
  rw [List.mem_range] at hk'
  exact (st.shape hj (by omega)).bot

lemma RStack.mid_top {j : ℕ} (hj : j ≤ n) {a b : ℕ} (hb : b < st.m j + 1) :
    (midCells (fun i => (st.Ts j i).reverse) a b).map (fun x => invLetter (D.label x)) =
      ((List.range (b - (a + 1))).map fun k => a + 1 + k).flatMap fun k => (st.σ j k).T := by
  rw [midCells, List.map_flatMap]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
  rw [List.mem_range] at hk'
  rw [← (st.shape hj (by omega)).top, invRev_map_label]

include st in
/-- **A stack of the bands of a reduced computation has no mirror cells.** -/
theorem RStack.noMirror (hred : ∀ j < n, θf (j + 1) ≠ ((θf j).1, !(θf j).2)) : D.NoMirror := by
  -- across the right dart of a cell and the left dart of the next one
  have hlink : ∀ j ≤ n, ∀ i < st.m j, ∀ c₁ c₂, D.Mirror c₁ c₂ (st.rt j i) →
      D.pairing.edge (st.rt j i) = st.lt j (i + 1) → False := by
    intro j hj i hi c₁ c₂ hm he
    have h₁ := st.shape hj (i := i) (by omega)
    have h₂ := st.shape hj (i := i + 1) (by omega)
    have hm' : D.MirrorAt c₁ c₂ (st.rt j i) (st.lt j (i + 1)) := by
      unfold Mirror at hm; rw [he] at hm; exact hm
    obtain rfl : c₁ = st.c j i := D.cell_eq_of_mem _ _ _ hm'.mem_left (h₁.mem (by simp))
    obtain rfl : c₂ = st.c j (i + 1) := D.cell_eq_of_mem _ _ _ hm'.mem_right (h₂.mem (by simp))
    obtain ⟨hB, hT⟩ := h₁.mirror_rt h₂ (st.sep hj (by omega)) (st.sep hj (by omega)) hm'
    refine st.band_pair_false hj (a := i) (b := i + 1) (by omega) (by omega) hB hT (Or.inl ?_)
    rw [Nat.sub_self, List.range_zero, List.map_nil, List.flatMap_nil]
    exact FreeGroup.one_eq_mk.symm
  -- across the bottom of a band and the top of the next one
  have hcross : ∀ j < n, ∀ c₁ c₂ d, D.Mirror c₁ c₂ d → d ∈ bsAll st.m st.Bs j →
      D.pairing.edge d ∈ tsAll st.m st.Ts (j + 1) → False := by
    intro j hj c₁ c₂ d hm hd he
    obtain ⟨i, hi, hdi⟩ := List.mem_flatMap.mp hd
    obtain ⟨i', hi', hei⟩ := List.mem_flatMap.mp he
    rw [List.mem_range] at hi hi'
    rw [List.mem_reverse] at hei
    have h₁ := st.shape (j := j) (by omega) hi
    have h₂ := st.shape (j := j + 1) (by omega) hi'
    obtain rfl : c₁ = st.c j i := D.cell_eq_of_mem _ _ _ hm.mem_left (h₁.mem (by simp [hdi]))
    obtain rfl : c₂ = st.c (j + 1) i' :=
      D.cell_eq_of_mem _ _ _ hm.mem_right (h₂.mem (by simp [hei]))
    have h := h₁.mirror_bt h₂ (st.sep (by omega) hi) (st.sep (by omega) hi') hdi hei hm
    rw [st.σ_apply (by omega), st.σ_apply (by omega)] at h
    simp only [bandSpec, tLetter, invLetter, Prod.mk.injEq, Sum.inr.injEq, Bool.not_not] at h
    exact hred j hj (Prod.ext h.1.1 (by rw [← h.2]; simp))
  -- across two darts of the bottom of a band
  have hbot : ∀ j ≤ n, ∀ c₁ c₂ d, D.Mirror c₁ c₂ d →
      RedPair D.label (bsAll st.m st.Bs j) d (D.pairing.edge d) → False := by
    intro j hj c₁ c₂ d hm hp
    obtain ⟨i, hi, hdi⟩ := List.mem_flatMap.mp hp.mem.1
    obtain ⟨i', hi', hei⟩ := List.mem_flatMap.mp hp.mem.2
    rw [List.mem_range] at hi hi'
    have h₁ := st.shape hj hi
    have h₂ := st.shape hj hi'
    obtain rfl : c₁ = st.c j i := D.cell_eq_of_mem _ _ _ hm.mem_left (h₁.mem (by simp [hdi]))
    obtain rfl : c₂ = st.c j i' := D.cell_eq_of_mem _ _ _ hm.mem_right (h₂.mem (by simp [hei]))
    have hne : i ≠ i' := fun e => hm.1 (by rw [e])
    obtain ⟨P₁, S₁, hB₁⟩ := List.append_of_mem hdi
    obtain ⟨P₂, S₂, hB₂⟩ := List.append_of_mem hei
    obtain ⟨g1, g2, hB, hT⟩ := h₁.mirror_bb h₂ (st.sep hj hi) (st.sep hj hi') hB₁ hB₂
      (D.paired d) hm
    rcases mk_midCells_eq_one D.label (st.Bs j) (st.nodup_bsAll hj) hi hi' hne hB₁ hB₂ g1 g2 hp
      with ⟨hlt, hmid⟩ | ⟨hlt, hmid⟩
    · exact st.band_pair_false hj hlt hi' hB hT (Or.inl (by rw [← st.mid_bot hj hi']; exact hmid))
    · refine st.band_pair_false hj hlt hi ?_ ?_ (Or.inl (by rw [← st.mid_bot hj hi]; exact hmid))
      · rw [hB, FreeGroup.invRev_invRev]
      · rw [hT, FreeGroup.invRev_invRev]
  -- across two darts of the top of a band
  have htop : ∀ j ≤ n, ∀ c₁ c₂ d, D.Mirror c₁ c₂ d →
      RedPair (fun x => invLetter (D.label x)) (tsAll st.m st.Ts j) d (D.pairing.edge d) →
      False := by
    intro j hj c₁ c₂ d hm hp
    obtain ⟨i, hi, hdi⟩ := List.mem_flatMap.mp hp.mem.1
    obtain ⟨i', hi', hei⟩ := List.mem_flatMap.mp hp.mem.2
    rw [List.mem_range] at hi hi'
    have h₁ := st.shape hj hi
    have h₂ := st.shape hj hi'
    obtain rfl : c₁ = st.c j i :=
      D.cell_eq_of_mem _ _ _ hm.mem_left (h₁.mem (by simp [List.mem_reverse.mp hdi]))
    obtain rfl : c₂ = st.c j i' :=
      D.cell_eq_of_mem _ _ _ hm.mem_right (h₂.mem (by simp [List.mem_reverse.mp hei]))
    have hne : i ≠ i' := fun e => hm.1 (by rw [e])
    obtain ⟨P₁, S₁, hT₁⟩ := List.append_of_mem hdi
    obtain ⟨P₂, S₂, hT₂⟩ := List.append_of_mem hei
    obtain ⟨g1, g2, hB, hT⟩ := h₁.mirror_tt h₂ (st.sep hj hi) (st.sep hj hi') hT₁ hT₂
      (D.paired d) hm
    rcases mk_midCells_eq_one (fun x => invLetter (D.label x)) (fun i => (st.Ts j i).reverse)
        (st.nodup_tsAll hj) hi hi' hne hT₁ hT₂ g1 g2 hp with ⟨hlt, hmid⟩ | ⟨hlt, hmid⟩
    · exact st.band_pair_false hj hlt hi' hB hT (Or.inr (by rw [← st.mid_top hj hi']; exact hmid))
    · refine st.band_pair_false hj hlt hi ?_ ?_ (Or.inr (by rw [← st.mid_top hj hi]; exact hmid))
      · rw [hB, FreeGroup.invRev_invRev]
      · rw [hT, FreeGroup.invRev_invRev]
  intro c₁ c₂ d hm
  rcases st.cls c₁ d hm.mem_left c₂ hm.mem_right with
    ⟨j, hj, i, hi, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ | ⟨j, hj, ⟨hd, he⟩ | ⟨hd, he⟩⟩ | ⟨j, hj, hp⟩ |
      ⟨j, hj, hp⟩
  · exact hlink j hj i hi c₁ c₂ hm he
  · have hm' := hm.symm
    rw [he] at hm'
    exact hlink j hj i hi c₂ c₁ hm' (by rw [← he, D.pairing.edge_edge])
  · exact hcross j hj c₁ c₂ _ hm hd he
  · exact hcross j hj c₂ c₁ _ hm.symm he (by rw [D.pairing.edge_edge]; exact hd)
  · exact hbot j hj c₁ c₂ d hm hp
  · exact htop j hj c₁ c₂ d hm hp

end NoMirror

end RStack

end SDiagram

end

end BurnsideDehn
