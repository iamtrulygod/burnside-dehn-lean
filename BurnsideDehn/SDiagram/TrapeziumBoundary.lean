/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumConstrDef
import BurnsideDehn.SDiagram.AnnuliA

/-!
# Trapezia defined by their contour

W25 §7.3 (F. Wagner, arXiv 2509.17841) and W20 §6.3 (arXiv 2010.05381) define a trapezium through
the shape of its contour: a reduced diagram over `M(S)` whose contour reads `p₁⁻¹ q₁ p₂ q₂⁻¹`, where
`p₁` and `p₂` are sides of q-bands and `q₁`, `q₂` are the maximal parts of sides of θ-bands that
start and end with `q`-edges. This file states that definition (`TrapeziumBoundary`,
`IsTrapezium`), reads the bottom, top, history and base of a trapezium off its contour, and proves
Lemma 7.2 of W25 (Lemma 6.4 of W20) for a trapezium given by its contour together with a
decomposition into θ-bands (`TrapeziumBoundary.exists_reducedComp_of_decomp`).

## The contour

The sides of bands are lists of darts of their cells (`Diagram.IsBand.bot`, `Diagram.IsBand.top`).
When a side lies on the contour, the contour runs along the opposite darts: `outerTop` lists the
darts opposite to the top of a band from its start to its end (the contour reads the label of the
top, `IsBand.outerTop_label`), `outerBot` the darts opposite to the bottom from its end back to its
start (the contour reads the inverse of the label of the bottom, `IsBand.outerBot_label`). A
`TrapeziumBoundary` consists of four bands, the q-bands `Q₁` (left) and `Q₂` (right) read upwards
and the θ-bands `T_b` (bottom) and `T_t` (top) read from left to right, and a rotation of the
exterior face of the diagram that is the concatenation of
* `p₁⁻¹`: the outer bottom of `Q₁`,
* `q₁`: the outer top of `T_b`, trimmed to the part from its first to its last `q`-dart,
* `p₂`: the outer top of `Q₂`,
* `q₂⁻¹`: the outer bottom of `T_t`, trimmed in the same way.

Reversing a band exchanges its two sides (`Diagram.IsBand.reverse`), so reading the bands in these
directions loses no generality. The trimmed sides are required to be nonempty, i.e. to start and
end with `q`-edges. The labels: bottom `trimQ (T_b).topLabel`, top `trimQ (T_t).botLabel`, left side
`(Q₁).botLabel`, right side `(Q₂).topLabel` (`TrapeziumBoundary.contour_label`); the history is the
history of `Q₂`, the base is the base of the bottom.

## Gluing

The paper cuts a trapezium into θ-bands `T₁, …, T_h` with `ttop(T_j) = tbot(T_{j+1})` (Lemma 7.1).
For the labels of the sides of bands as lists of darts this equality can fail: between two
consecutive bands the corridor can carry freely trivial filaments, e.g. where a θ-band folds back
along an edge at a vertex of degree two. The decompositions used here are therefore `SpTrapezium`s
(`TrapeziumConstrDef`), glued up to spelling. A common reduct by cancellations of adjacent mutually
inverse letters other than state letters (`TapeRed`) gives that gluing: such cancellations do not
change the S-machine word that a word spells (`Spells.tapeRed`), and spelling can be pulled back
along them to a word without θ-letters that starts and ends with state letters
(`Spells.of_tapeRed`, `Spells.of_tapeRed_common`).

## Main definitions and results

* `TrapeziumBoundary S D`, `IsTrapezium S D`: the definition of trapezia of W25 §7.3.
* `TrapeziumBoundary.bottom`, `top`, `left`, `right`, `history`, `base`, `height`,
  `TrapeziumBoundary.contour_label`.
* `TapeRed`, `Spells.tapeRed`, `Spells.of_tapeRed_common`: tape cancellations and spelling;
  `IsTBand.spells_of_tapeRed`: a gluing of θ-bands up to tape cancellations gives the gluing of
  `SpTrapezium`.
* `TrapeziumBoundary.Decomp`: a decomposition of a trapezium into θ-bands glued up to spelling
  whose bottom, top and history are those read off the contour;
  `TrapeziumBoundary.exists_reducedComp_of_decomp`: Lemma 7.2 in the form of the paper for a
  trapezium with such a decomposition (from `SpTrapezium.exists_reducedComp`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### Trimming reversed lists -/

section Trim

variable {α : Type*}

/-- A list with an element satisfying `p` is `A ++ M ++ B` with no `p`-elements in `A` and `B` and
with `M` starting and ending with a `p`-element. -/
lemma exists_trimBy_decomp (p : α → Bool) : ∀ l : List α, (∃ a ∈ l, p a = true) →
    ∃ A M B, l = A ++ M ++ B ∧ (∀ a ∈ A, p a = false) ∧ (∀ a ∈ B, p a = false) ∧
      (∀ a ∈ M.head?, p a = true) ∧ (∀ a ∈ M.getLast?, p a = true)
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : p x = true
    · by_cases hl : ∃ a ∈ l, p a = true
      · obtain ⟨A, M, B, rfl, hA, hB, -, hla⟩ := exists_trimBy_decomp p l hl
        have hM : M ≠ [] := by
          rintro rfl
          obtain ⟨a, ha, hpa⟩ := hl
          simp only [List.append_nil, List.mem_append] at ha
          rcases ha with ha | ha
          · simp [hA a ha] at hpa
          · simp [hB a ha] at hpa
        refine ⟨[], (x :: A) ++ M, B, by simp, by simp, hB, by simpa using hx, ?_⟩
        intro a ha
        rw [List.getLast?_append_of_ne_nil _ hM] at ha
        exact hla a ha
      · simp only [not_exists, not_and, Bool.not_eq_true] at hl
        exact ⟨[], [x], l, by simp, by simp, hl, by simpa using hx, by simpa using hx⟩
    · have hx' : p x = false := by simpa using hx
      have hl : ∃ a ∈ l, p a = true := by
        obtain ⟨a, ha, hpa⟩ := h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact absurd hpa hx
        · exact ⟨a, ha, hpa⟩
      obtain ⟨A, M, B, rfl, hA, hB, hh, hla⟩ := exists_trimBy_decomp p l hl
      refine ⟨x :: A, M, B, by simp, ?_, hB, hh, hla⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx'
      · exact hA a ha

lemma trimBy_reverse (p : α → Bool) (l : List α) :
    trimBy p l.reverse = (trimBy p l).reverse := by
  by_cases h : ∃ a ∈ l, p a = true
  · obtain ⟨A, M, B, rfl, hA, hB, hh, hl⟩ := exists_trimBy_decomp p l h
    rw [trimBy_append hA hB hh hl]
    have e : (A ++ M ++ B).reverse = B.reverse ++ M.reverse ++ A.reverse := by simp
    rw [e, trimBy_append (by simpa using hB) (by simpa using hA)]
    · intro a ha
      rw [List.head?_reverse] at ha
      exact hl a ha
    · intro a ha
      rw [List.getLast?_reverse] at ha
      exact hh a ha
  · simp only [not_exists, not_and, Bool.not_eq_true] at h
    have h1 : trimBy p l = [] := by
      simpa using trimBy_append (M := []) (A := l) (B := []) h (by simp) (by simp) (by simp)
    have h2 : trimBy p l.reverse = [] := by
      simpa using trimBy_append (M := []) (A := l.reverse) (B := []) (by simpa using h)
        (by simp) (by simp) (by simp)
    rw [h1, h2]
    rfl

lemma trimQ_invRev (S : SMachine Q Y R) (L : Word S.Gen) :
    trimQ S (FreeGroup.invRev L) = FreeGroup.invRev (trimQ S L) := by
  unfold FreeGroup.invRev trimQ
  rw [trimBy_reverse]
  congr 1
  rw [← map_trimBy (fun g : S.Gen × Bool => (g.1, !g.2)) (fun p => isQ S p.1) L]
  rfl

end Trim

/-! ### The outer sides of a band -/

section Outer

variable {X : Type*} {P : Presentation X} {w : Word X} (D : Diagram P w) {Z : Set X} {m : ℕ}

/-- The darts opposite to the bottom of a band, from the end of the band back to its start: the
contour runs along them when the bottom of the band lies on the contour. -/
def outerBot (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : List D.Dart :=
  ((List.ofFn fun i : Fin m =>
    arc (D.cellDarts (cell i)) (D.pairing.edge (y i.castSucc)) (y i.succ)).flatten.map
      D.pairing.edge).reverse

/-- The darts opposite to the top of a band, from the start of the band to its end: the contour
runs along them when the top of the band lies on the contour. -/
def outerTop (cell : Fin m → D.Cell) (y : Fin (m + 1) → D.Dart) : List D.Dart :=
  (List.ofFn fun i : Fin m => ((arc (D.cellDarts (cell i)) (y i.succ)
    (D.pairing.edge (y i.castSucc))).map D.pairing.edge).reverse).flatten

variable {D}

lemma map_label_edge_reverse (L : List D.Dart) :
    ((L.map D.pairing.edge).reverse).map D.label = FreeGroup.invRev (L.map D.label) := by
  simp only [List.map_reverse, List.map_map, FreeGroup.invRev]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, D.paired, invLetter]

/-- The contour reads the inverse of the label of the bottom along `outerBot`. -/
lemma _root_.BurnsideDehn.Diagram.IsBand.outerBot_label {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) : (outerBot D cell y).map D.label = FreeGroup.invRev hB.botLabel := by
  rw [outerBot, map_label_edge_reverse, IsBand.botLabel_eq, IsBand.bot]

/-- The contour reads the label of the top along `outerTop`. -/
lemma _root_.BurnsideDehn.Diagram.IsBand.outerTop_label {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    (hB : D.IsBand Z m cell y) : (outerTop D cell y).map D.label = hB.topLabel := by
  rw [outerTop, List.map_flatten, List.map_ofFn, IsBand.topLabel]
  congr 1
  congr 1
  funext i
  exact map_label_edge_reverse _

end Outer

/-! ### Trimming lists of darts -/

section TrimD

variable (S : SMachine Q Y R) {P : Presentation S.Gen} {w : Word S.Gen}

/-- The part of a list of darts from its first to its last dart labelled by a state letter. -/
def trimQD (D : Diagram P w) (L : List D.Dart) : List D.Dart :=
  trimBy (fun x => isQ S (D.label x).1) L

variable {S}

lemma map_trimQD (D : Diagram P w) (L : List D.Dart) :
    (trimQD S D L).map D.label = trimQ S (L.map D.label) :=
  map_trimBy D.label (fun p => isQ S p.1) L

end TrimD

/-! ### Cancellations of tape letters -/

section TapeRed

variable (S : SMachine Q Y R)

/-- One cancellation of two adjacent mutually inverse letters that are not state letters. -/
def TapeStep (L L' : Word S.Gen) : Prop :=
  ∃ (L₁ L₂ : Word S.Gen) (x : S.Gen) (b : Bool), isQ S x = false ∧
    L = L₁ ++ (x, b) :: (x, !b) :: L₂ ∧ L' = L₁ ++ L₂

/-- Free cancellations of letters that are not state letters. -/
def TapeRed : Word S.Gen → Word S.Gen → Prop := Relation.ReflTransGen (TapeStep S)

variable {S}

lemma isQ_stLetter (l : Q × Bool) : isQ S (stLetter S l).1 = true := rfl

/-- A cancellation of tape letters does not change the S-machine word that a word spells. -/
lemma Spells.tapeStep {L L' : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W)
    (hs : TapeStep S L L') : Spells S L' W := by
  induction h generalizing L' with
  | single l =>
    obtain ⟨L₁, L₂, x, b, -, he, -⟩ := hs
    have := congrArg List.length he
    simp only [List.length_cons, List.length_nil, List.length_append] at this
    omega
  | @cons l u L₀ W₀ h ih =>
    obtain ⟨L₁, L₂, x, b, hx, he, rfl⟩ := hs
    have hq0 : ∀ p ∈ L₀.head?, isQ S p.1 = true := h.isQ_head?
    cases L₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      have h1 := isQ_stLetter (S := S) l
      rw [he.1] at h1
      rw [hx] at h1
      exact absurd h1 (by decide)
    | cons z L₁ =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rcases List.append_eq_append_iff.mp he with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
      · have h3 := ih ⟨as, L₂, x, b, hx, h2, rfl⟩
        have h4 := Spells.cons (S := S) l u h3
        rw [h1]
        simpa only [List.cons_append, List.append_assoc] using h4
      · match bs, h2 with
        | [], h2 =>
          have h5 := hq0 (x, b) (by rw [List.nil_append] at h2; rw [← h2]; rfl)
          rw [hx] at h5
          exact absurd h5 (by decide)
        | [p], h2 =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
          have h5 := hq0 (x, !b) (by rw [← h2.2]; rfl)
          rw [hx] at h5
          exact absurd h5 (by decide)
        | p :: p' :: bs', h2 =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          rw [aWordOf_eq] at h1
          obtain ⟨u₁, u₃, rfl, hu₁, hu₃⟩ := List.map_eq_append_iff.mp h1
          obtain ⟨v₁, u₄, rfl, hv₁, hu₄⟩ := List.map_eq_cons_iff.mp hu₃
          obtain ⟨v₂, u₂, rfl, hv₂, hu₂⟩ := List.map_eq_cons_iff.mp hu₄
          obtain ⟨a, c⟩ := v₁
          obtain ⟨a', c'⟩ := v₂
          simp only [Prod.mk.injEq] at hv₁ hv₂
          have ha : a' = a := aGen_injective S (hv₂.1.trans hv₁.1.symm)
          have hc : c' = !c := by rw [hv₂.2, hv₁.2]
          subst ha hc
          have hmk : FreeGroup.mk (u₁ ++ (a', c) :: (a', !c) :: u₂) = FreeGroup.mk (u₁ ++ u₂) :=
            Quot.sound FreeGroup.Red.Step.not
          have h4 := Spells.cons (S := S) l (u₁ ++ u₂) h
          rw [← hmk] at h4
          rw [← hu₁, ← hu₂]
          simpa only [aWordOf_eq, List.map_append, List.cons_append, List.append_assoc]
            using h4

/-- Cancellations of tape letters do not change the S-machine word that a word spells. -/
lemma Spells.tapeRed {L L' : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W)
    (hr : TapeRed S L L') : Spells S L' W := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact ih.tapeStep hs

/-- Two words with a common reduct by cancellations of tape letters spell the same S-machine
word. -/
lemma Spells.eq_of_tapeRed {L L' M : Word S.Gen} {W W' : SMachineEmulation.Word Q Y}
    (h : Spells S L W) (h' : Spells S L' W') (hL : TapeRed S L M) (hL' : TapeRed S L' M) :
    W = W' :=
  (h.tapeRed hL).unique (h'.tapeRed hL')

end TapeRed

/-! ### Pulling spelling back along tape cancellations -/

section PullBack

variable {S : SMachine Q Y R}

/-- Inserting a cancelling pair of tape letters strictly inside a spelled word gives a word that
spells the same S-machine word. -/
lemma Spells.insert_aLetters {a : Y} {b : Bool} :
    ∀ {L₁ L₂ : Word S.Gen} {W : SMachineEmulation.Word Q Y}, Spells S (L₁ ++ L₂) W →
      L₁ ≠ [] → L₂ ≠ [] → Spells S (L₁ ++ aLetter S a b :: aLetter S a (!b) :: L₂) W := by
  intro L₁ L₂ W h h₁ h₂
  generalize hL : L₁ ++ L₂ = L at h
  induction h generalizing L₁ with
  | single l =>
    have := congrArg List.length hL
    have h₁' := List.length_pos_of_ne_nil h₁
    have h₂' := List.length_pos_of_ne_nil h₂
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  | @cons l u L₀ W₀ h ih =>
    cases L₁ with
    | nil => exact absurd rfl h₁
    | cons z L₁ =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      have hins : ∀ (u₁ u₂ : List (Y × Bool)), u = u₁ ++ u₂ →
          Spells S (stLetter S l :: (aWordOf S (u₁ ++ (a, b) :: (a, !b) :: u₂) ++ L₀))
            (consWord l (FreeGroup.mk u) W₀) := by
        intro u₁ u₂ hu
        have hmk : FreeGroup.mk (u₁ ++ (a, b) :: (a, !b) :: u₂) = FreeGroup.mk u := by
          rw [hu]
          exact Quot.sound FreeGroup.Red.Step.not
        have h4 := Spells.cons (S := S) l (u₁ ++ (a, b) :: (a, !b) :: u₂) h
        rwa [hmk] at h4
      rcases List.append_eq_append_iff.mp hL with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
      · rw [aWordOf_eq] at h1
        obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := List.map_eq_append_iff.mp h1
        have h4 := hins u₁ u₂ rfl
        rw [h2, ← hu₁, ← hu₂]
        simpa only [aWordOf_eq, List.map_append, List.map_cons, List.cons_append,
          List.append_assoc, aLetter, aGen] using h4
      · cases bs with
        | nil =>
          have h4 := hins u [] (by simp)
          rw [h1, List.append_nil, ← h2.trans (List.nil_append _)]
          simpa only [aWordOf_eq, List.map_append, List.map_cons, List.map_nil, List.cons_append,
            List.append_assoc, List.nil_append, aLetter, aGen] using h4
        | cons c bs =>
          have h4 := ih (L₁ := c :: bs) (List.cons_ne_nil _ _) h2.symm
          have h5 := Spells.cons (S := S) l u h4
          rw [h1]
          simpa only [List.cons_append, List.append_assoc] using h5

/-- A tape cancellation in a word without θ-letters that starts and ends with state letters keeps
these three properties. -/
lemma TapeStep.props {L L' : Word S.Gen} (h : TapeStep S L L')
    (hT : ∀ p ∈ L, isT S p.1 = false) (hh : ∀ p ∈ L.head?, isQ S p.1 = true)
    (hl : ∀ p ∈ L.getLast?, isQ S p.1 = true) :
    (∀ p ∈ L', isT S p.1 = false) ∧ (∀ p ∈ L'.head?, isQ S p.1 = true) ∧
      (∀ p ∈ L'.getLast?, isQ S p.1 = true) := by
  obtain ⟨P, R', x, b, hx, rfl, rfl⟩ := h
  refine ⟨fun p hp => hT p (by
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ h
    · simp [h]), ?_, ?_⟩
  · cases P with
    | nil =>
      have := hh (x, b) (by simp)
      rw [hx] at this
      exact absurd this (by decide)
    | cons p P => simpa using hh
  · cases R' using List.reverseRecOn with
    | nil =>
      have := hl (x, !b) (by simp)
      rw [hx] at this
      exact absurd this (by decide)
    | append_singleton R' r =>
      intro p hp
      apply hl p
      have e1 : (P ++ (R' ++ [r])).getLast? = some r := by
        rw [← List.append_assoc]
        simp
      have e2 : (P ++ (x, b) :: (x, !b) :: (R' ++ [r])).getLast? = some r := by
        rw [show P ++ (x, b) :: (x, !b) :: (R' ++ [r]) = (P ++ (x, b) :: (x, !b) :: R') ++ [r] by
          simp]
        exact List.getLast?_concat
      rw [e1] at hp
      rw [e2]
      exact hp

lemma TapeRed.props {L L' : Word S.Gen} (h : TapeRed S L L')
    (hT : ∀ p ∈ L, isT S p.1 = false) (hh : ∀ p ∈ L.head?, isQ S p.1 = true)
    (hl : ∀ p ∈ L.getLast?, isQ S p.1 = true) :
    (∀ p ∈ L', isT S p.1 = false) ∧ (∀ p ∈ L'.head?, isQ S p.1 = true) ∧
      (∀ p ∈ L'.getLast?, isQ S p.1 = true) := by
  induction h with
  | refl => exact ⟨hT, hh, hl⟩
  | tail _ hs ih => exact hs.props ih.1 ih.2.1 ih.2.2

/-- **Pulling spelling back.** Let `L` be a word without θ-letters that starts and ends with
state letters. If a reduct of `L` by tape cancellations spells `W`, so does `L`. -/
lemma Spells.of_tapeRed {L M : Word S.Gen} {W : SMachineEmulation.Word Q Y}
    (hr : TapeRed S L M) (hM : Spells S M W) (hT : ∀ p ∈ L, isT S p.1 = false)
    (hh : ∀ p ∈ L.head?, isQ S p.1 = true) (hl : ∀ p ∈ L.getLast?, isQ S p.1 = true) :
    Spells S L W := by
  revert hM
  induction hr with
  | refl => exact id
  | @tail b c hr' hs ih =>
    intro hM
    obtain ⟨hT', hh', hl'⟩ := TapeRed.props hr' hT hh hl
    apply ih
    obtain ⟨P, R', x, β, hx, rfl, rfl⟩ := hs
    have hP : P ≠ [] := by
      rintro rfl
      have := hh' (x, β) (by simp)
      rw [hx] at this
      exact absurd this (by decide)
    have hR : R' ≠ [] := by
      rintro rfl
      have := hl' (x, !β) (by simp)
      rw [hx] at this
      exact absurd this (by decide)
    have hxT : isT S x = false := hT' (x, β) (by simp)
    obtain ⟨a, rfl⟩ : ∃ a, x = Sum.inr (Sum.inl a) := by
      rcases x with q | a | t
      · simp [isQ] at hx
      · exact ⟨a, rfl⟩
      · simp [isT] at hxT
    exact hM.insert_aLetters hP hR

/-- **Gluing up to spelling from a common reduct.** If `L` and `L'` have a common reduct by tape
cancellations and `L'` has no θ-letters and starts and ends with state letters, every S-machine
word spelled by `L` is spelled by `L'`. -/
lemma Spells.of_tapeRed_common {L L' M : Word S.Gen} (h : TapeRed S L M) (h' : TapeRed S L' M)
    (hT : ∀ p ∈ L', isT S p.1 = false) (hh : ∀ p ∈ L'.head?, isQ S p.1 = true)
    (hl : ∀ p ∈ L'.getLast?, isQ S p.1 = true) {V : SMachineEmulation.Word Q Y}
    (hV : Spells S L V) : Spells S L' V :=
  Spells.of_tapeRed h' (hV.tapeRed h) hT hh hl

end PullBack

/-! ### Gluing θ-bands up to tape cancellations -/

section TapeGlue

variable {S : SMachine Q Y R}

/-- A word that spells an S-machine word has no θ-letters. -/
lemma Spells.isT_eq_false {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    ∀ p ∈ L, isT S p.1 = false := by
  induction h with
  | single l =>
    intro p hp
    rw [List.mem_singleton] at hp
    rw [hp]
    rfl
  | cons l u _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]
      rfl
    rcases List.mem_append.mp hp with hp | hp
    · simp only [aWordOf, List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      rfl
    · exact ih p hp

variable [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen} {w : Word S.Gen}
  {D : Diagram P w}

/-- **Gluing a θ-band up to tape cancellations.** Let `T` be a θ-band of a dipole-free diagram over
`M_Ω(S)` whose first and last cells are `(θ, q)`-cells. If a word `L` and the trimmed bottom
`tbot(T)` have a common reduct by tape cancellations, every S-machine word spelled by `L` is spelled
by `tbot(T)`. This turns a gluing of consecutive θ-bands up to tape cancellations into the gluing
`SpTrapezium.glue`. -/
theorem IsTBand.spells_of_tapeRed (hcyc : S.cyclic = true) (hP : P.rels ⊆ mΩRels S Ω)
    (hD : D.DipoleFree) {n : ℕ} {cell : Fin (n + 1) → D.Cell} {y : Fin (n + 2) → D.Dart}
    (hB : IsTBand D (n + 1) cell y) (h0 : IsTQCell D (cell 0))
    (hl : IsTQCell D (cell (Fin.last n))) {L M : Word S.Gen} (hL : TapeRed S L M)
    (hM : TapeRed S (trimQ S hB.topLabel) M) {V : SMachineEmulation.Word Q Y}
    (hV : Spells S L V) : Spells S (trimQ S hB.topLabel) V := by
  obtain ⟨r, hr⟩ := exists_ruleOf (hB.isZ 0)
  have hy0 := eq_tLetter_of_isT (hB.isZ 0) hr
  obtain ⟨V', hV', -, -⟩ := hB.exists_admits hcyc hP hD h0 hl (θ := (r, !(D.label (y 0)).2))
    (by rw [D.paired, hy0]; rfl)
  exact Spells.of_tapeRed_common hL hM hV'.isT_eq_false hV'.isQ_head? hV'.isQ_getLast? hV

end TapeGlue


/-! ### Trapezia defined by their contour -/

/-- **The contour of a trapezium** (W25 §7.3, W20 §6.3). The q-bands `Q₁` (`band₁`, the left side)
and `Q₂` (`band₃`, the right side) are read upwards, the θ-bands `T_b` (`band₂`, the bottom) and
`T_t` (`band₄`, the top) from left to right; some rotation of the exterior face of `D` runs along
* `p₁⁻¹`: the bottom of `Q₁` (downwards),
* `q₁`: the top of `T_b` from its first to its last `q`-edge,
* `p₂`: the top of `Q₂`,
* `q₂⁻¹`: the bottom of `T_t` from its last to its first `q`-edge (backwards);
the trimmed sides `q₁` and `q₂` contain `q`-edges. -/
structure TrapeziumBoundary (S : SMachine Q Y R) [DecidableEq Y] {P : Presentation S.Gen}
    {w : Word S.Gen} (D : Diagram P w) where
  /-- The length of the left q-band `Q₁`. -/
  m₁ : ℕ
  /-- The cells of `Q₁`, from bottom to top. -/
  cell₁ : Fin m₁ → D.Cell
  /-- The `q`-edges of `Q₁`. -/
  y₁ : Fin (m₁ + 1) → D.Dart
  band₁ : IsQBand D m₁ cell₁ y₁
  /-- The length of the bottom θ-band `T_b`. -/
  m₂ : ℕ
  /-- The cells of `T_b`, from left to right. -/
  cell₂ : Fin m₂ → D.Cell
  /-- The `θ`-edges of `T_b`. -/
  y₂ : Fin (m₂ + 1) → D.Dart
  band₂ : IsTBand D m₂ cell₂ y₂
  /-- The length of the right q-band `Q₂`. -/
  m₃ : ℕ
  /-- The cells of `Q₂`, from bottom to top. -/
  cell₃ : Fin m₃ → D.Cell
  /-- The `q`-edges of `Q₂`. -/
  y₃ : Fin (m₃ + 1) → D.Dart
  band₃ : IsQBand D m₃ cell₃ y₃
  /-- The length of the top θ-band `T_t`. -/
  m₄ : ℕ
  /-- The cells of `T_t`, from left to right. -/
  cell₄ : Fin m₄ → D.Cell
  /-- The `θ`-edges of `T_t`. -/
  y₄ : Fin (m₄ + 1) → D.Dart
  band₄ : IsTBand D m₄ cell₄ y₄
  bottom_ne : trimQD S D (outerTop D cell₂ y₂) ≠ []
  top_ne : trimQD S D (outerBot D cell₄ y₄) ≠ []
  contour : ∃ k : ℕ, D.outside.rotate k = outerBot D cell₁ y₁ ++ trimQD S D (outerTop D cell₂ y₂) ++
    outerTop D cell₃ y₃ ++ trimQD S D (outerBot D cell₄ y₄)

/-- **Trapezia** (W25 §7.3, W20 §6.3): diagrams over `M(S)` without dipoles (the notion of reduced
diagram used throughout) whose contour has the shape of `TrapeziumBoundary`. -/
def IsTrapezium (S : SMachine Q Y R) [DecidableEq Y] {w : Word S.Gen} (D : Diagram (mPres S) w) :
    Prop :=
  D.DipoleFree ∧ Nonempty (TrapeziumBoundary S D)

namespace TrapeziumBoundary

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen} {w : Word S.Gen}
  {D : Diagram P w} (B : TrapeziumBoundary S D)

/-- The label of the bottom `q₁`. -/
def bottom : Word S.Gen := trimQ S B.band₂.topLabel

/-- The label of the top `q₂`. -/
def top : Word S.Gen := trimQ S B.band₄.botLabel

/-- The label of the left side `p₁`. -/
def left : Word S.Gen := B.band₁.botLabel

/-- The label of the right side `p₂`. -/
def right : Word S.Gen := B.band₃.topLabel

/-- The history: the history of the q-band of the right side, read upwards. -/
def history : List (R × Bool) := qHistory B.band₃

/-- The height: the length of the q-band of the right side. -/
def height : ℕ := B.m₃

/-- The base: the base of the label of the bottom. -/
def base : List (Fin (S.N + 1) × Bool) := baseProj S B.bottom

/-- The contour label of a trapezium is `p₁⁻¹ q₁ p₂ q₂⁻¹` up to rotation. -/
theorem contour_label : ∃ k : ℕ, w.rotate k =
    FreeGroup.invRev B.left ++ B.bottom ++ B.right ++ FreeGroup.invRev B.top := by
  obtain ⟨k, hk⟩ := B.contour
  refine ⟨k, ?_⟩
  have h := congrArg (List.map D.label) hk
  rw [List.map_rotate, D.contour_label] at h
  rw [h]
  simp only [List.map_append, map_trimQD, B.band₁.outerBot_label, B.band₂.outerTop_label,
    B.band₃.outerTop_label, B.band₄.outerBot_label, trimQ_invRev]
  rfl

/-- The history can also be read on the right side `p₂` itself. -/
theorem history_eq_right {Ω : Set (FreeGroup Y)} (hP : P.rels ⊆ mΩRels S Ω) :
    B.history = thetaProj S B.right :=
  qHistory_eq_top hP B.band₃

/-- The history has one letter for each cell of the q-band of the right side. -/
theorem history_length {Ω : Set (FreeGroup Y)} (hP : P.rels ⊆ mΩRels S Ω) :
    B.history.length = B.height :=
  qHistory_length hP B.band₃

/-- A decomposition of a trapezium into θ-bands glued up to spelling (`SpTrapezium`), with the
bottom, top and history read off the contour (Lemma 7.1 of W25 applied to the trapezium). -/
structure Decomp extends SpTrapezium S D where
  tbot_eq : toSpTrapezium.tbot = B.bottom
  ttop_eq : toSpTrapezium.ttop = B.top
  history_eq : toSpTrapezium.history = B.history

end TrapeziumBoundary

section Lemma72Boundary

variable {S : SMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
  {w : Word S.Gen} {D : Diagram P w}

/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20) in the form of the paper, for a trapezium given by its
contour and a decomposition into θ-bands: the label of the bottom spells an admissible word `W`,
the label of the top an admissible word `W'`, and there is a reduced computation `W → ⋯ → W'`
whose history is the history of the trapezium; its length is the height, and the base of the
trapezium is the base of `W`. -/
theorem TrapeziumBoundary.exists_reducedComp_of_decomp (hcyc : S.cyclic = true)
    (hP : P.rels ⊆ mΩRels S Ω) (hD : D.DipoleFree) (B : TrapeziumBoundary S D) (T : B.Decomp) :
    ∃ W W' : SMachineEmulation.Word Q Y, Spells S B.bottom W ∧ Spells S B.top W' ∧
      S.ReducedComp W B.history W' ∧ B.history.length = B.height ∧
        B.base = S.toHardware.base W := by
  obtain ⟨W, W', h1, h2, h3, -, h5⟩ := T.toSpTrapezium.exists_reducedComp hcyc hP hD
  rw [T.tbot_eq] at h1
  rw [T.ttop_eq] at h2
  rw [T.history_eq] at h3
  refine ⟨W, W', h1, h2, h3, B.history_length hP, ?_⟩
  rw [← h5, SpTrapezium.base, T.tbot_eq]
  rfl

end Lemma72Boundary

end SDiagram

end BurnsideDehn
