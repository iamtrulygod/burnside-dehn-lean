/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumBoundary

/-!
# Words along a corridor between two θ-bands

Two consecutive θ-bands of a trapezium are separated by a corridor without cells. Read along the
corridor, the darts of the side of the lower band (`A`) and those of the side of the upper band
(`B`, read backwards) are matched in pairs `x, edge x` that do not interleave. This file contains
the combinatorics of such matchings, for any involution `e` of a type of darts and any labelling `ℓ`
with `ℓ (e x) = ℓ(x)⁻¹`:

* `tapeRed_nil_of_closed`: a list of darts without state letters, closed under `e`, whose pairs do
  not interleave, has a label that cancels completely by tape cancellations (`TapeRed`).
* `exists_tapeRed_corridor`: if `A ++ B` is closed under `e`, its pairs do not interleave, and the
  darts with state letters are matched between `A` and `B`, then the label of `A` and the inverse of
  the label of `B` have a common reduct by tape cancellations; `exists_tapeRed_corridor_ends` adds
  the common first and last letters of the two sides.

It also contains congruence properties of `TapeRed`.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

namespace SDiagram

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R}

/-! ### Congruence properties of tape cancellations -/

section TapeRedLemmas

lemma TapeStep.append_left (L₀ : Word S.Gen) {L L' : Word S.Gen} (h : TapeStep S L L') :
    TapeStep S (L₀ ++ L) (L₀ ++ L') := by
  obtain ⟨L₁, L₂, x, b, hx, rfl, rfl⟩ := h
  exact ⟨L₀ ++ L₁, L₂, x, b, hx, by simp, by simp⟩

lemma TapeStep.append_right {L L' : Word S.Gen} (h : TapeStep S L L') (L₀ : Word S.Gen) :
    TapeStep S (L ++ L₀) (L' ++ L₀) := by
  obtain ⟨L₁, L₂, x, b, hx, rfl, rfl⟩ := h
  exact ⟨L₁, L₂ ++ L₀, x, b, hx, by simp, by simp⟩

lemma TapeStep.invRev {L L' : Word S.Gen} (h : TapeStep S L L') :
    TapeStep S (FreeGroup.invRev L) (FreeGroup.invRev L') := by
  obtain ⟨L₁, L₂, x, b, hx, rfl, rfl⟩ := h
  refine ⟨FreeGroup.invRev L₂, FreeGroup.invRev L₁, x, b, hx, ?_, by simp⟩
  simp [FreeGroup.invRev]

lemma tapeStep_cancel {x : S.Gen} (b : Bool) (hx : isQ S x = false) (L : Word S.Gen) :
    TapeStep S ((x, b) :: (x, !b) :: L) L :=
  ⟨[], L, x, b, hx, rfl, rfl⟩

lemma TapeRed.refl (L : Word S.Gen) : TapeRed S L L := Relation.ReflTransGen.refl

lemma TapeRed.trans {L₁ L₂ L₃ : Word S.Gen} (h₁ : TapeRed S L₁ L₂) (h₂ : TapeRed S L₂ L₃) :
    TapeRed S L₁ L₃ :=
  Relation.ReflTransGen.trans h₁ h₂

lemma TapeRed.single {L L' : Word S.Gen} (h : TapeStep S L L') : TapeRed S L L' :=
  Relation.ReflTransGen.single h

lemma TapeRed.append_left (L₀ : Word S.Gen) {L L' : Word S.Gen} (h : TapeRed S L L') :
    TapeRed S (L₀ ++ L) (L₀ ++ L') :=
  Relation.ReflTransGen.lift (fun L => L₀ ++ L) (fun _ _ h => h.append_left L₀) _ _ h

lemma TapeRed.append_right {L L' : Word S.Gen} (h : TapeRed S L L') (L₀ : Word S.Gen) :
    TapeRed S (L ++ L₀) (L' ++ L₀) :=
  Relation.ReflTransGen.lift (fun L => L ++ L₀) (fun _ _ h => h.append_right L₀) _ _ h

lemma TapeRed.append {L₁ L₁' L₂ L₂' : Word S.Gen} (h₁ : TapeRed S L₁ L₁')
    (h₂ : TapeRed S L₂ L₂') : TapeRed S (L₁ ++ L₂) (L₁' ++ L₂') :=
  (h₁.append_right L₂).trans (h₂.append_left L₁')

lemma TapeRed.cons (p : S.Gen × Bool) {L L' : Word S.Gen} (h : TapeRed S L L') :
    TapeRed S (p :: L) (p :: L') := by
  simpa using h.append_left [p]

lemma TapeRed.invRev {L L' : Word S.Gen} (h : TapeRed S L L') :
    TapeRed S (FreeGroup.invRev L) (FreeGroup.invRev L') :=
  Relation.ReflTransGen.lift FreeGroup.invRev (fun _ _ h => TapeStep.invRev h) _ _ h

end TapeRedLemmas

/-! ### Non-interleaving matchings -/

section Matching

local infixl:50 " <+ " => List.Sublist

variable {α : Type*} (e : α → α)

/-- A list closed under `e`. -/
def ClosedUnder (L : List α) : Prop := ∀ x ∈ L, e x ∈ L

/-- No two pairs `x, e x` and `y, e y` interleave along the list. -/
def NonCrossing (L : List α) : Prop := ∀ x y, ¬ [x, y, e x, e y] <+ L

variable {e}

lemma NonCrossing.sublist {L L' : List α} (h : NonCrossing e L) (hs : L' <+ L) :
    NonCrossing e L' :=
  fun x y hxy => h x y (hxy.trans hs)

lemma sublist_four {a b c d : α} (L₀ L₁ L₂ L₃ L₄ : List α) :
    [a, b, c, d] <+ L₀ ++ a :: L₁ ++ b :: L₂ ++ c :: L₃ ++ d :: L₄ := by
  have h4 : [d] <+ L₃ ++ d :: L₄ :=
    (List.Sublist.cons_cons d (List.nil_sublist L₄)).trans (List.sublist_append_right L₃ _)
  have h3 : [c, d] <+ L₂ ++ c :: (L₃ ++ d :: L₄) :=
    (List.Sublist.cons_cons c h4).trans (List.sublist_append_right L₂ _)
  have h2 : [b, c, d] <+ L₁ ++ b :: (L₂ ++ c :: (L₃ ++ d :: L₄)) :=
    (List.Sublist.cons_cons b h3).trans (List.sublist_append_right L₁ _)
  have h1 : [a, b, c, d] <+ L₀ ++ a :: (L₁ ++ b :: (L₂ ++ c :: (L₃ ++ d :: L₄))) :=
    (List.Sublist.cons_cons a h2).trans (List.sublist_append_right L₀ _)
  simpa only [List.append_assoc, List.cons_append] using h1

/-- If `d` comes first in `d :: (L₁ ++ e d :: L₂)`, an element of `L₁` cannot be matched with an
element of `L₂`. -/
lemma NonCrossing.not_cross {d z : α} {L₁ L₂ L₃ : List α}
    (h : NonCrossing e (d :: (L₁ ++ e d :: L₂) ++ L₃)) (hz : z ∈ L₁) (hez : e z ∈ L₂ ++ L₃) :
    False := by
  obtain ⟨P, P', rfl⟩ := List.append_of_mem hz
  obtain ⟨U, V, hUV⟩ := List.append_of_mem hez
  apply h d z
  have e1 : d :: (P ++ z :: P' ++ e d :: L₂) ++ L₃ =
      [] ++ d :: P ++ z :: P' ++ e d :: (L₂ ++ L₃) := by simp
  rw [e1, hUV]
  simpa only [List.append_assoc, List.cons_append] using sublist_four [] P P' U V

variable (ℓ : α → S.Gen × Bool)

/-- **Closed lists cancel.** A list of darts without state letters, without repetitions, closed
under `e` and whose pairs do not interleave, has a label that cancels completely by tape
cancellations. -/
theorem tapeRed_nil_of_closed (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x)
    (hℓ : ∀ x, ℓ (e x) = ((ℓ x).1, !(ℓ x).2)) : ∀ (n : ℕ) (L : List α), L.length ≤ n →
      L.Nodup → ClosedUnder e L → NonCrossing e L → (∀ x ∈ L, isQ S (ℓ x).1 = false) →
        TapeRed S (L.map ℓ) []
  | _, [], _, _, _, _, _ => TapeRed.refl _
  | 0, _ :: _, hl, _, _, _, _ => by simp at hl
  | n + 1, d :: L', hl, hn, hc, hnc, hq => by
    have hd' : e d ∈ L' := by
      rcases List.mem_cons.mp (hc d List.mem_cons_self) with h | h
      · exact absurd h (hne d)
      · exact h
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hd'
    have hn' := List.nodup_cons.mp hn
    have hn2 := List.nodup_append.mp hn'.2
    have hedL₁ : e d ∉ L₁ := fun h => hn2.2.2 _ h _ List.mem_cons_self rfl
    have hedL₂ : e d ∉ L₂ := (List.nodup_cons.mp hn2.2.1).1
    have hdL₁ : d ∉ L₁ := fun h => hn'.1 (List.mem_append_left _ h)
    have hdL₂ : d ∉ L₂ := fun h => hn'.1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hdisj : ∀ z ∈ L₁, z ∉ L₂ := fun z h1 h2 =>
      hn2.2.2 _ h1 _ (List.mem_cons_of_mem _ h2) rfl
    have hnc' : NonCrossing e (d :: (L₁ ++ e d :: L₂) ++ []) := by simpa using hnc
    have hc₁ : ClosedUnder e L₁ := by
      intro z hz
      have hez := hc z (by simp [hz])
      simp only [List.mem_cons, List.mem_append] at hez
      rcases hez with h | h | h | h
      · exact absurd (show e d ∈ L₁ by rw [← h, he]; exact hz) hedL₁
      · exact h
      · exact absurd (show d ∈ L₁ by rw [← he d, ← h, he]; exact hz) hdL₁
      · exact (hnc'.not_cross hz (by simp [h])).elim
    have hc₂ : ClosedUnder e L₂ := by
      intro z hz
      have hez := hc z (by simp [hz])
      simp only [List.mem_cons, List.mem_append] at hez
      rcases hez with h | h | h | h
      · exact absurd (show e d ∈ L₂ by rw [← h, he]; exact hz) hedL₂
      · exact absurd (show z ∈ L₁ by rw [← he z]; exact hc₁ _ h) (fun h' => hdisj z h' hz)
      · exact absurd (show d ∈ L₂ by rw [← he d, ← h, he]; exact hz) hdL₂
      · exact h
    have hs₁ : L₁ <+ d :: (L₁ ++ e d :: L₂) :=
      (List.sublist_append_left L₁ _).trans (List.sublist_cons_self d _)
    have hs₂ : L₂ <+ d :: (L₁ ++ e d :: L₂) :=
      ((List.sublist_cons_self (e d) L₂).trans (List.sublist_append_right L₁ _)).trans
        (List.sublist_cons_self d _)
    have hl' : L₁.length + L₂.length + 1 ≤ n := by
      simp only [List.length_cons, List.length_append] at hl
      omega
    have h₁ := tapeRed_nil_of_closed he hne hℓ n L₁ (by omega) (hs₁.nodup hn) hc₁
      (hnc.sublist hs₁) (fun x hx => hq x (hs₁.subset hx))
    have h₂ := tapeRed_nil_of_closed he hne hℓ n L₂ (by omega) (hs₂.nodup hn) hc₂
      (hnc.sublist hs₂) (fun x hx => hq x (hs₂.subset hx))
    have hqd : isQ S (ℓ d).1 = false := hq d List.mem_cons_self
    have e1 : (d :: (L₁ ++ e d :: L₂)).map ℓ = ℓ d :: (L₁.map ℓ ++ ℓ (e d) :: L₂.map ℓ) := by
      simp
    rw [e1]
    refine (TapeRed.cons _ (h₁.append_right _)).trans ?_
    rw [List.nil_append, hℓ]
    exact (TapeRed.single (tapeStep_cancel _ hqd _)).trans h₂

/-- **The corridor lemma for words.** Let `A ++ B` be a list of darts without repetitions, closed
under `e`, whose pairs do not interleave, and in which the darts with state letters of `A` are
matched with darts of `B` and conversely. Then the label of `A` and the inverse of the label of `B`
have a common reduct by tape cancellations. -/
theorem exists_tapeRed_corridor (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x)
    (hℓ : ∀ x, ℓ (e x) = ((ℓ x).1, !(ℓ x).2)) : ∀ (n : ℕ) (A B : List α),
      A.length + B.length ≤ n → (A ++ B).Nodup → ClosedUnder e (A ++ B) →
      NonCrossing e (A ++ B) → (∀ x ∈ A, isQ S (ℓ x).1 = true → e x ∈ B) →
      (∀ x ∈ B, isQ S (ℓ x).1 = true → e x ∈ A) →
        ∃ M, TapeRed S (A.map ℓ) M ∧ TapeRed S (FreeGroup.invRev (B.map ℓ)) M
  | n, [], B, _, hn, hc, hnc, _, hqB => by
    refine ⟨[], TapeRed.refl _, ?_⟩
    have h := tapeRed_nil_of_closed ℓ he hne hℓ _ B le_rfl (by simpa using hn)
      (by simpa using hc) (by simpa using hnc) (fun x hx => by
        cases h : isQ S (ℓ x).1
        · rfl
        · exact absurd (hqB x hx h) (by simp))
    simpa using h.invRev
  | 0, _ :: _, _, hl, _, _, _, _, _ => by simp at hl
  | n + 1, d :: A', B, hl, hn, hc, hnc, hqA, hqB => by
    have hqe : ∀ x, isQ S (ℓ (e x)).1 = isQ S (ℓ x).1 := fun x => by rw [hℓ]
    have hn' := List.nodup_cons.mp hn
    have hnAB := List.nodup_append.mp hn'.2
    have hdA : d ∉ A' := fun h => hn'.1 (List.mem_append_left _ h)
    have hdB : d ∉ B := fun h => hn'.1 (List.mem_append_right _ h)
    have hdisj : ∀ z ∈ A', z ∉ B := fun z h1 h2 => hnAB.2.2 _ h1 _ h2 rfl
    by_cases hda : e d ∈ A'
    · -- `d` is matched inside `A`
      obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hda
      have hnA := List.nodup_append.mp hnAB.1
      have hedA₁ : e d ∉ A₁ := fun h => hnA.2.2 _ h _ List.mem_cons_self rfl
      have hedA₂ : e d ∉ A₂ := (List.nodup_cons.mp hnA.2.1).1
      have hedB : e d ∉ B := fun h => hdisj _ (by simp) h
      have hA₁A₂ : ∀ z ∈ A₁, z ∉ A₂ := fun z h1 h2 =>
        hnA.2.2 _ h1 _ (List.mem_cons_of_mem _ h2) rfl
      have hA₁B : ∀ z ∈ A₁, z ∉ B := fun z h1 h2 => hdisj z (by simp [h1]) h2
      have hA₂B : ∀ z ∈ A₂, z ∉ B := fun z h1 h2 => hdisj z (by simp [h1]) h2
      have hdA₁ : d ∉ A₁ := fun h => hdA (by simp [h])
      have hdA₂ : d ∉ A₂ := fun h => hdA (by simp [h])
      have hqd : isQ S (ℓ d).1 = false := by
        cases h : isQ S (ℓ d).1
        · rfl
        · exact absurd (hqA d List.mem_cons_self h) hedB
      have hnc' : NonCrossing e (d :: (A₁ ++ e d :: A₂) ++ B) := hnc
      have hc₁ : ClosedUnder e A₁ := by
        intro z hz
        have hez := hc z (by simp [hz])
        simp only [List.cons_append, List.mem_cons, List.append_assoc, List.mem_append] at hez
        rcases hez with h | h | h | h | h
        · exact absurd (show e d ∈ A₁ by rw [← h, he]; exact hz) hedA₁
        · exact h
        · exact absurd (show d ∈ A₁ by rw [← he d, ← h, he]; exact hz) hdA₁
        · exact (hnc'.not_cross hz (by simp [h])).elim
        · exact (hnc'.not_cross hz (by simp [h])).elim
      have hq₁ : ∀ x ∈ A₁, isQ S (ℓ x).1 = false := fun x hx => by
        cases h : isQ S (ℓ x).1
        · rfl
        · exact absurd (hqA x (by simp [hx]) h) (hA₁B _ (hc₁ x hx))
      have hs₁ : A₁ <+ d :: (A₁ ++ e d :: A₂) ++ B :=
        ((List.sublist_append_left A₁ _).trans (List.sublist_cons_self d _)).trans
          (List.sublist_append_left _ B)
      have hs₂ : A₂ ++ B <+ d :: (A₁ ++ e d :: A₂) ++ B := by
        apply List.Sublist.append_right
        exact ((List.sublist_cons_self (e d) A₂).trans (List.sublist_append_right A₁ _)).trans
          (List.sublist_cons_self d _)
      have hl' : A₁.length + (A₂.length + B.length) + 1 ≤ n := by
        simp only [List.length_cons, List.length_append] at hl
        omega
      have h₁ := tapeRed_nil_of_closed ℓ he hne hℓ n A₁ (by omega) (hs₁.nodup hn) hc₁
        (hnc.sublist hs₁) hq₁
      have hc₂ : ClosedUnder e (A₂ ++ B) := by
        intro z hz
        have hez := hc z (by
          rcases List.mem_append.mp hz with h | h
          · simp [h]
          · simp [h])
        simp only [List.cons_append, List.mem_cons, List.append_assoc, List.mem_append] at hez
        have hzA₁ : z ∉ A₁ := fun h => by
          rcases List.mem_append.mp hz with h' | h'
          · exact hA₁A₂ z h h'
          · exact hA₁B z h h'
        rcases hez with h | h | h | h | h
        · exfalso
          have : z = e d := by rw [← h, he]
          rw [this] at hz
          rcases List.mem_append.mp hz with h' | h'
          · exact hedA₂ h'
          · exact hedB h'
        · exact absurd (show z ∈ A₁ by rw [← he z]; exact hc₁ _ h) hzA₁
        · exfalso
          have : z = d := by rw [← he z, h, he]
          rw [this] at hz
          rcases List.mem_append.mp hz with h' | h'
          · exact hdA₂ h'
          · exact hdB h'
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
      obtain ⟨M, hM₁, hM₂⟩ := exists_tapeRed_corridor he hne hℓ n A₂ B (by omega)
        (hs₂.nodup hn) hc₂ (hnc.sublist hs₂)
        (fun x hx hq => hqA x (by simp [hx]) hq)
        (fun x hx hq => by
          have h := hqB x hx hq
          simp only [List.mem_cons, List.mem_append] at h
          rcases h with h | h | h | h
          · rw [← hqe, h, hqd] at hq
            exact absurd hq (by simp)
          · exact absurd hx (hA₁B _ (by rw [← he x]; exact hc₁ _ h))
          · exact absurd hx (show x ∉ B by rw [show x = d by rw [← he x, h, he]]; exact hdB)
          · exact h)
      refine ⟨M, ?_, hM₂⟩
      have e1 : (d :: (A₁ ++ e d :: A₂)).map ℓ = ℓ d :: (A₁.map ℓ ++ ℓ (e d) :: A₂.map ℓ) := by
        simp
      rw [e1]
      refine (TapeRed.cons _ (h₁.append_right _)).trans ?_
      rw [List.nil_append, hℓ]
      exact (TapeRed.single (tapeStep_cancel _ hqd _)).trans hM₁
    · -- `d` is matched with a dart of `B`
      have hdb : e d ∈ B := by
        have h := hc d (by simp)
        simp only [List.cons_append, List.mem_cons, List.mem_append] at h
        rcases h with h | h | h
        · exact absurd h (hne d)
        · exact absurd h hda
        · exact h
      obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hdb
      have hnB := List.nodup_append.mp hnAB.2.1
      have hedB₁ : e d ∉ B₁ := fun h => hnB.2.2 _ h _ List.mem_cons_self rfl
      have hedB₂ : e d ∉ B₂ := (List.nodup_cons.mp hnB.2.1).1
      have hB₁B₂ : ∀ z ∈ B₁, z ∉ B₂ := fun z h1 h2 =>
        hnB.2.2 _ h1 _ (List.mem_cons_of_mem _ h2) rfl
      have hA'B₂ : ∀ z ∈ A', z ∉ B₂ := fun z h1 h2 => hdisj z h1 (by simp [h2])
      have hA'B₁ : ∀ z ∈ A', z ∉ B₁ := fun z h1 h2 => hdisj z h1 (by simp [h2])
      have hedA : e d ∉ A' := hda
      have hdB₁ : d ∉ B₁ := fun h => hdB (by simp [h])
      have hdB₂ : d ∉ B₂ := fun h => hdB (by simp [h])
      have hnc' : NonCrossing e (d :: (A' ++ B₁ ++ e d :: B₂) ++ []) := by
        simpa only [List.cons_append, List.append_assoc, List.append_nil] using hnc
      have hc₁ : ClosedUnder e (A' ++ B₁) := by
        intro z hz
        have hez := hc z (by
          rcases List.mem_append.mp hz with h | h
          · simp [h]
          · simp [h])
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hez
        rcases hez with h | h | h | h | h
        · exfalso
          have : z = e d := by rw [← h, he]
          rw [this] at hz
          rcases List.mem_append.mp hz with h' | h'
          · exact hedA h'
          · exact hedB₁ h'
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · exfalso
          have : z = d := by rw [← he z, h, he]
          rw [this] at hz
          rcases List.mem_append.mp hz with h' | h'
          · exact hdA h'
          · exact hdB₁ h'
        · exact (hnc'.not_cross hz (by simp [h])).elim
      have hc₂ : ClosedUnder e B₂ := by
        intro z hz
        have hez := hc z (by simp [hz])
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hez
        have hzA : z ∉ A' := fun h => hA'B₂ z h hz
        have hzB₁ : z ∉ B₁ := fun h => hB₁B₂ z h hz
        rcases hez with h | h | h | h | h
        · exact absurd (show e d ∈ B₂ by rw [← h, he]; exact hz) hedB₂
        · exact absurd (by rw [← he z]; exact hc₁ _ (List.mem_append_left _ h))
            (fun h' : z ∈ A' ++ B₁ => by
              rcases List.mem_append.mp h' with h'' | h''
              · exact hzA h''
              · exact hzB₁ h'')
        · exact absurd (by rw [← he z]; exact hc₁ _ (List.mem_append_right _ h))
            (fun h' : z ∈ A' ++ B₁ => by
              rcases List.mem_append.mp h' with h'' | h''
              · exact hzA h''
              · exact hzB₁ h'')
        · exact absurd (show d ∈ B₂ by rw [← he d, ← h, he]; exact hz) hdB₂
        · exact h
      have hq₂ : ∀ x ∈ B₂, isQ S (ℓ x).1 = false := fun x hx => by
        cases h : isQ S (ℓ x).1
        · rfl
        · have h1 := hqB x (by simp [hx]) h
          have h2 := hc₂ x hx
          simp only [List.mem_cons] at h1
          rcases h1 with h1 | h1
          · rw [h1] at h2
            exact absurd h2 (fun h' => hdB (by simp [h']))
          · exact absurd h2 (hA'B₂ _ h1)
      have hs₁ : A' ++ B₁ <+ d :: A' ++ (B₁ ++ e d :: B₂) := by
        have : d :: A' ++ (B₁ ++ e d :: B₂) = d :: (A' ++ B₁ ++ e d :: B₂) := by simp
        rw [this]
        exact ((List.sublist_append_left (A' ++ B₁) _).trans (List.sublist_cons_self d _))
      have hs₂ : B₂ <+ d :: A' ++ (B₁ ++ e d :: B₂) :=
        (((List.sublist_cons_self (e d) B₂).trans (List.sublist_append_right B₁ _)).trans
          (List.sublist_append_right _ _))
      have hl' : A'.length + B₁.length + B₂.length + 1 ≤ n := by
        simp only [List.length_cons, List.length_append] at hl
        omega
      have h₂ := tapeRed_nil_of_closed ℓ he hne hℓ n B₂ (by omega) (hs₂.nodup hn) hc₂
        (hnc.sublist hs₂) hq₂
      obtain ⟨M, hM₁, hM₂⟩ := exists_tapeRed_corridor he hne hℓ n A' B₁ (by omega)
        (hs₁.nodup hn) hc₁ (hnc.sublist hs₁)
        (fun x hx hq => by
          have h := hqA x (by simp [hx]) hq
          simp only [List.mem_append, List.mem_cons] at h
          rcases h with h | h | h
          · exact h
          · exact absurd (show x = d by rw [← he x, h, he]) (fun h' => hdA (h' ▸ hx))
          · exact absurd hx (show x ∉ A' from fun h' =>
              hA'B₂ x h' (by rw [← he x]; exact hc₂ _ h)))
        (fun x hx hq => by
          have h := hqB x (by simp [hx]) hq
          simp only [List.mem_cons] at h
          rcases h with h | h
          · exact absurd (show x = e d by rw [← h, he]) (fun h' => hedB₁ (h' ▸ hx))
          · exact h)
      refine ⟨ℓ d :: M, ?_, ?_⟩
      · simpa using TapeRed.cons (ℓ d) hM₁
      · have e1 : FreeGroup.invRev ((B₁ ++ e d :: B₂).map ℓ) =
            FreeGroup.invRev (B₂.map ℓ) ++ ℓ d :: FreeGroup.invRev (B₁.map ℓ) := by
          rw [List.map_append, List.map_cons, hℓ]
          simp [FreeGroup.invRev]
        rw [e1]
        have h3 := (h₂.invRev).append_right (ℓ d :: FreeGroup.invRev (B₁.map ℓ))
        simp only [FreeGroup.invRev_empty, List.nil_append] at h3
        exact h3.trans (TapeRed.cons _ hM₂)

/-- **Corridors glue up to tape cancellations.** Let `A` and `B` be the darts strictly inside the
two sides of a corridor between consecutive θ-bands, `A` read along one side and `B` along the other
in the opposite direction, under the hypotheses of `exists_tapeRed_corridor`, and let both sides
start with the letter `p` and end with `p'`. Then the words `p A p'` and `p B⁻¹ p'` have a common
reduct by tape cancellations. -/
theorem exists_tapeRed_corridor_ends (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x)
    (hℓ : ∀ x, ℓ (e x) = ((ℓ x).1, !(ℓ x).2)) (A B : List α) (hn : (A ++ B).Nodup)
    (hc : ClosedUnder e (A ++ B)) (hnc : NonCrossing e (A ++ B))
    (hA : ∀ x ∈ A, isQ S (ℓ x).1 = true → e x ∈ B)
    (hB : ∀ x ∈ B, isQ S (ℓ x).1 = true → e x ∈ A) (p p' : S.Gen × Bool) :
    ∃ M, TapeRed S (p :: A.map ℓ ++ [p']) M ∧
      TapeRed S (p :: FreeGroup.invRev (B.map ℓ) ++ [p']) M := by
  obtain ⟨M, h₁, h₂⟩ := exists_tapeRed_corridor ℓ he hne hℓ _ A B le_rfl hn hc hnc hA hB
  exact ⟨p :: M ++ [p'], (h₁.cons p).append_right _, (h₂.cons p).append_right _⟩

end Matching

end SDiagram

end BurnsideDehn
