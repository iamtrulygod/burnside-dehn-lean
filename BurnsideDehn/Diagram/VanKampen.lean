/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.Diagram.Constructions

/-!
# Van Kampen's lemma with area

For a presentation `P = ⟨X | R⟩` with an arbitrary set of cyclically reduced relators (Wagner,
arXiv:2010.05381, §1 and §2.1):

* a word `w` is equal in `F(X)` to a product of at most `k` conjugates of relators or their
  inverses if and only if there is a van Kampen diagram with contour label `w` and at most `k`
  cells (`BurnsideDehn.Diagram.vanKampen`);
* `w = 1` in `G` if and only if a diagram with contour label `w` exists
  (`BurnsideDehn.Diagram.nonempty_iff_isNull`);
* the area of a word, defined as the minimal area of a diagram (W20 §2.1), equals its algebraic
  area, the minimal number of conjugates (W20 §1) (`BurnsideDehn.Presentation.area_eq_algArea`),
  and a diagram of minimal area exists (`BurnsideDehn.Presentation.exists_diagram_area_eq`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures

universe u
variable {X : Type u}

namespace Diagram
variable {P : Presentation X}

/-- A diagram with contour label `R^ε` and at most one cell. -/
lemma exists_signedWord {r : Word X} (hr : r ∈ P.rels) (b : Bool) :
    ∃ D : Diagram P (signedWord r b), D.area ≤ 1 := by
  by_cases hne : r = []
  · subst hne
    exact ⟨(empty P).cast (by cases b <;> rfl), by simp⟩
  · cases b with
    | false => exact ⟨polygon hr hne, by simp⟩
    | true => exact ⟨(polygon hr hne).mirror, by simp⟩

/-- Van Kampen's lemma, algebra-to-diagram direction (W20 §1 and §2.1): if `w` is equal in `F(X)`
to a product of `k` conjugates of relators or their inverses, then some diagram with contour label
`w` has at most `k` cells. -/
theorem exists_of_isConjProduct {w : Word X} {k : ℕ} (h : P.IsConjProduct (FreeGroup.mk w) k) :
    ∃ D : Diagram P w, D.area ≤ k := by
  obtain ⟨l, rfl, hm, he⟩ := h
  have key : ∀ l : List (FreeGroup X × Word X × Bool), (∀ t ∈ l, t.2.1 ∈ P.rels) →
      ∃ v : Word X, FreeGroup.mk v = (l.map Presentation.conjFactor).prod ∧
        ∃ D : Diagram P v, D.area ≤ l.length := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl, empty P, by simp⟩
    | cons t l ih =>
      intro hm
      obtain ⟨v, hv, D, hD⟩ := ih (fun s hs => hm s (List.mem_cons_of_mem _ hs))
      obtain ⟨q, hq⟩ := Quot.exists_rep t.1
      have hq' : FreeGroup.mk q = t.1 := hq
      obtain ⟨E, hE⟩ := exists_signedWord (hm t List.mem_cons_self) t.2.2
      refine ⟨(q ++ signedWord t.2.1 t.2.2 ++ FreeGroup.invRev q) ++ v, ?_,
        (E.conjugate q).append D, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← hv]
        simp only [Presentation.conjFactor, ← hq', FreeGroup.inv_mk, FreeGroup.mul_mk]
      · have h1 := area_append_le (E.conjugate q) D
        have h2 := area_conjugate_le E q
        simp only [List.length_cons]
        omega
  obtain ⟨v, hv, D, hD⟩ := key l hm
  obtain ⟨E, hE⟩ := D.exists_of_free_eq (hv.trans he.symm)
  exact ⟨E, hE.trans hD⟩

/-- **Van Kampen's lemma with area** (W20 §1 and §2.1), in the "at most `k`" form: there is a
van Kampen diagram over `P` with contour label `w` and at most `k` cells if and only if `w` is
equal in `F(X)` to a product of at most `k` conjugates of relators or their inverses. -/
theorem vanKampen {w : Word X} {k : ℕ} :
    (∃ D : Diagram P w, D.area ≤ k) ↔ ∃ j ≤ k, P.IsConjProduct (FreeGroup.mk w) j := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨j, hj, h⟩ := D.exists_isConjProduct
    exact ⟨j, hj.trans hD, h⟩
  · rintro ⟨j, hj, h⟩
    obtain ⟨D, hD⟩ := exists_of_isConjProduct h
    exact ⟨D, hD.trans hj⟩

/-- Van Kampen's lemma (W20 §2.1): a word represents the identity of `G` if and only if it is the
contour label of a van Kampen diagram. -/
theorem nonempty_iff_isNull {w : Word X} : Nonempty (Diagram P w) ↔ P.IsNull w := by
  constructor
  · rintro ⟨D⟩
    exact D.isNull
  · intro h
    obtain ⟨k, hk⟩ := Presentation.isNull_iff_exists_isConjProduct.mp h
    obtain ⟨D, -⟩ := exists_of_isConjProduct hk
    exact ⟨D⟩

end Diagram

namespace Presentation
variable (P : Presentation X)

/-- The area `Area(W)` of a word (W20 §2.1): the minimal area of a van Kampen diagram over `P`
with contour label `W`. It is `0` by convention when no such diagram exists, that is when `W ≠ 1`
in `G` (`Diagram.nonempty_iff_isNull`). -/
noncomputable def area (w : Word X) : ℕ := sInf (Set.range fun D : Diagram P w => D.area)

variable {P}

lemma area_le {w : Word X} (D : Diagram P w) : P.area w ≤ D.area :=
  Nat.sInf_le ⟨D, rfl⟩

/-- A diagram of minimal area exists for every word equal to `1` in `G` (W20 §2.1). -/
theorem exists_diagram_area_eq {w : Word X} (h : P.IsNull w) :
    ∃ D : Diagram P w, D.area = P.area w := by
  obtain ⟨D⟩ := Diagram.nonempty_iff_isNull.mpr h
  exact Nat.sInf_mem (s := Set.range fun D : Diagram P w => D.area) ⟨D.area, D, rfl⟩

lemma sInf_eq_of_forall_exists_le {S T : Set ℕ}
    (h : ∀ k, (∃ s ∈ S, s ≤ k) ↔ ∃ t ∈ T, t ≤ k) : sInf S = sInf T := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rcases T.eq_empty_or_nonempty with hT | ⟨t, ht⟩
    · rw [hS, hT]
    · obtain ⟨s, hs, -⟩ := (h t).mpr ⟨t, ht, le_rfl⟩
      exact absurd hs (hS ▸ Set.notMem_empty s)
  · have hT : T.Nonempty := by
      obtain ⟨s, hs⟩ := hS
      obtain ⟨t, ht, -⟩ := (h s).mp ⟨s, hs, le_rfl⟩
      exact ⟨t, ht⟩
    apply le_antisymm
    · obtain ⟨s, hs, hst⟩ := (h (sInf T)).mpr ⟨sInf T, Nat.sInf_mem hT, le_rfl⟩
      exact (Nat.sInf_le hs).trans hst
    · obtain ⟨t, ht, hts⟩ := (h (sInf S)).mp ⟨sInf S, Nat.sInf_mem hS, le_rfl⟩
      exact (Nat.sInf_le ht).trans hts

/-- The two definitions of the area of a word in W20 agree: the minimal area of a van Kampen
diagram with contour label `W` (§2.1) equals the minimal number `k` of factors in an expression
`W = ∏_{i=1}^{k} fᵢ Rᵢ^{εᵢ} fᵢ⁻¹` in `F(X)` (§1). -/
theorem area_eq_algArea (w : Word X) : P.area w = P.algArea w := by
  apply sInf_eq_of_forall_exists_le
  intro k
  constructor
  · rintro ⟨_, ⟨D, rfl⟩, hD⟩
    obtain ⟨j, hj, h⟩ := Diagram.vanKampen.mp ⟨D, hD⟩
    exact ⟨j, h, hj⟩
  · rintro ⟨j, h, hj⟩
    obtain ⟨D, hD⟩ := Diagram.vanKampen.mpr ⟨j, hj, h⟩
    exact ⟨D.area, ⟨D, rfl⟩, hD⟩

end Presentation

end BurnsideDehn
