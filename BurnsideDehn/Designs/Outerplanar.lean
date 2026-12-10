/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib

/-!
# A vertex of degree at most two in an outerplanar graph

The last step of the proof of Theorem 8.2 of Ol'shanskii (arXiv:1710.00550) uses that an
outerplanar graph has a vertex of degree at most `2` (Harary, *Graph theory*, Corollary 11.9).
Mathlib has no planar graphs, so we prove the special case needed: the vertices are points of a
line (a circle cut open at some point) and no two edges interleave. Then some vertex has at most
two neighbours (`exists_le_two_neighbours`).

The proof: if some edge has a vertex strictly between its ends, take such an edge `(a, b)` with
the fewest vertices between its ends, and the first vertex `v` after `a`; its neighbours are `a`
and the next vertex after `v`. Otherwise every neighbour of the first vertex is the next vertex.
-/

namespace BurnsideDehn.Designs

/-- **Outerplanar graphs have a vertex of degree at most two.** A finite nonempty set of points of
`ℤ` with a symmetric irreflexive adjacency relation whose edges do not interleave has a vertex
with at most two neighbours. -/
theorem exists_le_two_neighbours (V : Finset ℤ) (hV : V.Nonempty) (adj : ℤ → ℤ → Prop)
    (hsymm : ∀ a ∈ V, ∀ b ∈ V, adj a b → adj b a) (hirr : ∀ a ∈ V, ¬ adj a a)
    (hnc : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, adj a b → adj c d → ¬ (a < c ∧ c < b ∧ b < d)) :
    ∃ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, adj v x → adj v y → adj v z →
      x = y ∨ x = z ∨ y = z := by
  classical
  -- a vertex whose neighbours are `a` or the next vertex has at most two neighbours
  have key : ∀ v a, (∀ u ∈ V, adj v u → u = a ∨ (v < u ∧ ∀ z ∈ V, v < z → u ≤ z)) →
      ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, adj v x → adj v y → adj v z → x = y ∨ x = z ∨ y = z := by
    intro v a h x hx y hy z hz ax ay az
    rcases h x hx ax with rfl | ⟨x1, x2⟩ <;> rcases h y hy ay with rfl | ⟨y1, y2⟩ <;>
      rcases h z hz az with rfl | ⟨z1, z2⟩
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inl (le_antisymm (x2 y hy y1) (y2 x hx x1))
      | exact Or.inr (Or.inl (le_antisymm (x2 z hz z1) (z2 x hx x1)))
      | exact Or.inr (Or.inr (le_antisymm (y2 z hz z1) (z2 y hy y1)))
  set P := (V ×ˢ V).filter
    (fun p : ℤ × ℤ => p.1 < p.2 ∧ adj p.1 p.2 ∧ ∃ z ∈ V, p.1 < z ∧ z < p.2) with hPdef
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image P
      (fun p => (V.filter fun z => p.1 < z ∧ z < p.2).card) hP
    obtain ⟨a, b⟩ := p
    simp only [hPdef, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab, hadj, z0, hz0, hz0a, hz0b⟩ := hp
    set M := V.filter fun z => a < z ∧ z < b with hM
    have hMne : M.Nonempty := ⟨z0, Finset.mem_filter.2 ⟨hz0, hz0a, hz0b⟩⟩
    have hvM : M.min' hMne ∈ M := Finset.min'_mem M hMne
    set v := M.min' hMne with hv
    rw [hM, Finset.mem_filter] at hvM
    obtain ⟨hvV, hav, hvb⟩ := hvM
    have hvmin : ∀ z ∈ V, a < z → z < b → v ≤ z := fun z hz h1 h2 =>
      Finset.min'_le M z (Finset.mem_filter.2 ⟨hz, h1, h2⟩)
    refine ⟨v, hvV, key v a ?_⟩
    intro u hu huv
    rcases lt_trichotomy u a with h | h | h
    · exact absurd ⟨h, hav, hvb⟩ (hnc u hu v hvV a ha b hb (hsymm _ hvV _ hu huv) hadj)
    · exact Or.inl h
    · have hvu : v < u := by
        rcases lt_trichotomy u v with h' | h' | h'
        · rcases lt_or_ge u b with h'' | h''
          · exact absurd (hvmin u hu h h'') (not_le.2 h')
          · omega
        · rw [h'] at huv
          exact absurd huv (hirr v hvV)
        · exact h'
      right
      refine ⟨hvu, fun z hz hvz => ?_⟩
      by_contra hzu
      push Not at hzu
      rcases lt_or_ge b u with hbu | hub
      · exact hnc a ha b hb v hvV u hu hadj huv ⟨hav, hvb, hbu⟩
      · have hmem : (v, u) ∈ P := by
          simp only [hPdef, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hvV, hu⟩, hvu, huv, z, hz, hvz, hzu⟩
        have hle := hmin _ hmem
        have hsub : (V.filter fun z => v < z ∧ z < u) ⊂ M := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨v, Finset.mem_filter.2 ⟨hvV, hav, hvb⟩, by simp⟩
          · intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, by omega, by omega⟩
        exact absurd hle (not_le.2 (Finset.card_lt_card hsub))
  · refine ⟨V.min' hV, Finset.min'_mem V hV, key _ (V.min' hV) ?_⟩
    intro u hu huv
    right
    have hvu : V.min' hV < u := by
      refine lt_of_le_of_ne (Finset.min'_le V u hu) (fun e => ?_)
      rw [e] at huv
      exact hirr u hu huv
    refine ⟨hvu, fun z hz hvz => ?_⟩
    by_contra hzu
    push Not at hzu
    exact hP ⟨(V.min' hV, u), by
      simp only [hPdef, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.min'_mem V hV, hu⟩, hvu, huv, z, hz, hvz, hzu⟩⟩

end BurnsideDehn.Designs
