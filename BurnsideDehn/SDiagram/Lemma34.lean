/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import SMachineEmulation.SMachine.Turn

/-!
# Lemma 3.4 of W20: computations with base `Q_iQ_i⁻¹`

Lemma 3.4 of W20 (Lemma 2.5 of W25, after Lemma 3.6 of Ol'shanskii–Sapir): let `W₀ → ⋯ → W_t` be a
reduced computation with base `Q_iQ_i⁻¹` (respectively `Q_i⁻¹Q_i`) in which every rule multiplies
the `Q_iQ_{i+1}`-sector by a letter on the left (respectively the `Q_{i-1}Q_i`-sector on the
right), different rules using different letters. With `u_j` the tape word of `W_j`:

* `|u_j| ≤ max(|u_0|, |u_t|)` for every `j`;
* the history is `H₁ H₂^ℓ H₃` with `ℓ ≥ 0`, `‖H₂‖ ≤ min(|u_0|, |u_t|)`, `‖H₁‖ ≤ |u_0|/2` and
  `‖H₃‖ ≤ |u_t|/2`.

The proof is `SMachineEmulation.SMachine.ReducedComp.lemma_2_5_left` and `..._right` of the
S-machine library (proved there under the numbering of W25); this file restates them under the
numbering of W20.

## Reading of the statement

* The base is `Q_iQ_i⁻¹` (two letters of the same part, the second inverted), as printed in both
  papers.
* "Different letters" means different letters of the tape alphabet `Y`: a rule and another rule
  may not use a letter and its inverse. Without this the conclusion fails: two rules multiplying by
  `a` and by `a⁻¹` give the reduced history `θ θ'` and the tape words `u, a u a⁻¹, u`, and
  `|a u a⁻¹| = |u| + 2` when `u` neither starts nor ends with a letter `a^{±1}`.
* The length `|u_j|` is the length of the reduced tape word (`FreeGroup.norm` of the product of the
  tape words, `Word.eraseStates`); on a base with one sector this is the tape word itself.
-/

namespace BurnsideDehn

open SMachineEmulation

universe u v w

variable {Q : Type u} {Y : Type v} {R : Type w} [DecidableEq Y] {S : SMachine Q Y R}

/-- **Lemma 3.4 of W20**, base `Q_iQ_i⁻¹`. In a reduced computation `W → ⋯ → W'` with base
`Q_iQ_i⁻¹` and history `h`, whose rules `r` (all satisfying `P`) multiply the `Q_iQ_{i+1}`-sector on
the left by the letter `x r` (that is, `α_{i+1,r} = x r`), different rules using different letters
of `Y`: every intermediate tape word has length at most `max(|u_0|, |u_t|)`, and
`h = H₁ H₂^ℓ H₃` with `2‖H₁‖ ≤ |u_0|`, `‖H₂‖ ≤ min(|u_0|, |u_t|)`, `2‖H₃‖ ≤ |u_t|`. -/
theorem lemma_3_4_left {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {i : Fin (S.N + 1)} (hB : S.base W = [(i, true), (i, false)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (i + 1) = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm) ∧
    ∃ H₁ H₂ H₃ : List (R × Bool), ∃ ℓ : ℕ, h = H₁ ++ (List.replicate ℓ H₂).flatten ++ H₃ ∧
      2 * H₁.length ≤ W.eraseStates.norm ∧
      H₂.length ≤ min W.eraseStates.norm W'.eraseStates.norm ∧
      2 * H₃.length ≤ W'.eraseStates.norm :=
  c.lemma_2_5_left hB P x hP hx hinj

/-- **Lemma 3.4 of W20**, base `Q_i⁻¹Q_i`: the same, for rules multiplying the `Q_{i-1}Q_i`-sector
on the right by the letter `x r` (that is, `ω_{i,r} = x r`). -/
theorem lemma_3_4_right {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {i : Fin (S.N + 1)} (hB : S.base W = [(i, false), (i, true)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).ω i = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm) ∧
    ∃ H₁ H₂ H₃ : List (R × Bool), ∃ ℓ : ℕ, h = H₁ ++ (List.replicate ℓ H₂).flatten ++ H₃ ∧
      2 * H₁.length ≤ W.eraseStates.norm ∧
      H₂.length ≤ min W.eraseStates.norm W'.eraseStates.norm ∧
      2 * H₃.length ≤ W'.eraseStates.norm :=
  c.lemma_2_5_right hB P x hP hx hinj

end BurnsideDehn
