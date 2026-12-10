/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.Trapezium

/-!
# Trapezia glued up to spelling

`Trapezium` asks the trimmed top of each θ-band to be literally the trimmed bottom of the next one.
For the trapezia built from computations (Lemma 7.3 of W25) this fails: the top of the band of a
positive rule carries the words `α`, `ω` that the rule writes next to the state letters, while the
bottom of the next band carries the reduced tape words. For example, with one rule `r` that
writes `b` to the right of `q₀` and a rule `r₂` with empty domain, the computation
`q₀ b⁻¹ q₁ → q₀' q₁ → ⋯` with history `r r₂` has trimmed top `q₀' b b⁻¹ q₁` in its first band
and trimmed bottom `q₀' q₁` in its second, in every dipole-free diagram realizing it (both sides
are forced by the band lemma, `IsTBand.exists_admits`).

`SpTrapezium` is `Trapezium` with the gluing condition weakened to what the analysis of trapezia
uses: the two words spell the same S-machine word. Every `Trapezium` is one
(`Trapezium.toSpTrapezium`), and Lemma 7.2 holds for it with the same proof
(`SpTrapezium.exists_comp`, `SpTrapezium.exists_reducedComp`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- A **trapezium glued up to spelling**: a `Trapezium` whose consecutive θ-bands meet along words
that spell the same S-machine word (the trimmed top of `T_j` and the trimmed bottom of
`T_{j+1}`). -/
structure SpTrapezium (S : SMachine Q Y R) [DecidableEq Y] {P : Presentation S.Gen}
    {w : Word S.Gen} (D : Diagram P w) where
  /-- The height of the trapezium is `n + 1`. -/
  n : ℕ
  /-- `T_j` has `len j + 1` cells. -/
  len : Fin (n + 1) → ℕ
  /-- The cells of `T_j`. -/
  cell : (j : Fin (n + 1)) → Fin (len j + 1) → D.Cell
  /-- The `θ`-edges of `T_j`. -/
  dart : (j : Fin (n + 1)) → Fin (len j + 2) → D.Dart
  band : ∀ j, IsTBand D (len j + 1) (cell j) (dart j)
  first_tq : ∀ j, IsTQCell D (cell j 0)
  last_tq : ∀ j, IsTQCell D (cell j (Fin.last (len j)))
  glue : ∀ j : Fin n, ∀ V : SMachineEmulation.Word Q Y,
    Spells S (trimQ S (band j.castSucc).botLabel) V → Spells S (trimQ S (band j.succ).topLabel) V
  /-- The `q`-edges of the left side. -/
  left : Fin n → D.Dart
  left_q : ∀ j, isQ S (D.label (left j)).1 = true
  left_bot : ∀ j, left j ∈ arc (D.cellDarts (cell j.castSucc 0))
    (D.pairing.edge (dart j.castSucc (Fin.castSucc 0))) (dart j.castSucc (Fin.succ 0))
  left_top : ∀ j, D.pairing.edge (left j) ∈ arc (D.cellDarts (cell j.succ 0))
    (dart j.succ (Fin.succ 0)) (D.pairing.edge (dart j.succ (Fin.castSucc 0)))
  /-- The `q`-edges of the right side. -/
  right : Fin n → D.Dart
  right_q : ∀ j, isQ S (D.label (right j)).1 = true
  right_bot : ∀ j, right j ∈ arc (D.cellDarts (cell j.castSucc (Fin.last _)))
    (D.pairing.edge (dart j.castSucc (Fin.last _).castSucc)) (dart j.castSucc (Fin.last _).succ)
  right_top : ∀ j, D.pairing.edge (right j) ∈ arc (D.cellDarts (cell j.succ (Fin.last _)))
    (dart j.succ (Fin.last _).succ) (D.pairing.edge (dart j.succ (Fin.last _).castSucc))
  contour : ∃ (k : ℕ) (p₁ p₂ : Word S.Gen), w.rotate k = FreeGroup.invRev p₁ ++
    trimQ S (band 0).topLabel ++ p₂ ++ FreeGroup.invRev (trimQ S (band (Fin.last n)).botLabel)

namespace SpTrapezium

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen} {w : Word S.Gen}
  {D : Diagram P w} (T : SpTrapezium S D)

/-- The height of a trapezium: the number of its θ-bands. -/
def height : ℕ := T.n + 1

/-- The bottom `q₁ = tbot(T₀)` of a trapezium. -/
def tbot : Word S.Gen := trimQ S (T.band 0).topLabel

/-- The top `q₂ = ttop(T_n)` of a trapezium. -/
def ttop : Word S.Gen := trimQ S (T.band (Fin.last T.n)).botLabel

/-- The history of a trapezium: the rules of the cells of the q-band of its right side, read from
bottom to top (the `θ`-edges of the last cells of the bands, oriented upwards). -/
def history : List (R × Bool) :=
  thetaProj S (List.ofFn fun j => D.label (D.pairing.edge (T.dart j (Fin.last _))))

/-- The base of a trapezium: the base of the label of its bottom. -/
def base : List (Fin (S.N + 1) × Bool) := baseProj S T.tbot

end SpTrapezium

/-- A trapezium is a trapezium glued up to spelling. -/
def Trapezium.toSpTrapezium {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen}
    {w : Word S.Gen} {D : Diagram P w} (T : Trapezium S D) : SpTrapezium S D where
  n := T.n
  len := T.len
  cell := T.cell
  dart := T.dart
  band := T.band
  first_tq := T.first_tq
  last_tq := T.last_tq
  glue j V h := by rw [← T.glue j]; exact h
  left := T.left
  left_q := T.left_q
  left_bot := T.left_bot
  left_top := T.left_top
  right := T.right
  right_q := T.right_q
  right_bot := T.right_bot
  right_top := T.right_top
  contour := T.contour

/-! ### Lemma 7.2 -/

section Lemma72

variable {S : SMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
  {w : Word S.Gen} {D : Diagram P w}

/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20), band by band, for a trapezium glued up to spelling. Let `T` be a trapezium of a
dipole-free diagram over a presentation with the relators of `M_Ω(S)` (for instance `M(S)`), for a
cyclic S-machine `S`, with bands `T₀, …, T_n` and history `θ₀ ⋯ θ_n`. Then there are admissible
words `W₀, …, W_{n+1}` such that the trimmed bottom of `T_j` spells `W_j`, the trimmed top of
`T_j` spells `W_{j+1} = W_j · θ_j` (with `W_j` `θ_j`-admissible), and `W₀ → ⋯ → W_{n+1}` is a
reduced computation with history `θ₀ ⋯ θ_n`. -/
theorem SpTrapezium.exists_comp (hcyc : S.cyclic = true) (hP : P.rels ⊆ mΩRels S Ω)
    (hD : D.DipoleFree) (T : SpTrapezium S D) :
    ∃ (θ : Fin (T.n + 1) → R × Bool) (W : Fin (T.n + 2) → SMachineEmulation.Word Q Y),
      T.history = List.ofFn θ ∧
      (∀ j, Spells S (trimQ S (T.band j).topLabel) (W j.castSucc) ∧
        Spells S (trimQ S (T.band j).botLabel) (W j.succ) ∧
        (S.rl (θ j)).Admits (W j.castSucc) ∧ (S.rl (θ j)).apply (W j.castSucc) = W j.succ) ∧
      S.ReducedComp (W 0) T.history (W (Fin.last _)) := by
  classical
  -- the rule and the sign of every band
  have hrs : ∀ j, ∃ (r : R) (s : Bool), ∀ i, D.label (T.dart j i) =
      tLetter S r (tIdx S (D.label (T.dart j i)).1) s := fun j => by
    obtain ⟨r, hr⟩ := exists_ruleOf ((T.band j).isZ 0)
    exact ⟨r, (D.label (T.dart j 0)).2, fun i => by
      rw [← (T.band j).sign_eq i]
      exact eq_tLetter_of_isT ((T.band j).isZ i) (((T.band j).rule_eq hP i).trans hr)⟩
  choose r s hr using hrs
  have hθ0 : ∀ j, thetaOf S (D.label (D.pairing.edge (T.dart j 0))) = some (r j, !s j) :=
    fun j => by rw [D.paired, hr j 0]; rfl
  have hθl : ∀ j, thetaOf S (D.label (D.pairing.edge (T.dart j (Fin.last _)))) =
      some (r j, !s j) := fun j => by rw [D.paired, hr j]; rfl
  -- the band lemma for every band
  choose V hV1 hV2 hV3 using fun j =>
    (T.band j).exists_admits hcyc hP hD (T.first_tq j) (T.last_tq j) (hθ0 j)
  have hglue : ∀ k : Fin T.n,
      (S.rl (r k.castSucc, !s k.castSucc)).apply (V k.castSucc) = V k.succ := fun k => by
    exact (T.glue k _ (hV3 k.castSucc)).unique (hV1 k.succ)
  obtain ⟨W, hWc, hWl⟩ : ∃ W : Fin (T.n + 2) → SMachineEmulation.Word Q Y,
      (∀ j, W j.castSucc = V j) ∧
        W (Fin.last _) = (S.rl (r (Fin.last _), !s (Fin.last _))).apply (V (Fin.last _)) :=
    ⟨Fin.lastCases ((S.rl (r (Fin.last _), !s (Fin.last _))).apply (V (Fin.last _))) V,
      fun j => by simp, by simp⟩
  have hWs : ∀ j : Fin (T.n + 1), W j.succ = (S.rl (r j, !s j)).apply (V j) := by
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, hWl]
    · rw [Fin.succ_castSucc, hWc, hglue]
  have hhist : T.history = List.ofFn fun j => (r j, !s j) := filterMap_ofFn _ _ hθl
  have hsteps : ∀ j : Fin (T.n + 1), (S.rl (r j, !s j)).Admits (W j.castSucc) ∧
      (S.rl (r j, !s j)).apply (W j.castSucc) = W j.succ := fun j =>
    ⟨by rw [hWc]; exact hV2 j, by rw [hWc, hWs]⟩
  refine ⟨fun j => (r j, !s j), W, hhist, fun j => ⟨?_, ?_, (hsteps j).1, (hsteps j).2⟩, ?_, ?_⟩
  · rw [hWc]; exact hV1 j
  · rw [hWs]; exact hV3 j
  · rw [hhist]
    refine comp_ofFn W _ ?_ hsteps
    rw [hWl]; exact (hV2 _).admissible_apply
  -- the history is reduced: two consecutive bands with inverse rules would give a dipole
  rw [hhist]
  unfold FreeGroup.IsReduced
  rw [List.isChain_ofFn]
  intro i hi he
  by_contra hne
  set a : Fin T.n := ⟨i, by omega⟩
  have he' : r a.castSucc = r a.succ := he
  have hs' : s a.succ = !s a.castSucc := by
    have hne' : ¬ (!s a.castSucc) = !s a.succ := hne
    revert hne'
    cases s a.castSucc <;> cases s a.succ <;> decide
  obtain ⟨hinv₁, q, hq, hrel₁⟩ := (bandStep_q_sides hP ((T.band a.castSucc).step 0) (hr _ _)
    (hr _ _) (T.first_tq _)).1 (T.left a) (T.left_bot a) (T.left_q a)
  have hqe : isQ S (D.label (D.pairing.edge (T.left a))).1 = true := by
    rw [D.paired]; exact T.left_q a
  obtain ⟨hinv₂, q', hq', hrel₂⟩ := (bandStep_q_sides hP ((T.band a.succ).step 0) (hr _ _)
    (hr _ _) (T.first_tq _)).2 (D.pairing.edge (T.left a)) (T.left_top a) hqe
  rw [D.paired] at hq' hinv₂
  simp only [invLetter] at hq' hinv₂
  have hqq : q' = q := Sum.inl_injective (hq'.symm.trans hq)
  have hrel : D.relator (T.cell a.succ 0) = D.relator (T.cell a.castSucc 0) := by
    rw [hrel₂, hrel₁, ← he', hqq]
  have hinv : D.inverted (T.cell a.succ 0) = !D.inverted (T.cell a.castSucc 0) := by
    rw [hinv₂, hinv₁, hs']
    cases (D.label (T.left a)).2 <;> cases s a.castSucc <;> rfl
  have hcne : T.cell a.castSucc 0 ≠ T.cell a.succ 0 := fun e => by
    rw [e] at hinv
    revert hinv
    cases D.inverted (T.cell a.succ 0) <;> decide
  have hd : T.left a ∈ D.cellDarts (T.cell a.castSucc 0) :=
    (mem_arc ((T.band a.castSucc).step 0).mem (D.cellDarts_isBoundary _).nodup
      (T.left_bot a)).1
  have hd' : D.pairing.edge (T.left a) ∈ D.cellDarts (T.cell a.succ 0) :=
    (mem_arc ((T.band a.succ).step 0).mem' (D.cellDarts_isBoundary _).nodup (T.left_top a)).1
  have hc : ¬ ((D.cellDarts (T.cell a.castSucc 0)).map D.label).Duplicate (D.label (T.left a)) := by
    rw [D.cellDarts_label, hrel₁]
    exact not_duplicate_of_twoOf ((thetaQWord_twoOf_q S _ _).signedWord _) (T.left_q a)
  exact hD _ _ _ (isDipole_of_mirror hcne hd hd' hrel hinv hc)

/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20). The label of the bottom of a trapezium of a
dipole-free diagram over `M_Ω(S)` (for a cyclic S-machine `S`) spells an admissible word `W`, the
label of its top spells an admissible word `W'`, and there is a reduced computation `W → ⋯ → W'`
whose history is the history of the trapezium; its length is the height of the trapezium, and the
base of the trapezium is the base of `W`. -/
theorem SpTrapezium.exists_reducedComp (hcyc : S.cyclic = true) (hP : P.rels ⊆ mΩRels S Ω)
    (hD : D.DipoleFree) (T : SpTrapezium S D) :
    ∃ W W' : SMachineEmulation.Word Q Y, Spells S T.tbot W ∧ Spells S T.ttop W' ∧
      S.ReducedComp W T.history W' ∧ T.history.length = T.height ∧
        T.base = S.toHardware.base W := by
  obtain ⟨θ, W, hh, hW, hc⟩ := T.exists_comp hcyc hP hD
  have h0 := (hW 0).1
  have hl := (hW (Fin.last _)).2.1
  rw [Fin.castSucc_zero] at h0
  rw [Fin.succ_last] at hl
  exact ⟨W 0, W (Fin.last _), h0, hl, hc, by rw [hh, List.length_ofFn]; rfl, h0.baseProj⟩

end Lemma72

end SDiagram

end BurnsideDehn
