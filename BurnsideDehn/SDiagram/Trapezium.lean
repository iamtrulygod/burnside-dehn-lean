/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumBand

/-!
# Trapezia

This file defines trapezia (W25 §7.3, F. Wagner, arXiv 2509.17841; W20 §6.3, arXiv 2010.05381)
and proves Lemma 7.2 of W25 (Lemma 6.4 of W20): the trimmed bottoms and tops of the θ-bands of a
trapezium spell the words of a reduced computation of the S-machine whose history is the history
of the trapezium.

## The definition

A trapezium is a reduced diagram over `M(S)` whose contour is `p₁⁻¹ q₁ p₂ q₂⁻¹`, where `p₁` and
`p₂` are sides of q-bands and `q₁`, `q₂` are maximal parts of sides of θ-bands that start and end
with `q`-edges. The paper then uses Lemma 7.1 (no θ-annuli, no q-annuli, a θ-band and a q-band
cross at most once) to cut the trapezium into θ-bands `T₁, …, T_h` enumerated from bottom to top,
whose first and last cells are `(θ, q)`-cells and with `ttop(T_j) = tbot(T_{j+1})`.

`Trapezium S D` records a trapezium through this decomposition, which is the part of Lemma 7.1
that the proofs use: the bands `T_j` (`band`), their first and last `(θ, q)`-cells (`first_tq`,
`last_tq`), the gluing `ttop(T_j) = tbot(T_{j+1})` of their labels (`glue`), the `q`-edges that
the first (and the last) cells of consecutive bands share, so that these cells make up the
q-bands of the sides `p₁` and `p₂` (`left`, `right`), and the factorization of the contour label
(`contour`). Reducedness is replaced by the absence of dipoles (`Diagram.DipoleFree`), which is
the only consequence of it that the proofs use.

## Conventions

The band API (`IsBand.botLabel`, `IsBand.topLabel`) reads the two sides of a band in the opposite
roles to the paper: the paper's bottom of `T_j` is `trimQ S (band j).topLabel` and its top is
`trimQ S (band j).botLabel`. The rule of a band is read off the `θ`-edge of its last cell on the
right side `p₂`, as in the paper (`history`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open SMachineEmulation

universe u v w

namespace SDiagram

open FreeGroupWords Diagram

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### Lists -/

section Lists

lemma mem_invRev_of_mem {α : Type*} {L : List (α × Bool)} {p : α × Bool} (h : p ∈ L) :
    (p.1, !p.2) ∈ FreeGroup.invRev L := by
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map]
  exact ⟨p, h, rfl⟩

lemma filterMap_ofFn {α β : Type*} {f : α → Option β} : ∀ {m : ℕ} (a : Fin m → α)
    (b : Fin m → β), (∀ i, f (a i) = some (b i)) → (List.ofFn a).filterMap f = List.ofFn b
  | 0, _, _, _ => rfl
  | m + 1, a, b, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.filterMap_cons_some (h 0)]
    exact congrArg _ (filterMap_ofFn (fun i => a i.succ) (fun i => b i.succ) fun i => h i.succ)

end Lists

/-! ### Computations from families of steps -/

section Comp

variable {S : SMachine Q Y R} [DecidableEq Y]

omit [DecidableEq Y] in
/-- A family of steps `W_j → W_{j+1}` by the rules `θ_j` is a computation with history
`θ₀ ⋯ θ_{m-1}`. -/
lemma comp_ofFn : ∀ {m : ℕ} (W : Fin (m + 1) → SMachineEmulation.Word Q Y)
    (θ : Fin m → R × Bool), S.Admissible (W (Fin.last m)) →
    (∀ j, (S.rl (θ j)).Admits (W j.castSucc) ∧ (S.rl (θ j)).apply (W j.castSucc) = W j.succ) →
      S.Comp (W 0) (List.ofFn θ) (W (Fin.last m))
  | 0, _, _, hl, _ => SMachine.Comp.nil hl
  | m + 1, W, θ, hl, h => by
    rw [List.ofFn_succ]
    refine SMachine.Comp.cons (h 0).1 ?_
    have h0 := (h 0).2
    rw [Fin.castSucc_zero] at h0
    rw [h0]
    exact comp_ofFn (fun i => W i.succ) (fun i => θ i.succ) hl (fun j => h j.succ)

omit [DecidableEq Y] in
/-- The base of a spelled word is the base of the word it spells. -/
lemma Spells.baseProj {L : Word S.Gen} {W : SMachineEmulation.Word Q Y} (h : Spells S L W) :
    baseProj S L = S.toHardware.base W := by
  induction h with
  | single l =>
    simp [SDiagram.baseProj, SDiagram.baseOf, stLetter, qLetter, Hardware.base, singleWord]
  | cons l u h ih =>
    rw [SDiagram.baseProj, List.filterMap_cons, List.filterMap_append] at *
    rw [ih]
    simp [stLetter, qLetter, baseOf, aWordOf, Hardware.base, consWord, List.ofFn_succ,
      List.filterMap_map, Function.comp_def]

end Comp

/-! ### The `q`-edges of the two sides of a cell of a θ-band -/

section Sides

variable {S : SMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
  {w : Word S.Gen} {D : Diagram P w}

lemma eq_of_mem_aWord_q {u v : FreeGroup Y} {q : Q} {ε : Bool} {p : S.Gen × Bool}
    (hp : p ∈ aWord S u ++ qLetter S q ε :: aWord S v) (hq : isQ S p.1 = true) :
    p = qLetter S q ε := by
  rcases List.mem_append.mp hp with h | h
  · rw [isQ_aWordOf S h] at hq; exact absurd hq (by decide)
  · rcases List.mem_cons.mp h with h | h
    · exact h
    · rw [isQ_aWordOf S h] at hq; exact absurd hq (by decide)

/-- **The `q`-edges of a `(θ, q)`-cell of a θ-band.** Let a θ-band of the rule `r` with sign `s`
pass through the `(θ, q)`-cell `c`. A `q`-edge `d` of the bottom arc of `c` (from `edge y` to `y'`)
determines the orientation of `c`, `inverted c = ¬ (ε(d) xor s)`, and its relator, the
`(θ, q)`-relator of `r` for the part of the state letter of `d`; for a `q`-edge of the top arc,
`inverted c = ε(d) xor s`. -/
theorem bandStep_q_sides (hP : P.rels ⊆ mΩRels S Ω) {c : D.Cell} {y y' : D.Dart}
    (h : D.BandStep (tLetters S) c y y') {r : R} {i j : Fin (S.N + 1)} {s : Bool}
    (hy : D.label y = tLetter S r i s) (hy' : D.label y' = tLetter S r j s)
    (hc : IsTQCell D c) :
    (∀ d ∈ arc (D.cellDarts c) (D.pairing.edge y) y', isQ S (D.label d).1 = true →
      D.inverted c = !(xor (D.label d).2 s) ∧
        ∃ q, (D.label d).1 = Sum.inl q ∧ D.relator c = thetaQWord S r (S.part q)) ∧
    (∀ d ∈ arc (D.cellDarts c) y' (D.pairing.edge y), isQ S (D.label d).1 = true →
      D.inverted c = xor (D.label d).2 s ∧
        ∃ q, (D.label d).1 = Sum.inl q ∧ D.relator c = thetaQWord S r (S.part q)) := by
  obtain ⟨x, hxB, hT, hF, hR⟩ := bandStep_t_cases hP h hy hy'
  obtain ⟨q, ε, rfl, hrel, hinv⟩ : ∃ q ε, x = qLetter S q ε ∧
      D.relator c = thetaQWord S r (S.part q) ∧ D.inverted c = !(xor ε s) := by
    rcases hR with h1 | ⟨a, b, -, hrel, -⟩
    · exact h1
    · obtain ⟨r'', k'', hr''⟩ := hc
      exact absurd (hrel.symm.trans hr'') thetaAWord_ne_thetaQWord
  obtain ⟨k, rfl⟩ : ∃ k, q = (S.rule r).src k := by
    rcases hxB with ⟨a, b, hx, -⟩ | ⟨q', ε', hx, hq', -⟩
    · simp [qLetter, aLetter] at hx
    · simp only [qLetter, Prod.mk.injEq, Sum.inl.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨_, hq'⟩
  rw [(S.rule r).part_src] at hrel
  obtain ⟨u, v, hdeco⟩ : ∃ u v, decoLetter S (S.rule r) (qLetter S ((S.rule r).src k) ε) =
      aWord S u ++ qLetter S ((S.rule r).tgt k) ε :: aWord S v := by
    rw [decoLetter_src]
    cases ε
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  have hpt := (S.rule r).part_tgt k
  have hps := (S.rule r).part_src k
  refine ⟨fun d hd hq => ?_, fun d hd hq => ?_⟩
  · have hl : D.label d ∈ (arc (D.cellDarts c) (D.pairing.edge y) y').map D.label :=
      List.mem_map_of_mem hd
    cases s
    · rw [(hF rfl).2, hdeco] at hl
      rw [eq_of_mem_aWord_q hl hq]
      exact ⟨hinv, _, rfl, by rw [hrel, hpt]⟩
    · rw [(hT rfl).1, List.mem_singleton] at hl
      rw [hl]
      exact ⟨hinv, _, rfl, by rw [hrel, hps]⟩
  · have hl := mem_invRev_of_mem (List.mem_map_of_mem (f := D.label) hd)
    cases s
    · rw [(hF rfl).1, List.mem_singleton] at hl
      simp only [qLetter, Prod.mk.injEq] at hl
      refine ⟨?_, _, hl.1, by rw [hrel, hps]⟩
      rw [hinv, ← hl.2]
      cases (D.label d).2 <;> rfl
    · rw [(hT rfl).2, hdeco] at hl
      have he := eq_of_mem_aWord_q hl hq
      simp only [qLetter, Prod.mk.injEq] at he
      refine ⟨?_, _, he.1, by rw [hrel, hpt]⟩
      rw [hinv, ← he.2]
      cases (D.label d).2 <;> rfl

end Sides

/-! ### Trapezia -/

/-- A **trapezium** (W25 §7.3, W20 §6.3) of a diagram `D` over `M(S)`, recorded through its
decomposition into θ-bands `T₀, …, T_n` enumerated from bottom to top, as Lemma 7.1 of W25
provides it:
* `band j` is the θ-band `T_j`, with cells `cell j` and `θ`-edges `dart j`; its first and last
  cells are `(θ, q)`-cells;
* `glue`: the trimmed top of `T_j` is the trimmed bottom of `T_{j+1}`;
* `left j` is the `q`-edge on the top of the first cell of `T_j` whose inverse lies on the bottom
  of the first cell of `T_{j+1}` (so that the first cells form the q-band of the left side `p₁`);
  `right j` is the same for the last cells (the q-band of the right side `p₂`);
* `contour`: the contour label of `D` is `p₁⁻¹ q₁ p₂ q₂⁻¹` up to rotation, with `q₁ = tbot(T₀)`
  and `q₂ = ttop(T_n)`. -/
structure Trapezium (S : SMachine Q Y R) [DecidableEq Y] {P : Presentation S.Gen}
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
  glue : ∀ j : Fin n, trimQ S (band j.castSucc).botLabel = trimQ S (band j.succ).topLabel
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

namespace Trapezium

variable {S : SMachine Q Y R} [DecidableEq Y] {P : Presentation S.Gen} {w : Word S.Gen}
  {D : Diagram P w} (T : Trapezium S D)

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

end Trapezium

/-! ### Lemma 7.2 -/

section Lemma72

variable {S : SMachine Q Y R} [DecidableEq Y] {Ω : Set (FreeGroup Y)} {P : Presentation S.Gen}
  {w : Word S.Gen} {D : Diagram P w}

/-- **Lemma 7.2 of W25** (Lemma 6.4 of W20), band by band. Let `T` be a trapezium of a
dipole-free diagram over a presentation with the relators of `M_Ω(S)` (for instance `M(S)`), for a
cyclic S-machine `S`, with bands `T₀, …, T_n` and history `θ₀ ⋯ θ_n`. Then there are admissible
words `W₀, …, W_{n+1}` such that the trimmed bottom of `T_j` spells `W_j`, the trimmed top of
`T_j` spells `W_{j+1} = W_j · θ_j` (with `W_j` `θ_j`-admissible), and `W₀ → ⋯ → W_{n+1}` is a
reduced computation with history `θ₀ ⋯ θ_n`. -/
theorem Trapezium.exists_comp (hcyc : S.cyclic = true) (hP : P.rels ⊆ mΩRels S Ω)
    (hD : D.DipoleFree) (T : Trapezium S D) :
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
    have h1 := hV3 k.castSucc
    rw [T.glue k] at h1
    exact h1.unique (hV1 k.succ)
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
theorem Trapezium.exists_reducedComp (hcyc : S.cyclic = true) (hP : P.rels ⊆ mΩRels S Ω)
    (hD : D.DipoleFree) (T : Trapezium S D) :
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
