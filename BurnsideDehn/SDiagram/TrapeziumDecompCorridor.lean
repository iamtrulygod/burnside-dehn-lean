/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompFields

/-!
# The corridor between two bands

Two bands `c₁, y₁` and `c₂, y₂` together with a dart `r` from the last cell of the first band to
the first cell of the second, and a dart `l` from the last cell of the second band to the first
cell of the first, form a cycle of faces (`Diagram.isFaceCycle_corr`). Its darts on side `false`
are the bottoms of the two bands cut at the connecting darts (`Diagram.corr_falseList`,
`Diagram.IsBand.flatten_sideArc_false`).
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm

universe u

noncomputable section

/-- Linear arithmetic on values of casts of `Fin` indices. -/
local macro "fin_omega" : tactic =>
  `(tactic| first
    | omega
    | (simp only [Fin.val_castLE, Fin.val_natAdd, Fin.val_succ, Fin.val_castSucc]; omega))

lemma ofFn_comp_rev {α : Type*} : ∀ {n : ℕ} (f : Fin n → α),
    (List.ofFn fun i => f i.rev) = (List.ofFn f).reverse
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ' (f := f), List.concat_eq_append, List.reverse_append,
      ← ofFn_comp_rev (fun i => f i.castSucc)]
    simp [Fin.rev_succ]

/-- Cutting the first and the last block of a concatenation. -/
lemma flatten_ofFn_eq_trim {α : Type*} {L : ℕ} (hL : 0 < L) (F G : Fin (L + 1) → List α)
    (P Q : List α) (a b : α) (h0 : F 0 = P ++ a :: G 0)
    (hl : F (Fin.last L) = G (Fin.last L) ++ b :: Q)
    (hm : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → F i = G i) :
    (List.ofFn F).flatten = P ++ a :: ((List.ofFn G).flatten ++ b :: Q) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hmid : (fun i : Fin n => F i.castSucc.succ) = fun i => G i.castSucc.succ := by
    funext i
    exact hm _ (by simp) (by simp)
  rw [List.ofFn_succ (f := F), List.ofFn_succ (f := G),
    List.ofFn_succ' (f := fun i : Fin (n + 1) => F i.succ),
    List.ofFn_succ' (f := fun i : Fin (n + 1) => G i.succ)]
  simp only [List.flatten_cons, List.concat_eq_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [h0, Fin.succ_last, hl, hmid]
  simp

namespace Diagram

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w}

lemma arc_split {xs : List D.Dart} (hn : xs.Nodup) {u v z : D.Dart} (hu : u ∈ xs) (hv : v ∈ xs)
    (huv : u ≠ v) (hz : z ∈ arc xs u v) : arc xs u v = arc xs u z ++ z :: arc xs z v := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hz
  rw [hA] at hr
  have h1 : arc xs u z = A₁ :=
    arc_eq_of_rotate' hn (M := []) (N := A₁) (O := A₂ ++ v :: arc xs v u) (by rw [hr]; simp)
  have h2 : arc xs z v = A₂ :=
    arc_eq_of_rotate' hn (M := u :: A₁) (N := A₂) (O := arc xs v u) (by rw [hr]; simp)
  rw [h1, h2, hA]

lemma mem_arc_of_mem_rev' {xs : List D.Dart} (hn : xs.Nodup) {u v z : D.Dart} (hu : u ∈ xs)
    (hv : v ∈ xs) (huv : u ≠ v) (hz : z ∈ arc xs u v) : u ∈ arc xs v z := by
  have hr := rotate_idxOf_eq_arc hn hu hv huv
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hz
  rw [hA] at hr
  rw [arc_eq_of_rotate_wrap hn (N₂ := u :: A₁) (O := A₂) (N₁ := arc xs v u)
    (by rw [hr]; simp)]
  simp

/-! ### The cycle of faces of a corridor -/

section Corridor

variable {L L' : ℕ}

variable (D) in
/-- The faces of a corridor: the cells of the first band, then those of the second. -/
def corrFace (c₁ : Fin (L + 1) → D.Cell) (c₂ : Fin (L' + 1) → D.Cell)
    (i : Fin (L + 1 + (L' + 1))) : Option D.Cell :=
  if h : i.val < L + 1 then some (c₁ ⟨i.val, h⟩)
  else some (c₂ ⟨i.val - (L + 1), by have := i.isLt; omega⟩)

variable (D) in
/-- The darts of a corridor: through the first band, `r`, through the second band, `l`. -/
def corrDart (y₁ : Fin (L + 2) → D.Dart) (y₂ : Fin (L' + 2) → D.Dart) (r l : D.Dart)
    (i : Fin (L + 1 + (L' + 1))) : D.Dart :=
  if h : i.val < L then y₁ ⟨i.val + 1, by omega⟩
  else if i.val = L then r
  else if h' : i.val < L + 1 + L' then y₂ ⟨i.val - L, by omega⟩
  else l

variable {c₁ : Fin (L + 1) → D.Cell} {c₂ : Fin (L' + 1) → D.Cell}
  {y₁ : Fin (L + 2) → D.Dart} {y₂ : Fin (L' + 2) → D.Dart} {r l : D.Dart}

lemma corrFace_c₁ {i : Fin (L + 1 + (L' + 1))} {a : Fin (L + 1)} (h : i.val = a.val) :
    corrFace D c₁ c₂ i = some (c₁ a) := by
  have h' : i.val < L + 1 := h ▸ a.isLt
  simp only [corrFace, h', ↓reduceDIte]
  congr 2
  exact Fin.ext h

lemma corrFace_c₂ {i : Fin (L + 1 + (L' + 1))} {b : Fin (L' + 1)} (h : i.val = L + 1 + b.val) :
    corrFace D c₁ c₂ i = some (c₂ b) := by
  have h' : ¬ i.val < L + 1 := by omega
  simp only [corrFace, h', ↓reduceDIte]
  congr 2
  exact Fin.ext (by simp only; omega)

lemma corrDart_y₁ {i : Fin (L + 1 + (L' + 1))} {a : Fin (L + 2)} (hi : i.val < L)
    (h : i.val + 1 = a.val) : corrDart D y₁ y₂ r l i = y₁ a := by
  simp only [corrDart, hi, ↓reduceDIte]
  congr 1
  exact Fin.ext h

lemma corrDart_r {i : Fin (L + 1 + (L' + 1))} (h : i.val = L) : corrDart D y₁ y₂ r l i = r := by
  simp [corrDart, h]

lemma corrDart_y₂ {i : Fin (L + 1 + (L' + 1))} {b : Fin (L' + 2)} (hi : L < i.val)
    (hi' : i.val < L + 1 + L') (h : i.val = L + b.val) : corrDart D y₁ y₂ r l i = y₂ b := by
  simp only [corrDart, show ¬ i.val < L by omega, show i.val ≠ L by omega, hi', ↓reduceDIte,
    ↓reduceIte]
  congr 1
  exact Fin.ext (by simp only; omega)

lemma corrDart_l {i : Fin (L + 1 + (L' + 1))} (h : L + 1 + L' ≤ i.val) :
    corrDart D y₁ y₂ r l i = l := by
  simp only [corrDart, show ¬ i.val < L by omega, show i.val ≠ L by omega,
    show ¬ i.val < L + 1 + L' by omega, ↓reduceDIte, ↓reduceIte]

variable {Z : Set X}

/-- **The corridor between two bands is a cycle of faces.** -/
theorem isFaceCycle_corr (hB₁ : D.IsBand Z (L + 1) c₁ y₁) (hB₂ : D.IsBand Z (L' + 1) c₂ y₂)
    (hr : r ∈ D.cellDarts (c₁ (Fin.last L))) (hr' : D.pairing.edge r ∈ D.cellDarts (c₂ 0))
    (hl : l ∈ D.cellDarts (c₂ (Fin.last L'))) (hl' : D.pairing.edge l ∈ D.cellDarts (c₁ 0))
    (hrZ : ¬ D.IsZDart Z r) (hlZ : ¬ D.IsZDart Z l) (hrl : r ≠ D.pairing.edge l)
    (hdisj : ∀ a b, c₁ a ≠ c₂ b) :
    D.IsFaceCycle (L + 1 + (L' + 1)) (corrFace D c₁ c₂) (corrDart D y₁ y₂ r l) := by
  have hmem : ∀ i, corrDart D y₁ y₂ r l i ∈ D.faceDarts (corrFace D c₁ c₂ i) := by
    intro i
    have := i.isLt
    rcases Nat.lt_or_ge i.val L with h1 | h1
    · rw [corrFace_c₁ (a := ⟨i.val, by omega⟩) rfl,
        corrDart_y₁ (a := (⟨i.val, by omega⟩ : Fin (L + 1)).succ) h1 rfl]
      exact (hB₁.step _).mem'
    rcases Nat.lt_or_ge L i.val with h2 | h2
    · rcases Nat.lt_or_ge i.val (L + 1 + L') with h3 | h3
      · rw [corrFace_c₂ (b := ⟨i.val - (L + 1), by omega⟩) (by simp only; omega),
          corrDart_y₂ (b := (⟨i.val - (L + 1), by omega⟩ : Fin (L' + 1)).succ) h2 h3
            (by simp only [Fin.val_succ]; omega)]
        exact (hB₂.step _).mem'
      · rw [corrFace_c₂ (b := Fin.last L') (by simp only [Fin.val_last]; omega), corrDart_l h3]
        exact hl
    · rw [corrFace_c₁ (a := Fin.last L) (by simp only [Fin.val_last]; omega),
        corrDart_r (by omega)]
      exact hr
  have hrot : ∀ i : Fin (L + 1 + (L' + 1)), (finRotate _ i).val =
      if i.val + 1 < L + 1 + (L' + 1) then i.val + 1 else 0 := by
    intro i
    rw [val_finRotate]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : i.val + 1 = L + 1 + (L' + 1) := by have := i.isLt; omega
      rw [this, Nat.mod_self]
  have hmem_edge : ∀ i, D.pairing.edge (corrDart D y₁ y₂ r l i) ∈
      D.faceDarts (corrFace D c₁ c₂ (finRotate _ i)) := by
    intro i
    have := i.isLt
    have hv := hrot i
    rcases Nat.lt_or_ge i.val L with h1 | h1
    · rw [ite_eq_left (by omega)] at hv
      rw [corrFace_c₁ (a := ⟨i.val + 1, by omega⟩) hv,
        corrDart_y₁ (a := ⟨i.val + 1, by omega⟩) h1 rfl]
      exact (hB₁.step ⟨i.val + 1, by omega⟩).mem
    rcases Nat.lt_or_ge L i.val with h2 | h2
    · rcases Nat.lt_or_ge i.val (L + 1 + L') with h3 | h3
      · rw [ite_eq_left (by omega)] at hv
        rw [corrFace_c₂ (b := ⟨i.val - L, by omega⟩) (by simp only; omega),
          corrDart_y₂ (b := ⟨i.val - L, by omega⟩) h2 h3 (by simp only; omega)]
        exact (hB₂.step ⟨i.val - L, by omega⟩).mem
      · rw [ite_eq_right (by omega)] at hv
        rw [corrFace_c₁ (a := 0) (by simpa using hv), corrDart_l h3]
        exact hl'
    · rw [ite_eq_left (by omega)] at hv
      rw [corrFace_c₂ (b := 0) (by simp only [Fin.val_zero]; omega), corrDart_r (by omega)]
      exact hr'
  have hinj : Function.Injective (corrFace D c₁ c₂) := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    rcases Nat.lt_or_ge a.val (L + 1) with h1 | h1 <;>
      rcases Nat.lt_or_ge b.val (L + 1) with h2 | h2
    · rw [corrFace_c₁ (a := ⟨a.val, h1⟩) rfl, corrFace_c₁ (a := ⟨b.val, h2⟩) rfl] at h
      have := hB₁.injective (Option.some.inj h)
      exact Fin.ext (by simpa using this)
    · rw [corrFace_c₁ (a := ⟨a.val, h1⟩) rfl,
        corrFace_c₂ (b := ⟨b.val - (L + 1), by omega⟩) (by simp only; omega)] at h
      exact absurd (Option.some.inj h) (hdisj _ _)
    · rw [corrFace_c₂ (b := ⟨a.val - (L + 1), by omega⟩) (by simp only; omega),
        corrFace_c₁ (a := ⟨b.val, h2⟩) rfl] at h
      exact absurd (Option.some.inj h).symm (hdisj _ _)
    · rw [corrFace_c₂ (b := ⟨a.val - (L + 1), by omega⟩) (by simp only; omega),
        corrFace_c₂ (b := ⟨b.val - (L + 1), by omega⟩) (by simp only; omega)] at h
      have := hB₂.injective (Option.some.inj h)
      simp only [Fin.mk.injEq] at this
      exact Fin.ext (by omega)
  refine ⟨by omega, hmem, hmem_edge, hinj, ?_⟩
  intro a b h
  have hab : finRotate _ a = b :=
    hinj (faceDarts_eq_of_mem (hmem_edge a) (h ▸ hmem b))
  subst hab
  have := a.isLt
  have hv := hrot a
  have hZe : ∀ x, ¬ D.IsZDart Z x → ¬ D.IsZDart Z (D.pairing.edge x) := fun x hx h =>
    hx (isZDart_edge.mp h)
  rcases Nat.lt_or_ge a.val L with h1 | h1
  · rw [ite_eq_left (by omega)] at hv
    rw [corrDart_y₁ (a := ⟨a.val + 1, by omega⟩) h1 rfl] at h
    rcases Nat.lt_or_ge (a.val + 1) L with h1' | h1'
    · rw [corrDart_y₁ (a := ⟨a.val + 2, by omega⟩) (by omega) (by simp only; omega)] at h
      exact (hB₁.step ⟨a.val + 1, by omega⟩).ne h
    · rw [corrDart_r (by omega)] at h
      exact hrZ (h ▸ isZDart_edge.mpr (hB₁.isZ _))
  rcases Nat.lt_or_ge L a.val with h2 | h2
  · rcases Nat.lt_or_ge a.val (L + 1 + L') with h3 | h3
    · rw [corrDart_y₂ (b := ⟨a.val - L, by omega⟩) h2 h3 (by simp only; omega)] at h
      rw [ite_eq_left (by omega)] at hv
      rcases Nat.lt_or_ge (a.val + 1) (L + 1 + L') with h3' | h3'
      · rw [corrDart_y₂ (b := ⟨a.val + 1 - L, by omega⟩) (by omega) (by omega)
          (by simp only; omega)] at h
        have e : (⟨a.val + 1 - L, by omega⟩ : Fin (L' + 2)) =
            (⟨a.val - L, by omega⟩ : Fin (L' + 1)).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [e] at h
        exact (hB₂.step ⟨a.val - L, by omega⟩).ne h
      · rw [corrDart_l (by omega)] at h
        exact hlZ (h ▸ isZDart_edge.mpr (hB₂.isZ _))
    · rw [corrDart_l h3] at h
      rw [ite_eq_right (by omega)] at hv
      rcases Nat.eq_zero_or_pos L with hL | hL
      · rw [corrDart_r (by omega)] at h
        exact hrl h.symm
      · rw [corrDart_y₁ (a := 1) (by omega) (by rw [hv, Fin.val_one])] at h
        exact hZe l hlZ (h ▸ hB₁.isZ _)
  · rw [corrDart_r (by omega)] at h
    rw [ite_eq_left (by omega)] at hv
    rcases Nat.eq_zero_or_pos L' with hL | hL
    · rw [corrDart_l (by omega)] at h
      exact hrl (by rw [← h, D.pairing.edge_edge])
    · rw [corrDart_y₂ (b := 1) (by omega) (by omega) (by simp only [Fin.val_one]; omega)] at h
      exact hZe r hrZ (h ▸ hB₂.isZ _)

variable (D) in
/-- The darts of a face of a band between the entry dart `e` (for the first cell) and the exit
dart `x` (for the last cell). -/
def segArc {n : ℕ} (c : Fin (n + 1) → D.Cell) (y : Fin (n + 2) → D.Dart) (e x : D.Dart)
    (a : Fin (n + 1)) : List D.Dart :=
  arc (D.cellDarts (c a)) (if a.val = 0 then e else D.pairing.edge (y a.castSucc))
    (if a.val = n then x else y a.succ)

lemma corr_inDart_zero {i : Fin (L + 1 + (L' + 1))} (h : i.val = 0) :
    inDart D (corrDart D y₁ y₂ r l) i = D.pairing.edge l := by
  unfold inDart
  congr 1
  apply corrDart_l
  have := val_finRotate_symm_zero i h
  omega

lemma corr_inDart_pos {i : Fin (L + 1 + (L' + 1))} (h : 0 < i.val) :
    inDart D (corrDart D y₁ y₂ r l) i =
      D.pairing.edge (corrDart D y₁ y₂ r l ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  unfold inDart
  congr 2
  exact Fin.ext (val_finRotate_symm_of_pos i h)

/-- The darts of a corridor on side `false`: the cut bottoms of the two bands. -/
theorem corr_falseList
    (hF : D.IsFaceCycle (L + 1 + (L' + 1)) (corrFace D c₁ c₂) (corrDart D y₁ y₂ r l)) :
    hF.falseList = (List.ofFn (segArc D c₁ y₁ (D.pairing.edge l) r)).flatten ++
      (List.ofFn (segArc D c₂ y₂ (D.pairing.edge r) l)).flatten := by
  unfold IsFaceCycle.falseList
  rw [List.ofFn_add, List.flatten_append]
  congr 1
  · congr 1
    refine List.ofFn_inj.mpr (funext fun a => ?_)
    have := a.isLt
    simp only [faceArc_false, segArc]
    rw [corrFace_c₁ (a := a) (by simp), faceDarts_some]
    congr 1
    · by_cases h0 : a.val = 0
      · rw [ite_eq_left h0, corr_inDart_zero (by simp [h0])]
      · rw [ite_eq_right h0, corr_inDart_pos (by fin_omega)]
        congr 1
        exact corrDart_y₁ (by fin_omega) (by fin_omega)
    · by_cases hL : a.val = L
      · rw [ite_eq_left hL]
        exact corrDart_r (by simp [hL])
      · rw [ite_eq_right hL]
        exact corrDart_y₁ (by fin_omega) (by simp)
  · congr 1
    refine List.ofFn_inj.mpr (funext fun b => ?_)
    have := b.isLt
    simp only [faceArc_false, segArc]
    rw [corrFace_c₂ (b := b) (by simp), faceDarts_some]
    congr 1
    · rw [corr_inDart_pos (by simp)]
      by_cases h0 : b.val = 0
      · rw [ite_eq_left h0]
        congr 1
        exact corrDart_r (by fin_omega)
      · rw [ite_eq_right h0]
        congr 1
        exact corrDart_y₂ (by fin_omega) (by fin_omega) (by fin_omega)
    · by_cases hL : b.val = L'
      · rw [ite_eq_left hL]
        exact corrDart_l (by fin_omega)
      · rw [ite_eq_right hL]
        exact corrDart_y₂ (by fin_omega) (by fin_omega) (by fin_omega)

end Corridor

/-- The bottom of a band, cut at a dart `e` of the bottom of its first cell and a dart `x` of the
bottom of its last cell. -/
theorem IsBand.flatten_sideArc_false {Z : Set X} {n : ℕ} {c : Fin (n + 1) → D.Cell}
    {y : Fin (n + 2) → D.Dart} (hB : D.IsBand Z (n + 1) c y) (hn : 0 < n) {e x : D.Dart}
    (he : e ∈ sideArc D c y false 0) (hx : x ∈ sideArc D c y false (Fin.last n)) :
    (List.ofFn fun a => sideArc D c y false a).flatten =
      arc (D.cellDarts (c 0)) (D.pairing.edge (y 0)) e ++ e ::
        ((List.ofFn (segArc D c y e x)).flatten ++
          x :: arc (D.cellDarts (c (Fin.last n))) x (y (Fin.last (n + 1)))) := by
  apply flatten_ofFn_eq_trim hn
  · have hs := hB.step 0
    simp only [sideArc_false] at he ⊢
    rw [arc_split (D.cellDarts_isBoundary _).nodup hs.mem hs.mem' hs.ne he]
    simp only [segArc, Fin.val_zero, ↓reduceIte, show (0 : ℕ) ≠ n by omega, Fin.castSucc_zero]
  · have hs := hB.step (Fin.last n)
    simp only [sideArc_false] at hx ⊢
    rw [arc_split (D.cellDarts_isBoundary _).nodup hs.mem hs.mem' hs.ne hx]
    simp only [segArc, Fin.val_last, ↓reduceIte, show n ≠ 0 by omega, Fin.succ_last]
  · intro a h1 h2
    simp only [sideArc_false, segArc, show a.val ≠ 0 by omega, show a.val ≠ n by omega,
      ↓reduceIte]

end Diagram

end

end BurnsideDehn
