/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib
import BurnsideDehn.SDiagram.TrapeziumDecompOrder

/-!
# The bottom and the top of a trapezium

In a minimal trapezium the bottom band `T_b` of the contour is a segment of the first θ-band of
the trapezium, read in the same direction, and every `q`-dart on the top side of the first θ-band
lies on that segment; so the trimmed tops have the same labels
(`TrapeziumBoundary.trimQ_topLabel_tband_zero`). In the same way the top band `T_t` is a segment
of the last θ-band (`TrapeziumBoundary.trimQ_botLabel_tband_last`).

The proof uses the cycle of faces formed by the θ-band and the exterior face
(`Diagram.IsBand.faceCycle`): all the other cells lie on the far side of it, so the near side
consists of the near side of the band and an arc of the contour; a `q`-edge leaving the near side
of the band either reaches the contour, inside `T_b` (or `T_t`), or comes back to the band, which
gives a q-annulus or a q-band crossing the θ-band twice.
-/

namespace BurnsideDehn

open OAI.HyperbolicObstruction.WordPictures
open OAI.HyperbolicObstruction.PictureSwitch
open SMachineEmulation
open Equiv Equiv.Perm

universe u v w

noncomputable section

local infixl:50 " <+ " => List.Sublist

/-! ### Blocks of lists -/

section Blocks

variable {α : Type*}

/-- The concatenation of the lists `G a, G (a+1), …, G (a+n-1)`. -/
def blocks (G : ℕ → List α) (a n : ℕ) : List α := (List.ofFn fun i : Fin n => G (a + i)).flatten

lemma blocks_add (G : ℕ → List α) (a n₁ n₂ : ℕ) :
    blocks G a (n₁ + n₂) = blocks G a n₁ ++ blocks G (a + n₁) n₂ := by
  unfold blocks
  rw [List.ofFn_add, List.flatten_append]
  congr 3
  funext i
  simp [Nat.add_assoc]

lemma mem_blocks {G : ℕ → List α} {a n : ℕ} {x : α} :
    x ∈ blocks G a n ↔ ∃ i < n, x ∈ G (a + i) := by
  unfold blocks
  rw [mem_flatten_ofFn]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

lemma trimBy_of_forall_false {p : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = false) :
    trimBy p l = [] := by
  unfold trimBy
  have : l.dropWhile (fun a => !p a) = [] :=
    List.dropWhile_eq_nil_iff.mpr fun a ha => by simp [h a ha]
  simp [this]

/-- Trimming ignores parts without `p`-elements at both ends. -/
lemma trimBy_append_of_forall {p : α → Bool} {A M C : List α} (hA : ∀ a ∈ A, p a = false)
    (hC : ∀ a ∈ C, p a = false) : trimBy p (A ++ M ++ C) = trimBy p M := by
  by_cases h : ∃ a ∈ M, p a = true
  · obtain ⟨A', M', C', rfl, hA', hC', hh, hl⟩ := SDiagram.exists_trimBy_decomp p M h
    have e : A ++ (A' ++ M' ++ C') ++ C = (A ++ A') ++ M' ++ (C' ++ C) := by simp
    rw [e, trimBy_append _ _ hh hl, trimBy_append hA' hC' hh hl]
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hA a ha
      · exact hA' a ha
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hC' a ha
      · exact hC a ha
  · push Not at h
    have hM : ∀ a ∈ M, p a = false := fun a ha => by simpa using h a ha
    rw [trimBy_of_forall_false hM, trimBy_of_forall_false]
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact hA a ha
    · exact hM a ha
    · exact hC a ha

/-- Trimming a run of blocks whose `p`-elements all lie in the blocks `d, …, d + m - 1`. -/
lemma trimBy_blocks {p : α → Bool} (G : ℕ → List α) {N d m : ℕ} (hN : d + m ≤ N)
    (hG : ∀ a < N, ∀ x ∈ G a, p x = true → d ≤ a ∧ a < d + m) :
    trimBy p (blocks G 0 N) = trimBy p (blocks G d m) := by
  have e : N = d + (m + (N - d - m)) := by omega
  rw [e, blocks_add, blocks_add, zero_add, ← List.append_assoc]
  apply trimBy_append_of_forall
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_blocks.mp hx
    by_contra hp
    have := hG (0 + i) (by omega) x hx (by simpa using hp)
    omega
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_blocks.mp hx
    by_contra hp
    have := hG (d + m + i) (by omega) x hx (by simpa using hp)
    omega

end Blocks

namespace Diagram

open MapCut

section General

variable {X : Type u} {P : Presentation X} {w : Word X} {D : Diagram P w} {Z : Set X}

/-- A dart of a face of a cycle on side `s`, other than its two darts on the cycle, lies on the arc
of that face on side `s`. -/
lemma IsFaceCycle.mem_faceArc_of_side {k : ℕ} {face : Fin k → Option D.Cell}
    {g : Fin k → D.Dart} (hF : D.IsFaceCycle k face g) {i : Fin k} {x : D.Dart}
    (hx : x ∈ D.faceDarts (face i)) (hxu : x ≠ inDart D g i) (hxv : x ≠ g i) {s : Bool}
    (hs : Side hF.dualPath s (Sum.inl x)) : x ∈ faceArc D face g s i := by
  have hn := (faceDarts_isBoundary (D := D) (face i)).nodup
  rcases mem_arc_or hn (hF.mem_inDart i) (hF.mem i) (hF.edge_ne _ _) hx hxu hxv with h | h
  · cases s
    · exact h
    · exact absurd (hF.side_faceArc false i h) (fun h' => not_side_both hF.dualPath
        dual_genusZero' hs h')
  · cases s
    · exact absurd (hF.side_faceArc true i h) (fun h' => not_side_both hF.dualPath
        dual_genusZero' hs h')
    · exact h

lemma faceArc_bandFaces_succ {m : ℕ} (cell : Fin (m + 1) → D.Cell) (y : Fin (m + 2) → D.Dart)
    (s : Bool) (r : Fin (m + 1)) :
    faceArc D (bandFaces D cell) y s r.succ = sideArc D cell y s r := by
  have h : inDart D y r.succ = D.pairing.edge (y r.castSucc) := by
    unfold inDart
    congr 2
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last r).ne]; simp)
  cases s <;> simp [h]

/-- A band through an edge of a band that ends on the contour runs along it until its end. -/
theorem IsBand.agree_fwd {m m' : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    {cell' : Fin m' → D.Cell} {y' : Fin (m' + 1) → D.Dart} (hB : D.IsBand Z m cell y)
    (hB' : D.IsBand Z m' cell' y') (he : D.pairing.edge (y (Fin.last m)) ∈ D.outside)
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m')
    (hab : y ⟨a, Nat.lt_succ_of_le ha⟩ = y' ⟨b, Nat.lt_succ_of_le hb⟩) :
    ∀ k (hk : b + k ≤ m'), ∃ h : a + k ≤ m,
      y ⟨a + k, Nat.lt_succ_of_le h⟩ = y' ⟨b + k, Nat.lt_succ_of_le hk⟩ := by
  intro k
  induction k with
  | zero => intro hk; exact ⟨ha, hab⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs' : D.BandStep Z (cell' ⟨b + k, by omega⟩) (y' ⟨b + k, by omega⟩)
        (y' ⟨b + k + 1, by omega⟩) := hB'.step ⟨b + k, by omega⟩
    have hlt : a + k < m := by
      by_contra hlt
      have e : (⟨a + k, Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by
        simp; omega)
      rw [← h2, e] at hs'
      exact D.not_mem_outside _ _ hs'.mem he
    have hs : D.BandStep Z (cell ⟨a + k, hlt⟩) (y ⟨a + k, by omega⟩)
        (y ⟨a + k + 1, by omega⟩) := hB.step ⟨a + k, hlt⟩
    rw [h2] at hs
    exact ⟨by omega, BandStep.unique_right hs hs'⟩

/-- A band through an edge of a band that starts on the contour runs along it back to its start. -/
theorem IsBand.agree_bwd {m m' : ℕ} {cell : Fin m → D.Cell} {y : Fin (m + 1) → D.Dart}
    {cell' : Fin m' → D.Cell} {y' : Fin (m' + 1) → D.Dart} (hB : D.IsBand Z m cell y)
    (hB' : D.IsBand Z m' cell' y') (h0 : y 0 ∈ D.outside)
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m')
    (hab : y ⟨a, Nat.lt_succ_of_le ha⟩ = y' ⟨b, Nat.lt_succ_of_le hb⟩) :
    ∀ k (hk : k ≤ b), ∃ h : k ≤ a,
      y ⟨a - k, by omega⟩ = y' ⟨b - k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro hk; exact ⟨Nat.zero_le _, hab⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs' : D.BandStep Z (cell' ⟨b - k - 1, by omega⟩) (y' ⟨b - k - 1, by omega⟩)
        (y' ⟨b - k, by omega⟩) := by
      have := hB'.step ⟨b - k - 1, by omega⟩
      rwa [show (Fin.succ ⟨b - k - 1, by omega⟩ : Fin (m' + 1)) = ⟨b - k, by omega⟩ from
        Fin.ext (by simp; omega)] at this
    have hpos : k < a := by
      by_contra hpos
      have e : (⟨a - k, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp; omega)
      rw [← h2, e] at hs'
      exact D.not_mem_outside _ _ hs'.mem' h0
    have hs : D.BandStep Z (cell ⟨a - k - 1, by omega⟩) (y ⟨a - k - 1, by omega⟩)
        (y ⟨a - k, by omega⟩) := by
      have := hB.step ⟨a - k - 1, by omega⟩
      rwa [show (Fin.succ ⟨a - k - 1, by omega⟩ : Fin (m + 1)) = ⟨a - k, by omega⟩ from
        Fin.ext (by simp; omega)] at this
    rw [h2] at hs
    refine ⟨by omega, ?_⟩
    have := BandStep.unique_left hs hs'
    convert this using 3

end General

end Diagram

namespace SDiagram

open Diagram MapCut

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]
  {w : Word S.Gen} {D : Diagram (mPres S) w}

/-! ### A θ-band and the exterior face -/

namespace CBand

variable (T : CBand S D)

/-- A band from the contour to the contour, closed up by the exterior face. -/
lemma faceCycle : D.IsFaceCycle (T.len + 2) (bandFaces D T.cell) T.y :=
  T.band.faceCycle T.start T.stop

lemma not_path_of_not_isT {x : D.Dart} (hx : ¬ D.IsZDart (tLetters S) x) :
    (∀ j, T.y j ≠ x) ∧ ∀ j, D.pairing.edge (T.y j) ≠ x :=
  ⟨fun j h => hx (h ▸ T.band.isZ j), fun j h => hx (h ▸ isZDart_edge.mpr (T.band.isZ j))⟩

/-- **A θ-band and a q-band that leave the same side of a θ-band.** If all cells other than those
of `T` lie on side `!s` of the cycle formed by `T` and the exterior face, if the `q`-darts of the
contour arc on side `s` are the edges of darts on side `s` of a θ-band `T'`, and if one dart on
side `s` of `T'` has its edge on that contour arc, then `T'` is a segment of `T`, read in the same
direction, and the `q`-darts on side `s` of `T` lie on it. -/
theorem segment (hD : D.IsMinimal) {s : Bool} {m' : ℕ} {cell' : Fin m' → D.Cell}
    {y' : Fin (m' + 1) → D.Dart} (hT' : IsTBand D m' cell' y')
    (H1 : ∀ c, (∀ a, T.cell a ≠ c) → ∀ x ∈ D.cellDarts c,
      Side T.faceCycle.dualPath (!s) (Sum.inl x))
    (H2 : ∀ q ∈ faceArc D (bandFaces D T.cell) T.y s 0, D.IsZDart (qLetters S) q →
      ∃ r, ∃ e ∈ sideArc D cell' y' s r, D.pairing.edge e = q)
    (H3 : ∃ r, ∃ e ∈ sideArc D cell' y' s r,
      D.pairing.edge e ∈ faceArc D (bandFaces D T.cell) T.y s 0) :
    ∃ d, ∃ hd : d + m' ≤ T.len + 1,
      (∀ r : Fin (m' + 1), y' r = T.y ⟨d + r, by omega⟩) ∧
      (∀ r : Fin m', cell' r = T.cell ⟨d + r, by omega⟩) ∧
      ∀ a, ∀ x ∈ sideArc D T.cell T.y s a, D.IsZDart (qLetters S) x →
        d ≤ a.val ∧ a.val < d + m' := by
  have hC := T.faceCycle
  have hP : (mPres S).rels ⊆ mΩRels S (∅ : Set (FreeGroup Y)) := mRels_subset ∅
  -- a dart off the θ-darts on side `s` has its edge on side `s`
  have hedge : ∀ x, ¬ D.IsZDart (tLetters S) x → Side hC.dualPath s (Sum.inl x) →
      Side hC.dualPath s (Sum.inl (D.pairing.edge x)) := fun x hx h => by
    obtain ⟨hg, he⟩ := T.not_path_of_not_isT hx
    exact (side_iff_of_components _ (hC.components_edge hg he)).mp h
  have hedge' : ∀ x, ¬ D.IsZDart (tLetters S) x →
      Side hC.dualPath s (Sum.inl (D.pairing.edge x)) → Side hC.dualPath s (Sum.inl x) :=
    fun x hx h => by
    obtain ⟨hg, he⟩ := T.not_path_of_not_isT hx
    exact (side_iff_of_components _ (hC.components_edge hg he)).mpr h
  -- a cell with a dart on side `s` is a cell of `T`
  have hcellT : ∀ c, ∀ x ∈ D.cellDarts c, Side hC.dualPath s (Sum.inl x) → ∃ a, T.cell a = c := by
    intro c x hx hs
    by_contra hne
    push Not at hne
    exact not_side_both hC.dualPath dual_genusZero' hs (H1 c hne x hx)
  -- the dart of `H3`
  obtain ⟨r₀, e₀, he₀, hq₀⟩ := H3
  have he₀T : ¬ D.IsZDart (tLetters S) e₀ := hT'.not_isZDart_of_mem_sideArc he₀
  have hs₀ : Side hC.dualPath s (Sum.inl e₀) := hedge' e₀ he₀T (hC.side_faceArc s 0 hq₀)
  obtain ⟨a, ha⟩ := hcellT _ e₀ (hT'.mem_sideArc he₀).1 hs₀
  -- the orientation
  have hm1 : y' r₀.succ ∈ D.cellDarts (T.cell a) := by rw [ha]; exact (hT'.step r₀).mem'
  have hsame : y' r₀.castSucc = T.y a.castSucc := by
    rcases (T.band.step a).only _ hm1 (hT'.isZ _) with h | h
    · exfalso
      have hm2 : T.y a.succ ∈ D.cellDarts (cell' r₀) := by rw [← ha]; exact T.y_mem a
      have h3 : T.y a.succ = D.pairing.edge (y' r₀.castSucc) := by
        rcases (hT'.step r₀).only _ hm2 (T.band.isZ _) with h' | h'
        · exact h'
        · exact absurd (h'.trans h).symm (T.band.edge_ne _ _)
      have he₁ : e₀ ∈ sideArc D T.cell T.y (!s) a := by
        cases s
        · simp only [sideArc_false] at he₀
          simp only [Bool.not_false, sideArc_true]
          rw [ha, h3, ← h]
          exact he₀
        · simp only [sideArc_true] at he₀
          simp only [Bool.not_true, sideArc_false]
          rw [ha, h3, ← h]
          exact he₀
      have := hC.side_faceArc (!s) a.succ (by rw [faceArc_bandFaces_succ]; exact he₁)
      exact not_side_both hC.dualPath dual_genusZero' hs₀ this
    · have hst := hT'.step r₀
      rw [h, ← ha] at hst
      exact (BandStep.unique_left (T.band.step a) hst).symm
  -- the segment
  obtain ⟨hr₀a, hd0⟩ := T.band.agree_bwd hT' T.start (a := a.val) (b := r₀.val)
    (by have := a.isLt; omega) (by have := r₀.isLt; omega) hsame.symm r₀.val le_rfl
  simp only [Nat.sub_self] at hd0
  set d := a.val - r₀.val with hd
  have hfwd := T.band.agree_fwd hT' T.stop (a := d) (b := 0) (by have := a.isLt; omega)
    (Nat.zero_le _) hd0
  have hdm : d + m' ≤ T.len + 1 := by
    obtain ⟨h, -⟩ := hfwd m' (by omega)
    omega
  have hy : ∀ r : Fin (m' + 1), y' r = T.y ⟨d + r, by omega⟩ := by
    intro r
    obtain ⟨h, h'⟩ := hfwd r.val (by have := r.isLt; omega)
    simp only [zero_add] at h'
    exact h'.symm
  have hc : ∀ r : Fin m', cell' r = T.cell ⟨d + r, by omega⟩ := by
    intro r
    have h1 := (hT'.step r).mem'
    rw [hy r.succ] at h1
    have h2 := T.y_mem ⟨d + r, by omega⟩
    exact D.cell_eq_of_mem _ _ _ h1 (by simpa [Nat.add_assoc] using h2)
  refine ⟨d, hdm, hy, hc, ?_⟩
  -- the `q`-darts on side `s` of `T`
  intro a' x hx hq
  have hxT : ¬ D.IsZDart (tLetters S) x := T.band.not_isZDart_of_mem_sideArc hx
  have hxs : Side hC.dualPath s (Sum.inl x) :=
    hC.side_faceArc s a'.succ (by rw [faceArc_bandFaces_succ]; exact hx)
  have hxm : x ∈ D.cellDarts (T.cell a') := (T.band.mem_sideArc hx).1
  have hex := hedge x hxT hxs
  have hqe : D.IsZDart (qLetters S) (D.pairing.edge x) := isZDart_edge.mpr hq
  by_cases hout : D.pairing.edge x ∈ D.outside
  · have hT0 : D.pairing.edge x ≠ T.y 0 := fun h => hxT (by
      have := isZDart_edge.mpr (T.band.isZ 0)
      rw [← h, D.pairing.edge_edge] at this
      exact this)
    have hTl : D.pairing.edge x ≠ inDart D T.y 0 := by
      rw [inDart_zero]
      intro h
      exact hxT (D.pairing.edge.injective h ▸ T.band.isZ _)
    have hmem := hC.mem_faceArc_of_side (i := 0) (by simpa using hout) hTl hT0 hex
    obtain ⟨r, e, he, hee⟩ := H2 _ hmem hqe
    have hxe : x = e := D.pairing.edge.injective hee.symm
    subst hxe
    have h1 := (hT'.mem_sideArc he).1
    rw [hc r] at h1
    have h2 := T.band.injective (D.cell_eq_of_mem _ _ _ hxm h1)
    rw [Fin.ext_iff] at h2
    simp only at h2
    omega
  · exfalso
    obtain ⟨c, hcm⟩ := D.exists_cell _ hout
    obtain ⟨a'', ha''⟩ := hcellT c _ hcm hex
    subst ha''
    have hbc : D.IsBandCell (qLetters S) (T.cell a') := forall_isBandCell_q hP _ x hxm hq
    have hbc' : D.IsBandCell (qLetters S) (T.cell a'') :=
      forall_isBandCell_q hP _ _ hcm hqe
    obtain ⟨y2, hy2⟩ := hbc'.exists_step (y := x) hcm hq
    by_cases haa : a'' = a'
    · subst haa
      -- a q-annulus of length one
      have hx2 : x = y2 := by
        rcases hy2.only x hxm hq with h | h
        · exact absurd h.symm (D.pairing.edge_ne x)
        · exact h
      subst hx2
      apply no_qAnnulus_of_isMinimal hD 1 (fun _ => T.cell a'') (fun _ => x)
      exact ⟨⟨fun _ => hq, fun _ => hy2, fun i j _ => Subsingleton.elim i j⟩, Nat.one_pos, rfl⟩
    · -- a q-band of length two crossing `T` twice
      obtain ⟨y0, hy0⟩ := hbc.exists_step_left (y := x) hxm hq
      have hQ : IsQBand D 2 ![T.cell a', T.cell a''] ![y0, x, y2] := by
        refine ⟨fun i => ?_, fun i => ?_, fun i j h => ?_⟩
        · fin_cases i
          · simpa using hy0.isZ
          · exact hq
          · exact hy2.isZ'
        · fin_cases i
          · exact hy0
          · exact hy2
        · fin_cases i <;> fin_cases j <;> simp at h ⊢
          · exact haa (T.band.injective h).symm
          · exact haa (T.band.injective h)
      have := tBand_qBand_cross_at_most_once_of_isMinimal hD T.band hQ (j := 0) (j' := 1)
        (i := a') (i' := a'') (by simp) (by simp)
      exact haa this.symm

end CBand

end SDiagram

end

end BurnsideDehn
