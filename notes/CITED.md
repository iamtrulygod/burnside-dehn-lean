# Results that W25 Sections 9–13 cite from other papers

W25 = F. Wagner, arXiv:2509.17841. Its reference [29] is W20 = F. Wagner, *Torsion subgroups of groups
with quadratic Dehn function* (arXiv:2010.05381; Memoirs AMS 313, 2025). [15] = A. Yu. Ol'shanskii,
*Polynomially-bounded Dehn functions of groups* (J. Comb. Algebra, 2018). [28] = F. Wagner, *Malnormal
subgroups of finitely presented groups* (2024). [12] = A. Yu. Ol'shanskii, *The SQ-universality of
hyperbolic groups* (1995). [5] = W. Dyck (1882), [26] = E. van Kampen (1933).

"Uses" counts the references to the result in W25 Sections 9–13 outside its own statement; the
section is where they occur. "Machine-independent" means the statement and proof make sense for every
(recognizing) S-machine, or for every presentation; "specific" means it depends on the machine M built
in the paper (its sectors, rules, constants, the 'special' input sector, the disk relators), so W25
re-proves an analogue for its own machine.

## Section 9 (diagrams without disks)

| W25 | Cited | Uses | Statement (paraphrase) | Kind | Lean |
|---|---|---|---|---|---|
| 9.1 | W20 8.3 | 4 (§9.5, §10.1, §10.3, §10.4) | In a reduced diagram over M_Ω(M): (1) the region bounded by a θ-annulus has no (θ,q)-cells and its contour is a word over the tape alphabet of the 'special' input sector; (2) an M-minimal diagram has no θ-annuli. | Specific in (1) (only the special input sector has (θ,a)-cells); (2) is general given the definition of M-minimal. Its proof uses the (θ,q)/(θ,a) crossing statements for a θ-annulus and a band ending inside it. | (1), general part, formalized (`ThetaAnnulusRegion`): in a dipole-free diagram over M_Ω(S) the region of a θ-annulus (annulus cells and cells on the inner side) has no (θ,q)-cells (`SDiagram.lemma_9_1_one`), the annulus cells are (θ,a)-cells (`SDiagram.isTACell_tAnnulus`). (2) formalized in full (`ThetaAnnulusMMinimal`, `SDiagram.IsMMinimal.no_tAnnulus`, over every presentation with relators in M_Ω(S), any diagram, closed components allowed; `SDiagram.IsMMinimal.no_tAnnulus_mΩ`): M-minimal diagrams (`MMinimal`, `SDiagram.IsMMinimal`; (MM1) as worded in W20 §8.1 and W25 §9.1); an innermost θ-annulus exists (`SDiagram.exists_innermost_tAnnulus`, from nested cycles of cells, `Diagram.IsCellCycle.exists_side_nest`, and `SDiagram.exists_tAnnulus_inside_tAnnulus`); its inside is not empty (`SDiagram.false_of_tAnnulus_empty`: two of its (θ,a)-cells cancel); an a-cell inside sharing no edge with itself contradicts (MM1) (`SDiagram.IsMMinimal.false_of_innermost`); an a-cell inside glued to itself is impossible (`SDiagram.IsMMinimal.false_of_selfGlued`). The papers exclude the last case by Lemma 8.4, false for length 0 (`ACellSelfGlue`); the proof here uses planarity (a loop of the dual map separates, `CellLoop`), cyclically reduced relators (`Diagram.loop_exists_free`) and (MM2) for a-bands of length 0. Not formalized: the contour label of the region in (1) (machine-specific). Crossing ingredients in `AnnuliOmegaAnnulus`. |
| 9.2 | compare W20 8.4 | — | a-cells of an a-trapezium lie in specific sectors. | Specific | — |
| 9.12 | W20 8.10 | 11 (§9.4, §9.7, §10.4, §11.3, §11.5) | G-weight is subadditive over a covering by subdiagrams meeting along q-bands. | General once the special subdiagrams are given: G-weight is defined through big and impeding a-trapezia, whose definition W25 changes (Remark 9.11: Move-full bases); the lemma only uses that their G-weights are nonnegative and that two of them meeting inside a q-band meet in a q-band. | Formalized for abstract special subdiagrams (`GWeight`): `GWeight.Data.wtG_le_sum`, `SDiagram.wtG_le_sum_gData`; also `wt_G ≤ wt` (`SDiagram.wtG_le_wt`). The two facts above are hypotheses; the second is reduced to q-convexity of each special subdiagram (meets every q-band in an interval; `GWeightConvex`, `SDiagram.wtG_le_sum_gData_of_convex`). Trapezia and a-trapezia as subdiagrams (`TrapeziumRegion`) are q-convex, so the lemma holds with special subdiagrams from any family of them (`SDiagram.wtG_le_sum_trapezia`, `SDiagram.wtG_le_sum_trapezia_capGw`); which ones are special (big, impeding) is machine-specific and stays a parameter. The papers' union of coverings is not always a covering; the proof drops single-cell members lying in a special member. |
| 9.20 | W20 8.8 | 4 (§9.7) | Inequalities between the height, basic width and number of a-edges of a comb. | General given combs (θ-bands and a-trapezia), with W25's constants; one machine-specific input: a (θ, q)-cell has at most one a-edge of the special input sector. | Definitions formalized (`Comb`): combs as subdiagrams (`SDiagram.CombRegion`: the side of a simple closed path with a handle, a q-band whose end q-edges and side `bot(Q)` lie on the contour, every maximal θ-band of the region (`IsMaxTBandIn`) ending at an edge of `bot(Q)`), height, `BasicWidthLE`, bases read toward the handle. The inequalities (1), (2) are not formalized. |
| 9.21 | W20 8.9 | 1 (§9.7) | An M-minimal diagram with θ-edges on the contour whose quasi-rim θ-bands have long bases contains a tight subcomb. | General (Ol'shanskii–Sapir style) | Definitions (`Comb`: `CombRegion.IsSubcomb`, `IsDerivative`, tight combs `CombRegion.IsTight` = (C1)+(C2)) and the word combinatorics (`TightBase`, alphabet `α`, `K₀ = \|α\| + 1`): a base longer than `\|α\|` has a tight prefix of length ≤ `K₀` without tight proper prefix (`TightBase.exists_tight_prefix`); a base without tight proper prefix has length ≤ `K₀`. **Printed claim false for words**: "any tight base has length at most K₀" (`TightBase.not_forall_tight_length_le`: `aⁿ b b`); W25 §9.7 uses it to bound the basic width of the tight subcomb. Correction: the proof of 8.9 yields (C2') no base with a tight proper prefix (`CombRegion.IsStronglyTight`), which implies (C2) and gives bases of length ≤ `2(N+1)+1` (`IsStronglyTight.isTight`, `IsStronglyTight.length_le`). The diagrammatic existence proof (weight-minimal subdiagram cut off by a maximal q-band) is not formalized. |
| 9.22–9.26, 9.28, 9.29 | compare W20 8.12–8.16, 8.18, 8.19 | — | Estimates for tight subcombs. | Specific (re-proved in W25) | — |
| 9.27 | W20 8.17 | 1 (§9.7) | Bounds on the a-lengths of sides of a tight subcomb. | Specific constants | Not formalized |

## Section 10 (diagrams with disks)

| W25 | Cited | Uses | Statement (paraphrase) | Kind | Lean |
|---|---|---|---|---|---|
| 10.1 | W20 9.1 | 1 (§11) | A word is trivial in M_Ω(M) iff it labels a diminished diagram without θ-annuli. | General given the signature/diminished definition and 9.1(1); machine-specific: the contour of the region of an innermost θ-annulus is a word over the special sector's alphabet, trivial in B(A, n), hence one a-cell. | General part formalized (`DiminishedAnnulus`, `SDiagram.lemma_10_1`, `IsDiminished.false_of_tAnnulusRegion`; signatures and diminished diagrams in `Signature`, existence `exists_isDiminished`), for any presentation with relators in M_Ω(S) whose a-relators are not disks. Hypotheses: the region of an innermost θ-annulus is the side of a simple closed path (`TAnnulusRegion`; geometric, not derived here) and its label bounds a diagram with ≤ 1 cell, an a-cell (machine-specific). The proof uses a diminished diagram of least area instead of counting θ-annuli. Reduced = dipole-free. |
| 10.2 | W20 9.2 | 2 (§10.1, §10.3) | Diminished diagrams satisfy (M2): no maximal a-band ends on two different a-cells. | General surgery; the replacement Γ₀ is machine-specific (rules with the whole special-sector alphabet in their domain; uv trivial in B(A, n)). | General part formalized (`Signature`: `SDiagram.IsDiminished.m2`, `IsDiminished.false_of_two_aCells`, via cut-and-paste `IsDiminished.sig_subdiagram_le`): hypothesis = a simple closed path around the two a-cells (and the band) whose label bounds a diagram with no disks, no (θ, q)-cells and ≤ 1 a-cell. Also `IsDiminished.isMinimal_of_m1` (diminished + (M1) ⇒ minimal). |
| 10.3 | W20 9.3 | 2 (§10.2, §11.2) | A reduced computation A(i) → ⋯ → A(i) gives a diagram with contour H(0)⁻¹ W_ac H(0) W_ac⁻¹. | Specific; the general core is W25 Lemma 8.2. | Core: `exists_diagram_of_comp_config`, `cEq_comp_config` (`DiskPres`). |
| 10.4 | compare W20 9.4 | — | Transposition of a θ-band and a disk. | Specific | — |
| 10.5 | W20 9.5 | 4 (§10.2, §11.3) | Two disks sharing two consecutive t-spokes bound a region containing a disk (D-minimal diagrams). | Specific (uses 10.4) | Not formalized |
| 10.6 | W20 9.6 | 6 (§10.2, §10.4, §11.2, §12) | A D-minimal diagram with a disk has a disk with L−4 consecutive t-spokes ending on the contour and no disks between them. | Follows from 10.5 by a planar-graph count (degree L−1); the count is general. | Not formalized |
| 10.7 | W20 9.7 | 4 (§10.3, §11.3, §11.5, §12) | A θ-band crosses at most (L−1)/2 t-spokes of a disk (with variants for two θ-bands). | Specific (disk relators, rules) | Not formalized |
| 10.9 | W20 9.9 | 4 (§10.3, §11.3, §12) | A word is trivial in G_Ω(M) iff it labels a minimal diagram. | General given the definition of minimal; the (M1) step excludes disks by the machine-specific 10.6, 10.7. | Partly formalized (`Signature`): minimal diagrams (`SDiagram.IsMinimal`: (M1), (M2) as in `IsMMinimal`, and (M3)), existence of diminished diagrams (`exists_isDiminished`), diminished ⇒ (M3) (`IsDiminished.m3`), subdiagrams of diminished / D-minimal / (M3) diagrams are diminished / D-minimal / (M3) (`SignatureSubdiagram`), and diminished + (M1) ⇒ minimal given the 10.2 surgery input (`IsDiminished.isMinimal_of_m1`). Not formalized: the (M1) step (transposition of an a-cell with a θ-band). |
| 10.11 | W20 9.13 | 3 (§10.4, §11.3) | A quasi-trapezium can be replaced by a reduced diagram with controlled contour and weight. | Specific (W25 Remark 10.12: needs an analogue of W20 9.12) | Not formalized |
| 10.14 | W20 9.15 | 1 (§11.3) | A λ-shaft has no factorization of a certain kind. | Specific (controlled histories) | Not formalized |
| 10.15 | [15] Lemma 8.2 | 1 (proof of 10.16) | For designs (chords and arcs in a disk) with property P(λ, m), the total arc length is at most c times the number of chords. | Machine-independent (planar combinatorics); long proof | Formalized in full (`Designs/`). Source: Ol'shanskii, J. Comb. Algebra 2 (2018), arXiv:1710.00550, §8 (Definition 8.1 = `Design.PropertyP`; Theorem 8.2 = W25's "Lemma 8.2" = `Design.theorem_8_2`, with c(λ,n) = (2n−1)/λ for 0 < λ < 1, and `exists_const`; Lemma 8.3 = `Design.exists_maximal`, maximality `ChordSystem.Extends.eq_of_isLeaf`). Combinatorial model that keeps the planarity of the arcs (non-interleaving keys of pieces in each region, `Design.noncross`; globally `Design.noncross'`), justified in `Designs/Basic.lean`. Ingredients: non-interleaving ends of disjoint arcs (`Design.ends_noncross`, parity argument), outerplanar degree bound (`exists_le_two_neighbours`, special case of Harary Cor. 11.9, not in Mathlib). No gap found in the printed proof. |
| 10.16 | W20 9.17, from [15] 8.5 | 4 (§10.5, §11.5, §12) | σ_λ(Δ) ≤ C₁ \|∂Δ\|_θ for minimal diagrams. | Specific (shafts), via 10.15 | Not formalized |

## Section 11 (upper bound for minimal diagrams)

| W25 | Cited | Uses | Kind | Lean |
|---|---|---|---|---|
| 11.1 | W20 10.1 | 2 (§11.2, §11.3) | General properties of weakly minimal diagrams and subdiagrams; depends on the weight | Not formalized |
| 11.4, 11.5, 11.7, 11.8, 11.10–11.14, 11.19, 11.20 | W20 10.4, 10.5, 10.7, 10.8, 10.10–10.14, 10.20, 10.21–10.25 | 11.7: 9; 11.11: 7; 11.20: 6; 11.13: 4; 11.19: 4; the others ≤ 2 (all in §11.3–§11.5, 11.7 also §12) | Specific: estimates for cloves and the minimal counterexample, with the paper's constants and weights | Not formalized |
| 11.3, 11.9, 11.16, 11.17 | compare W20 10.3, 10.9, 10.16, 10.17 | — | Specific | — |

## Section 12 (proof of Theorem 1.2)

| W25 | Cited | Uses | Statement (paraphrase) | Kind | Lean |
|---|---|---|---|---|---|
| 12.2 | W20 11.2 | 3 (§12) | G(M) ≅ G_Ω(M). | The machine-specific step is that the relators of G hold in G(M) (W20 11.1, W25 12.1); the rest is von Dyck and holds for every recognizing S-machine. | General step: `SDiagram.gΩGroupEquiv`, `SDiagram.lemma_11_2`, `lemma_11_2_gPres`, `lemma_11_2_gΩDisk` (`SDiagram/GroupOmega`). |
| 12.7 | compare W20 11.7 | — | Big a-trapezia have small area over G(M). | Specific | — |
| 12.8–12.11 | W20 12.1–12.21 | 12.8–12.10: 2 each, 12.11: 1 (§12.5) | Properties of g-minimal diagrams (distortion argument). | Specific | Not formalized |

Von Dyck's theorem ([5], used in 12.2 and 12.3) is Mathlib's `PresentedGroup.toGroup`.

## Section 13 (proof of Theorem 1.3)

W25 cites 13.1–13.3 as Lemmas 3.2–3.4 of [29], but says they follow as in Section 3 of [28] (adapted
from [12]); W20's Lemmas 3.2–3.4 are about S-machine computations (W20 Lemma 3.4 is W25 Lemma 2.5), so
[29] there should read [28].

| W25 | Cited | Uses | Statement (paraphrase) | Kind | Lean |
|---|---|---|---|---|---|
| 13.1 | [28] 3.2 (printed "[29]") | 3 (§13) | w ↦ w̃ (each xᵢ replaced by x_{i,1}⋯x_{i,M}) embeds G = ⟨X \| R⟩ into G̃ = ⟨X̃ \| R̃⟩. | Machine-independent | `InitialEmbedding.embed_injective` (for M ≥ 1; elementary proof by retractions). |
| 13.2 | [28] 3.3 (printed "[29]") | 4 (§13: proof of 13.5, Theorem 1.3) | A nontrivial cyclically reduced word trivial in G̃ has a subword of a cyclic permutation that is a cyclic permutation of some w̃ with w trivial in G; so its length is ≥ M. | Machine-independent (diagrammatic) | Not formalized. Not needed for 13.5: `InitialEmbedding.tildeEquiv` proves 13.5 directly. The Theorem 1.3 proof also uses it for hypothesis (1) of Theorem 1.2. |
| 13.3 | [28] 3.4 (printed "[29]") | 3 (§13) | \|φ(g)\|_X̃ = M\|g\|_X; φ is bi-Lipschitz. | Machine-independent | `InitialEmbedding.wordLength_embed`, `wordLength_embed_inv_mul`. |

Remark 13.6 mentions [28] Lemma 3.5 (Frattini embedding) and [28] Section 15 (congruence extension
property) without using them in proofs; they are not formalized.

## Lemma 3.4 of W20 (cited throughout W25 as Lemma 2.5)

`BurnsideDehn.lemma_3_4_left`, `lemma_3_4_right` (`SDiagram/Lemma34`), from
`SMachineEmulation.SMachine.ReducedComp.lemma_2_5_left/right`. "Different letters" is read as different
letters of Y: with a and a⁻¹ allowed, the history θθ′ gives the tape words u, a u a⁻¹, u, against the
printed bound.
