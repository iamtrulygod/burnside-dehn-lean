# Errata for arXiv:2010.05381 and Sections 2 and 7–13 of arXiv:2509.17841, found while formalizing them in Lean

> Errata found while formalizing; each entry says what is printed, what is wrong,
> the Lean statement that shows it, the corrected form that is proved, and what the
> later results of the paper use. Statements are about the arXiv version(s) named;
> page numbers refer to those PDFs.

Sections. (A) the printed statement is false; (B) the printed proof has a gap, or the statement needs an extra
hypothesis; (C) typos, wrong cross-references, numbering, wrong citations; (D) choices the paper leaves open (not
errata); (E) where the Lean statement proves more than the paper states (not errata). A statement that is narrower
than the paper anywhere is not listed in (E).

Papers, with the abbreviations used in this repository's notes:

* W20: Francis Wagner, *Torsion subgroups of groups with quadratic Dehn function*, arXiv:2010.05381.
* W25: Francis Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, arXiv:2509.17841.
* [15] in W25: A. Yu. Ol'shanskii, *Polynomially-bounded Dehn functions of groups*, J. Comb. Algebra 2 (2018),
  arXiv:1710.00550.

The notes of this repository do not record version numbers or page numbers, so entries cite section, lemma and
theorem numbers only. Many results appear in both W20 and W25 under different numbers; the notes give the
correspondence (for example W25 Lemma 8.4 is W20 Lemma 8.2), and entries name both.

Conventions. Lean names are given in full; file paths are relative to the repository root. "CITED" refers to
`notes/CITED.md`, which lists the results that W25 Sections 9–13 cite from other papers. Words such as "the
notes read" and "seems" keep the confidence of the notes. Entries follow the order of the papers (W25
numbering).

## (A) The printed statement is false

### A1. W25 Lemma 8.4 (W20 Lemma 8.2): no a-band has two ends on an a-cell

* Printed: in a reduced diagram over the disk presentation of `G_Ω`, no a-band has two ends on an a-cell `π`.
  The notes read the proof as starting from the fact that the contour label of `π` is a reduced word, so that
  such a band has positive length.
* What fails: that does not follow; reducedness only excludes the two ends being consecutive edges of `∂π`,
  and W25 §7.2 counts every a-edge as an a-band of length 0. Example: a machine with one state letter, tape
  letters `a, b, c` in one sector and no rules, and `Ω = {a b a⁻¹ c, b}`. Every diagram of minimal area for the
  word `c` over the disk presentation of `G_Ω` (two cells, dipole-free) glues the cell `a b a⁻¹ c` to itself
  along its two `a`-edges; this `a`-edge is an a-band of length 0 with both ends on that cell. The same picture
  lives over `G_Ω(M)` for the machines of the papers whenever `Ω` contains a cyclically reduced word `a u a⁻¹ v` together with the word `u`, where `u`, `v` are
  nonempty words over the other tape letters of the special input sector (for
  instance `u = bⁿ`, `v = cⁿ` when `Ω` contains all relations of a Burnside group of exponent `n`).
* Lean: `BurnsideDehn.SDiagram.SelfGlue.exists_selfGlued`, `BurnsideDehn.SDiagram.SelfGlue.not_no_aBand_two_ends`
  (`BurnsideDehn/SDiagram/ACellSelfGlue.lean`).
* Corrected form: the statement for a-bands of positive length, `BurnsideDehn.SDiagram.no_aBand_two_ends_gΩDisk`
  (`BurnsideDehn/SDiagram/DiskPres.lean`) and `BurnsideDehn.SDiagram.IsSPres.no_aBand_two_ends_aCell`
  (`BurnsideDehn/SDiagram/AnnuliOmegaCross.lean`), both with the hypothesis `0 < n`.
* Effect: the papers use the lemma in the proof of W25 Lemma 9.1(2) (W20 Lemma 8.3(2)) to exclude an a-cell
  glued to itself inside an innermost θ-annulus. The Lean proof of that case is different: it uses planarity,
  cyclically reduced relators and (MM2) for a-bands of length 0
  (`BurnsideDehn.SDiagram.IsMMinimal.false_of_selfGlued`, `BurnsideDehn/SDiagram/ThetaAnnulusMMinimal.lean`),
  and gives `BurnsideDehn.SDiagram.IsMMinimal.no_tAnnulus` and `BurnsideDehn.SDiagram.IsMMinimal.no_tAnnulus_mΩ`
  (same file). Other uses of the lemma: not checked.

### A2. W20 §8.5 and W25 §9.6: any tight base has length at most `K₀`

* Printed: any tight base has length at most `K₀` (`K₀ = 22L + 1` in W20, where `K₀ − 1` is the number of base
  letters), while any base of length at least `K₀` has a tight prefix. A base is tight if it has the form
  `u x v x` where `x v x` is revolving and no letter of `u` occurs in `x v x`. W25 §9.7 uses the first claim to
  bound the basic width of the tight subcomb.
* What fails: the first claim, for words in general: `u` may repeat letters, so tight words can be arbitrarily
  long. Over a two-letter alphabet (`K₀ = 3`) the word `aⁿ b b` is tight for every `n`. Whether such words occur
  as bases of θ-bands depends on the admissible bases of the machine.
* Lean: `BurnsideDehn.TightBase.not_forall_tight_length_le` with `BurnsideDehn.TightBase.isTight_replicate`
  (`BurnsideDehn/SDiagram/TightBase.lean`).
* Corrected form: `BurnsideDehn.TightBase.exists_tight_prefix` (a word longer than `|α|` has a tight prefix of
  length at most `K₀ = |α| + 1` without tight proper prefix), `BurnsideDehn.TightBase.length_le_of_not_tight_proper_prefix`,
  `BurnsideDehn.TightBase.NoProperTight.length_le`, `BurnsideDehn.TightBase.IsTight.length_le`, and
  `BurnsideDehn.TightBase.tightComb_of_noProper` ((C1) and (C2′) give (C1) and (C2)), where (C2′) is: no maximal
  θ-band has a base with a tight proper prefix. For combs in the repository's sense,
  `BurnsideDehn.SDiagram.CombRegion.IsStronglyTight.length_le` (`BurnsideDehn/SDiagram/Comb.lean`) bounds the bases by
  `2(N + 1) + 1`.
* Effect: the use in W25 §9.7 holds for combs satisfying (C2′). The notes record that the proof of W20 Lemma 8.9
  (W25 Lemma 9.21) produces (C2′): its last step excludes θ-bands with a tight proper prefix (CITED, row 9.21).
  Other uses: not checked.

## (B) The printed proof has a gap, or the statement needs an extra hypothesis

### B1. W25 Lemma 2.5 (W20 Lemma 3.4), "different letters"

* Printed: for a reduced computation with base `Q_iQ_i⁻¹` (respectively `Q_i⁻¹Q_i`) in which every rule
  multiplies the `Q_iQ_{i+1}`-sector by a letter on the left (respectively the `Q_{i−1}Q_i`-sector on the
  right), "different letters" for different rules. W20 states it after Lemma 3.6 of Ol'shanskii–Sapir.
* What is needed: the notes read "different letters" as different letters of the tape alphabet `Y`: a rule and
  another rule may not use a letter and its inverse. Otherwise two rules multiplying by `a` and by `a⁻¹` give the
  reduced history `θθ′` and the tape words `u, a u a⁻¹, u`, and `|a u a⁻¹| = |u| + 2` when `u` neither starts nor
  ends with a letter `a^{±1}`. No counterexample theorem; the example is in the docstring.
* Lean: `BurnsideDehn.lemma_3_4_left`, `BurnsideDehn.lemma_3_4_right` (`BurnsideDehn/SDiagram/Lemma34.lean`), with
  the injectivity hypothesis `hinj`; they are derived from `SMachineEmulation.SMachine.ReducedComp.lemma_2_5_left`
  and `lemma_2_5_right` of `s-machine-emulation-lean`.
* Corrected form: the same lemmas, with `hinj`.
* Effect: the lemma is cited throughout W25 as Lemma 2.5 (CITED). Whether any use needs the other reading: not
  checked.

### B2. W25 Section 7.3 (Lemma 7.3): the θ-bands of a trapezium

* Printed: a trapezium of a computation is cut into θ-bands whose consecutive trimmed top and trimmed bottom
  are identified (the notes do not give the paper's exact wording). Lemma 7.2 (W20 Lemma 6.4) says that the
  bands spell a reduced computation whose history is the history of the trapezium.
* What is needed: read as literal equality of the trimmed labels, the identification can fail for the trapezia
  of computations: the top of the band of a positive rule carries the words `α`, `ω` that the rule writes next
  to the state letters, while the bottom of the next band carries the reduced tape words. For example, with one
  rule `r` that writes `b` to the right of `q₀` and a rule `r₂` with empty domain, the computation
  `q₀ b⁻¹ q₁ → q₀′ q₁ → ⋯` with history `r r₂` has trimmed top `q₀′ b b⁻¹ q₁` in its first band and trimmed
  bottom `q₀′ q₁` in its second, in every dipole-free diagram realizing it. The Lean repository glues the bands
  up to spelling (the two words spell the same S-machine word).
* Lean: `BurnsideDehn.SDiagram.SpTrapezium`, `BurnsideDehn.SDiagram.Trapezium.toSpTrapezium`,
  `BurnsideDehn.SDiagram.SpTrapezium.exists_comp`, `BurnsideDehn.SDiagram.SpTrapezium.exists_reducedComp`
  (`BurnsideDehn/SDiagram/TrapeziumConstrDef.lean`),
  `BurnsideDehn.SDiagram.TrapeziumBoundary.exists_reducedComp_of_decomp`
  (`BurnsideDehn/SDiagram/TrapeziumBoundary.lean`), `BurnsideDehn.SDiagram.TrapeziumBoundary.exists_decomp` and
  `BurnsideDehn.SDiagram.IsTrapezium.lemma72` (`BurnsideDehn/SDiagram/TrapeziumDecomp.lean`).
* Corrected form: Lemma 7.2 for `SpTrapezium`, with the same proof.
* Effect: later uses: not checked.

### B3. W25 §8.2 (W20 §7.2): the inequality for `φ_C(x − y)`

* Printed: `φ_C(x − y) ≤ φ_C(x) − C x y f₂(C x)` for `x ≥ y`, with `φ_C(x) = C x² f₂(C x)`.
* What is needed: also `y ≥ 0`. For `y < 0 ≤ x` and `C x f₂(C x) > 0` the inequality fails. It holds where it is
  used, since `y` is a length. No counterexample theorem.
* Lean: `BurnsideDehn.SDiagram.phiC_sub_le` (`BurnsideDehn/SDiagram/DiskWeight.lean`), with the hypothesis
  `0 ≤ y`; also `BurnsideDehn.SDiagram.phiC_monotoneOn`, `BurnsideDehn.SDiagram.phiC_add_le`, and
  `BurnsideDehn.SDiagram.phiC_hyp_of_paper` (the papers' hypotheses on `f₂` give `f₂(0) ≥ 1`).
* Corrected form: `phiC_sub_le` for `0 ≤ y ≤ x`.
* Effect: not checked.

### B4. W25 Lemma 8.5(2) (W20 Lemma 7.3): removing a white bead

* Printed: if `O′` is obtained from a necklace `O` with `x` white beads by removing one white bead, then
  `μ_J(O) − 2Jx < μ_J(O′) ≤ μ_J(O)`.
* What is needed: `J ≥ 1` for the strict inequality; for `J = 0` both mixtures are `0` and only the second
  inequality holds.
* Lean: `BurnsideDehn.Necklace.mixture_remove_white` (`BurnsideDehn/Diagram/Mixture.lean`), with `hJ : 1 ≤ J`.
* Corrected form: the same lemma.
* Effect: not checked.

### B5. W25 Lemma 9.12 (W20 Lemma 8.10): G-weight is subadditive over a covering

* Printed: if every cell of `Δ` lies in one of the subdiagrams `Δ₁, …, Δₘ` and any nonempty intersection
  `Δᵢ ∩ Δⱼ` (`i ≠ j`) is a q-band, then `wt_G(Δ) ≤ Σ wt_G(Δᵢ)`. The papers take the union of coverings of the `Δᵢ`
  of least G-weight.
* What is needed: the union itself need not be a covering: a cell of a common q-band `Δᵢ ∩ Δⱼ` may be a
  single-cell member of the covering of `Δᵢ` and lie in a special member of the covering of `Δⱼ`. The Lean proof
  drops such single-cell members, which only lowers the G-weight. Two facts are used without comment in the
  papers and are hypotheses in Lean: the G-weights of cells and special subdiagrams are nonnegative, and two
  special subdiagrams that meet inside a q-band meet in a q-band (`hOv`). The second is reduced to q-convexity of
  each special subdiagram, and holds for trapezia and a-trapezia as subdiagrams.
* Lean: `BurnsideDehn.GWeight.Data.wtG_le_sum` and `BurnsideDehn.SDiagram.wtG_le_sum_gData`
  (`BurnsideDehn/SDiagram/GWeight.lean`), `BurnsideDehn.SDiagram.wtG_le_sum_gData_of_convex`
  (`BurnsideDehn/SDiagram/GWeightConvex.lean`), `BurnsideDehn.SDiagram.wtG_le_sum_trapezia` and
  `BurnsideDehn.SDiagram.wtG_le_sum_trapezia_capGw` (`BurnsideDehn/SDiagram/TrapeziumRegion.lean`).
* Corrected form: the same lemmas, with the two hypotheses above.
* Effect: CITED records 11 uses of the lemma in W25 (§9.4, §9.7, §10.4, §11.3, §11.5). Whether any of them is
  affected: not checked.

## (C) Typos, wrong cross-references, numbering, wrong citations

| Where in W25 | Printed | The notes' correction or reading |
|---|---|---|
| Section 13, Lemmas 13.1–13.3 | attributed to "Lemmas 3.2–3.4 of [29]", while the text says they follow as in Section 3 of [28] (adapted from [12]) | CITED concludes that [29] there should read [28]: [29] is W20, whose Lemmas 3.2–3.4 are about S-machine computations (W20 Lemma 3.4 is W25 Lemma 2.5), and Remark 13.6 cites Lemma 3.5 of [28] |
| Lemma 10.15 | cited from [15] as "Lemma 8.2" | in the arXiv version of [15] (arXiv:1710.00550, §8) this is Theorem 8.2 (`BurnsideDehn.Designs.Design.theorem_8_2`, `BurnsideDehn.Designs.exists_const`, `BurnsideDehn/Designs/Theorem82.lean`); [15] Lemma 8.3 is `BurnsideDehn.Designs.Design.exists_maximal` (`BurnsideDehn/Designs/Extension.lean`). The notes record no gap in the printed proof |

## (D) Choices the paper leaves open

These are not errata. Each line is a choice made in the Lean statements, or a difference of the Lean model from
the papers.

* Lemma 8.5(4): the beads `v₁, v₂, v₃` are taken in counterclockwise order, so that `v₂` lies on the arc from
  `v₁` to `v₃`, as the definitions of `y₁` and `y₂` presuppose (`BurnsideDehn.Necklace.mixture_remove_black_middle`).
* Lemma 8.1: the length of a word depends on a parameter `δ`, which is only assumed to be `≥ 0` (no smallness is
  used); parts (b) and the lower bound of (d) assume that every `αᵢ, ωᵢ` of a rule has length at most `1`, which
  the normalization of W25 Lemma 2.1 provides (`BurnsideDehn.SDiagram.shortRules_of_isNormalized`).
* Section 8.2: `ℓ` is machine-specific; here the set `Dw` of configurations added to the relators of `G(S)` and
  `G_Ω(S)` is a parameter (`gDiskPres S Dw`, `gΩDiskPres S Ω Dw`; the set for the papers' `ℓ` is `diskConfigs S ℓ`).
* Section 8.2: `|∂Π|` is taken as the modified length of the relator of `Π`, and `‖∂Π‖` as its number of letters.
* Section 2.1 of the papers: diagrams here have no 0-cells and may have extra closed components, and
  "dipole-free" replaces "reduced"; dipole-free only excludes cancellable pairs of cells sharing an edge, which
  is weaker than "reduced", so the lemmas stated for dipole-free diagrams cover reduced ones.
* Lemmas 7.1 and 8.3: the (θ, q)- and (θ, a)-annulus statements and the statement that two bands cross at most
  once are proved without the papers' condition on the corner cells (see (E)); "a maximal θ-band and a maximal
  q-band (a-band) that cross have exactly one common cell" is stated as "any θ-band and q-band (a-band) have at
  most one common cell".
* Diagrams over the groups of S-machines: the q-bands and θ-bands are bands for all q-letters and all θ-letters
  rather than for one part `Q_i` or one rule; histories and bases are not freely reduced; each relator `ω ∈ Ω`
  of `M_Ω(S)` and `G_Ω(S)` is replaced by its cyclic reduction, so the relation sets agree with the papers'
  only up to conjugation.
* Lemma 10.15: designs (Ol'shanskii 2018, §8) are modelled combinatorially (chords as non-crossing integer
  intervals, arcs as walks in the tree of regions) keeping the planarity of the arcs; without planarity the
  statement fails (`BurnsideDehn/Designs/Basic.lean`).
* Lemma 10.1: the region of an innermost θ-annulus is the side of a simple closed path; the notes say this is
  geometric, taken for granted in the papers, and it is a hypothesis here (`TAnnulusRegion`).

## (E) Where the Lean statement proves more than the paper

These are not errata. Each row is a Lean theorem whose statement says strictly more than the printed one
(weaker hypotheses, a stronger conclusion, or a wider range of the parameters), with no other hypothesis added.
A theorem that is narrower than the paper in some respect is not listed here.

| Where in the paper | What the paper states | What the Lean theorem proves | Lean name | Item |
|---|---|---|---|---|
| W25 Lemma 7.1 (= W20 Lemma 6.1), `(θ, q)`-annuli | a reduced diagram over `M(S)` has no `(θ, q)`-annulus, an annulus whose two corner cells have edges on the outer contour of the annulus | no `(θ, q)`-annulus in the combinatorial sense (a `θ`-band and a `q`-band with common first and last cells and no other common cell), without the condition on the corner cells, in a dipole-free diagram (dipole-free is weaker than reduced, (D)) | `BurnsideDehn.SDiagram.no_crossAnnulus_of_dipoleFree` (`AnnuliReduced.lean`) | (D) |
| W25 Lemma 7.1 (= W20 Lemma 6.1), `(θ, a)`-annuli | the same for `(θ, a)`-annuli | the same without the corner condition | `BurnsideDehn.SDiagram.no_crossAnnulusA_of_dipoleFree` (`AnnuliReduced.lean`) | (D) |
| W25 Lemma 7.1, consequence | a maximal `θ`-band and a maximal `q`-band (`a`-band) that cross have exactly one common cell | any `θ`-band and `q`-band (`a`-band) have at most one common cell, given that there are no annuli of the combinatorial kind above | `BurnsideDehn.Diagram.cross_at_most_once` (`Diagram/Band.lean`) | (D) |

These entries are about the printed arXiv versions named above. Each one is checked by a statement in Lean in this repository, but a reading of a paper can still be mistaken: if you think an entry misreads the paper, or you know of a corrected version, please open an issue.
