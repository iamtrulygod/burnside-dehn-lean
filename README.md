# Torsion Subgroups of Groups with Quadratic Dehn Function, in Lean

An unofficial Lean 4 formalization of

> Francis Wagner, *Torsion Subgroups of Groups with Quadratic Dehn Function*, [arXiv:2010.05381](https://arxiv.org/abs/2010.05381), published in Memoirs of the AMS 313 (2025), no. 1589.

It is not affiliated with or endorsed by the author. Main result of the paper: every infinite free Burnside group of exponent n ≥ 248 (n odd or divisible by 29) is a quasi-isometrically embedded subgroup of a finitely presented group with quadratic Dehn function.

## Status

Started 9 December 2026. As of that date we found no formalization of this paper,
in Lean or any other proof assistant (GitHub code and repository search, web search, the Hexagon preprint server).

Done (`BurnsideDehn/Diagram/`): presentations with arbitrary (possibly infinite) sets of cyclically reduced relators;
van Kampen diagrams over them, built on openai/math's combinatorial maps, storing each cell's relator, base dart and
orientation; van Kampen's lemma with area in both directions; the area of a word (minimal area of a diagram, equal to
the minimal number of conjugates of relators); the Dehn function and the relations ≼ and ∼ of §1; dipoles and their
removal, so diagrams of minimal area are dipole-free. Differences from §2.1 of the paper: diagrams have no 0-cells
(free cancellation on the contour is carried by edges with the exterior face on both sides, as in Lyndon–Schupp
singular disk diagrams) and may have extra closed components; "dipole-free" only excludes cancellable pairs of cells
sharing an edge, which is weaker than "reduced" in the paper.

Also done: a combinatorial Jordan curve theorem (`MapCut`: cutting a genus-zero map along a simple closed path raises
the Euler characteristic by 2 and adds exactly one component, so the path separates; derived from openai/math's Euler
bound); the subdiagram bounded by a simple closed path, its contour label, and area inside + area outside = area
(`Subdiagram`); cutting out such a subdiagram and pasting in any diagram with the same contour label, with the area
changing accordingly (`Paste`); `Z`-bands for any set `Z` of generators, their sides, maximal bands, and "if every cell
with a `Z`-edge has exactly two, with opposite signs, maximal bands end on the contour" (`Band`); two bands cross at
most once when there are no `(Z₁, Z₂)`-annuli (`Band.cross_at_most_once`); the inside of a `Z`-annulus, nesting, the
existence of an innermost `Z`-annulus (no `Z`-edges inside), the resulting generic "no `Z`-annuli" step of §6.2
(Lemma 6.1) and of Lemma 7.1 of arXiv:2509.17841, and, without `Z`-annuli, a maximal band through every `Z`-edge with both
ends on the contour (`Annulus`). Differences: the two sides of a path are described only for the component of the
diagram containing the path, and the results on annuli assume a connected diagram with nonempty contour; the
subdiagram and the paste are for the side of the path not containing the exterior face; `(Z₁, Z₂)`-annuli do not require the paper's condition on the corner cells, so the hypothesis "no
such annuli" of `cross_at_most_once` is stronger than the paper's; the presentation-specific step (an innermost annulus
cannot have a `Z`-free inside) is a hypothesis of `no_annulus_of_innermost`; band sides are lists of darts, and that
they are simple paths is not proved; diagrams are only assumed dipole-free, no stronger notion of "reduced" is used.

S-machine diagrams (`BurnsideDehn/SDiagram/`, on top of `s-machine-emulation-lean`; W25 = arXiv:2509.17841 §7,
W20 = arXiv:2010.05381 §6):

* `Groups`: M(S), M_Ω(S), G(S), G_Ω(S) as presentations with cyclically reduced relators (`mPres`, `mΩPres`, `gPres`,
  `gΩPres`), and isomorphisms of their groups with the `PresentedGroup`s `MGroup`, `MGroupΩ`, `GGroup`, `GGroupΩ` of
  `s-machine-emulation-lean` (`mEquiv`, `mΩEquiv`, `gEquiv`, `gΩEquiv`, each sending a generator to itself).
* `Bands`: every relator has no θ-letters or exactly two, of opposite signs, and the same for q-letters over M_Ω(S);
  a (θ, a)-relator has exactly two letters a; so every cell with a θ-edge (q-edge) is a band cell; q-, θ- and
  a-bands and annuli; all θ-edges of a θ-band belong to one rule, all q-edges of a q-band to one part, all a-edges of an
  a-band carry the same letter; the bottom and top arcs of a band cell from the splitting of its relator at its two
  band letters; the history of a q-band (one letter per cell, the same on both sides), the base of a θ-band (one letter
  per (θ, q)-cell, the same on both sides), the tape word of a side, unchanged across (θ, a)-cells.
* `Annuli`: minimal diagrams (least area for the contour label): they exist for every word equal to 1, have no
  dipoles, and are connected when the contour is nonempty (other components can be discarded); the steps of W25
  Lemma 7.1 / W20 Lemma 6.1 that follow from the generic layer: no θ-annuli (q-annuli) over M(S) or M_Ω(S) once no
  innermost one can exist, over M(S) once no θ-annulus has an inner side without cells; maximal θ- and q-bands end on
  the contour; a θ-band and a q-band cross at most once without (θ, q)-annuli.
* `AnnuliTheta`, `AnnuliCycle`, `AnnuliQ`, `AnnuliCross1`, `AnnuliCross`, `AnnuliA`: W25 Lemma 7.1 / W20 Lemma 6.1
  for minimal diagrams over M(S), without hypotheses: no θ-annuli (`no_tAnnulus_of_isMinimal`), no q-annuli
  (`no_qAnnulus_of_isMinimal`), no (θ, q)-annuli (`no_crossAnnulus_of_isMinimal`), no (θ, a)-annuli
  (`no_crossAnnulusA_of_isMinimal`), no a-annuli (`no_aAnnulus_of_isMinimal`); a θ-band and a q-band, or a θ-band and
  an a-band, have at most one common cell (`tBand_qBand_cross_at_most_once_of_isMinimal`,
  `tBand_aBand_cross_at_most_once_of_isMinimal`); maximal θ- and q-bands start and end on the contour
  (`exists_maximal_tBand_of_isMinimal`, `exists_maximal_qBand_of_isMinimal`). The core steps are stated for
  dipole-free diagrams over M(S), with hypotheses such as "no θ-annuli": `no_tAnnulus_of_dipoleFree`,
  `no_qAnnulus_of_dipoleFree`, `no_aAnnulus_of_dipoleFree`, `no_crossBigon`, `no_crossBigonA`. Tools: cycles of cells
  (`IsCellCycle`) with the Jordan curve theorem for them, chords (θ-bands joining two cells of a cycle) and walks along
  bands that start on the inner side of a cycle.
* `AnnuliClosed`, `AnnuliReduced`: W25 Lemma 7.1 / W20 Lemma 6.1 for every dipole-free diagram over M(S), with no
  further hypothesis (no minimality, no connectivity, any S-machine). A dipole-free diagram over M(S) has no closed
  components: every dart lies in the component of a dart of the contour (`exists_outside_components_of_dipoleFree`),
  so the diagram is connected when its contour is nonempty (`components_of_dipoleFree`) and has no darts when its
  contour is empty (`isEmpty_dart_of_dipoleFree`); the proof takes an innermost θ-annulus inside a closed component
  (`Diagram.exists_innermost_closed`, with `MapCut.components_of_side`: both sides of a path lie in its component)
  and finds a dipole on it. Hence: no θ-, q- or a-annuli (`no_tAnnulus_of_dipoleFree'`, `no_qAnnulus_of_dipoleFree'`,
  `no_aAnnulus_of_dipoleFree'`), no (θ, q)- or (θ, a)-annuli (`no_crossAnnulus_of_dipoleFree`,
  `no_crossAnnulusA_of_dipoleFree`), a θ-band and a q-band (a-band) have at most one common cell
  (`tBand_qBand_cross_at_most_once_of_dipoleFree`, `tBand_aBand_cross_at_most_once_of_dipoleFree`), and every θ-edge
  (q-edge) lies on a maximal θ-band (q-band) that starts and ends on the contour
  (`exists_maximal_tBand_of_dipoleFree`, `exists_maximal_qBand_of_dipoleFree`; every maximal band ends on the contour
  by `Diagram.IsMaximal.ends_on_contour`). The `_of_isMinimal` versions remain.
* `AnnuliOmega`, `AnnuliOmegaCross`: W25 Lemma 7.1 / §7.2 and Lemmas 8.3–8.4 (W20 §6.2, Lemmas 8.1–8.2) over
  M_Ω(S), G(S), G_Ω(S) and the disk presentations, for dipole-free diagrams over any presentation with `IsSPres S P`
  (every relator is a relator of M(S) or has no θ-letters and only positive q-letters): no q-annuli and no a-annuli
  (`IsSPres.no_qAnnulus`, `IsSPres.no_aAnnulus`, `no_qAnnulus_mΩ`, `no_aAnnulus_mΩ`). Over M_Ω(S) there can be
  θ-annuli (W20 Lemma 8.3, W25 Lemma 9.1), so chords are found by walking along θ-bands into the inner side of a
  cycle of cells (`Diagram.IsCellCycle.exists_walk`). Over M_Ω(S) a θ-band and a q-band share at most one cell and
  there are no (θ, q)-annuli (`tBand_qBand_cross_at_most_once_mΩ`, `no_crossAnnulus_mΩ`); over `IsSPres`
  presentations this is proved for q-bands running from contour to contour. A θ-band running from contour to contour
  and an a-band share at most one cell (`IsSPres.tBand_aBand_cross_at_most_once`). No a-band of positive length has
  both ends on one a-cell (`IsSPres.no_aBand_two_ends_aCell`).
* `AnnuliOmegaCrossT`: W25 Lemma 8.3(a) (W20 Lemma 8.1(1)) with the roles exchanged: over `IsSPres` presentations,
  a θ-band running from contour to contour and any q-band (which may end on a hub or a disk) share at most one cell
  (`IsSPres.no_crossBigonQ`, `IsSPres.tBand_qBand_cross_at_most_once'`, `tBand_qBand_cross_at_most_once_gΩDisk'`,
  `tBand_qBand_cross_at_most_once_gDisk'`). The corners of the bigon are controlled by walking along the θ-band.
* `AnnuliOmegaAnnulus`: W25 Lemma 8.3(a, b) (W20 Lemma 8.1(1, 2)) for every θ-band: every band is a segment of a
  maximal band or of an annulus (`IsBand.exists_maximal_or_annulus`); a θ-annulus crosses any q-band (which may end on
  a hub or a disk) and any a-band at most once (`IsSPres.tAnnulus_qBand_cross_at_most_once`,
  `IsSPres.tAnnulus_aBand_cross_at_most_once`); hence any θ-band and any q-band (a-band) share at most one cell
  (`IsSPres.anyTBand_qBand_cross_at_most_once`, `IsSPres.anyTBand_aBand_cross_at_most_once`, with versions `_mΩ`,
  `_gΩDisk`, `_gDisk`). No condition on corner cells is assumed: at a corner of the bigon, either the inner side of
  the cycle lies in a side of the other band, or the incoming θ-edge of the annulus lies inside the cycle, and walking
  along the annulus shows that the second case happens at both corners or at neither; a θ-band starting inside the
  bigon cannot end on the annulus at a corner, since it would then be a segment of the annulus.
* `GWeight`: the G-weight of W25 §9.4 (W20 §8.6) for an abstract family of special subdiagrams (big and impeding
  a-trapezia, which depend on the machine) with given G-weights, subdiagrams being represented by their sets of
  cells: coverings (`GWeight.Data.IsCovering`), `wt_G` as the least G-weight of a covering (`GWeight.Data.wtG`,
  attained: `exists_isCovering_eq`), `wt_G ≤ wt` (`wtG_le_sum_wt`, `SDiagram.wtG_le_wt`), the papers' G-weight of a
  special subdiagram `min(wt/2, B)` (`GWeight.capGw`), and W25 Lemma 9.12 (W20 Lemma 8.10, `GWeight.Data.wtG_le_sum`,
  `SDiagram.wtG_le_sum_gData` with overlaps along q-bands). The proof needs two facts the papers use without comment,
  taken as hypotheses: G-weights are nonnegative, and two special subdiagrams that meet inside a q-band meet in a
  q-band (true for a-trapezia, which are not defined here as subdiagrams). The papers' union of coverings need not be
  a covering (a cell of a common q-band can be a single-cell member of one covering and lie in an a-trapezium of
  another); the proof drops such single-cell members.
* `GWeightConvex`: the overlap hypothesis of Lemma 9.12 reduced to a property of each special subdiagram. A set of
  cells is q-convex (`SDiagram.IsQConvex`) if it meets every q-band in an interval of the band; two q-convex sets
  that meet inside a q-band meet in a segment of it, which is a q-band (`SDiagram.isQBandCells_inter`); hence
  Lemma 9.12 for q-convex special subdiagrams with nonnegative G-weights (`SDiagram.wtG_le_sum_gData_of_convex`).
* `ThetaAnnulusRegion`: the general part of W25 Lemma 9.1(1) (W20 Lemma 8.3(1)). In a dipole-free diagram over
  `M_Ω(S)`, the subdiagram bounded by a θ-annulus (its cells and the cells on its inner side, the side without
  contour darts) has no (θ, q)-cells (`SDiagram.lemma_9_1_one`): the cells of the annulus have no q-edges and are
  (θ, a)-cells (`SDiagram.not_qDart_tAnnulus`, `SDiagram.isTACell_tAnnulus`), and neither do the cells inside it
  (`SDiagram.not_qDart_inside_tAnnulus`). A maximal q-band through such a q-edge runs from contour to contour, so it
  leaves the region in both directions and crosses the annulus twice.
* `TrapeziumRegion`: trapezia and a-trapezia (W25 §7.3, §9.3; W20 §6.3, §8.4) as subdiagrams of a diagram
  (`SDiagram.TrapeziumRegion`). The subdiagram is the side, without the exterior face, of a simple closed path (its
  contour `p₁⁻¹q₁p₂q₂⁻¹`, `Diagram.Subdiagram`), with bottom and top θ-bands. Every contour edge, seen from a cell of
  the subdiagram, lies on a side of a q-band (`p₁`, `p₂`) or on the outer side of the bottom or top θ-band (`q₁`,
  `q₂`). Such a region without hubs and disks is q-convex (`TrapeziumRegion.isQConvex`, over `M_Ω(S)`:
  `TrapeziumRegion.isQConvex_mΩ`). The abstract form is `SDiagram.isQConvex_of_boundary`: a q-band leaving and
  re-entering the region would cross the bottom or the top θ-band twice. Hence W25 Lemma 9.12 with the special
  subdiagrams drawn from any family of trapezium regions (`SDiagram.wtG_le_sum_trapezia`); over `M_Ω(S)` with the
  papers' G-weight `min(wt/2, B)` the only parameters are which regions are special and the bound `B ≥ 0`
  (`SDiagram.wtG_le_sum_trapezia_capGw`). `SpTrapezium` describes a whole diagram as a stack of θ-bands without
  a-cells, so it is not used here.
* `MMinimal`: M-minimal diagrams (W20 §8.1, W25 §9.1: conditions (MM1) and (MM2), `SDiagram.IsMMinimal`, with
  a-bands of any length, 0 included). (MM1) has the papers' wording (W20 §8.1 and W25 §9.1 agree): the edges of
  `∂π` are the darts of `π`, counted with multiplicity as in `|∂π|`; an edge starts an a-band crossing `T` if some
  a-band (of (θ, a)-cells, any length) has its first edge there and a cell in common with `T`; `T` is any θ-band
  (annuli included). (MM2) is stated for a-bands with both ends on a-cells, which are maximal. In an M-minimal
  diagram two a-cells sharing an edge are equal (`IsMMinimal.eq_of_edge_mem`). The (MM1) step of W20 Lemma 8.3(2) is
  `IsMMinimal.false_of_aCell_inside`: if the inside of a θ-annulus holds only a-cells, every a-cell there shares an
  edge with itself.
* `ThetaAnnulusNest`: θ-annuli inside θ-annuli (proof of W20 Lemma 8.3(2)). A cell with a θ-edge inside a θ-annulus
  `T` lies on a θ-annulus all of whose cells are inside `T` (`SDiagram.exists_tAnnulus_inside_tAnnulus`), since a
  θ-band entering a cell of `T` through a θ-edge would be a segment of `T`. If no cell inside `T` has a θ-edge
  (`T` innermost), all cells inside `T` are a-cells (`SDiagram.isACell_inside_of_innermost`), and an M-minimal
  diagram has no cell inside `T` sharing no edge with itself (`SDiagram.IsMMinimal.false_of_innermost`).
* `CellLoop`, `ThetaAnnulusMMinimal`: **W25 Lemma 9.1(2) = W20 Lemma 8.3(2)**: an M-minimal diagram over M_Ω(S) has
  no θ-annulus (`SDiagram.IsMMinimal.no_tAnnulus`, for every diagram over a presentation with relators in M_Ω(S),
  closed components allowed; `SDiagram.IsMMinimal.no_tAnnulus_mΩ` over the canonical presentation). Steps: nested
  cycles of cells (`Diagram.IsCellCycle.exists_side_nest`: if the cells of a cycle `C'` lie on side `s` of a cycle
  `C`, the side of `C'` away from `C` lies inside side `s`; this also covers closed components, where neither side
  meets the contour), hence an innermost θ-annulus (`SDiagram.exists_innermost_tAnnulus`); no θ-annulus with an
  empty inside, since two of its (θ, a)-cells would cancel (`SDiagram.false_of_tAnnulus_empty`); no a-cell glued to
  itself inside an innermost θ-annulus (`SDiagram.IsMMinimal.false_of_selfGlued`). The papers exclude the last case
  by W20 Lemma 8.2 (W25 Lemma 8.4), which is false for a-bands of length 0 (`ACellSelfGlue`). The proof here: a
  dart `x` of a cell with `edge x` on the same cell gives a loop of the dual map (`Diagram.isCellCycle_loop`), which
  separates; consecutive darts of a cell are never paired, since relators are cyclically reduced
  (`Diagram.face_ne_edge`), and the self-gluings of a cell do not cross, so each side of the loop carries a dart of
  the cell paired with a dart of another cell or of the contour (`Diagram.loop_exists_free`). On the side of the
  loop away from the θ-annulus such a cell would be an a-cell inside the innermost annulus; by (MM2) for a-bands of
  length 0 its darts are paired among themselves, so it is a whole component (`Diagram.mem_of_components_of_closed`),
  which is impossible on a side of the loop. Only (MM2) for a-bands of length 0 is used in this case.
* `ACellSelfGlue`: W25 Lemma 8.4 (W20 Lemma 8.2) is false for a-bands of length 0, that is, for an a-cell glued to
  itself along an a-edge. The paper's argument (the contour label of the a-cell is cyclically reduced, so the band
  has positive length) only excludes consecutive edges. Counterexample (`not_no_aBand_two_ends`, `exists_selfGlued`):
  for a machine with no rules, tape letters a, b, c in one sector and Ω = {a b a⁻¹ c, b}, every diagram of least area
  for the word c over the disk presentation of G_Ω(S) (such diagrams exist, have two cells and are dipole-free) glues
  the cell a b a⁻¹ c to itself along its two a-edges. The diagram uses only a-cells, so the same picture arises over
  the papers' machines whenever Ω contains a u a⁻¹ v and u for nonempty words u, v in other letters (in the Burnside
  case, a bⁿ a⁻¹ cⁿ and bⁿ). The corrected statement, for a-bands of positive length, is `no_aBand_two_ends_gΩDisk`
  / `IsSPres.no_aBand_two_ends_aCell`.
* `Lemma34`: W20 Lemma 3.4 (W25 Lemma 2.5; Lemma 3.6 of Ol'shanskii–Sapir) for computations with base Q_i Q_i⁻¹
  (`lemma_3_4_left`) or Q_i⁻¹ Q_i (`lemma_3_4_right`), from `SMachineEmulation.SMachine.ReducedComp.lemma_2_5_left/right`.
  "Different letters" is read as different letters of Y (with a and a⁻¹ allowed, the history θθ′ gives tape words
  u, a u a⁻¹, u, against the printed bound); the lengths |u_j| are free-group norms of the tape words.
* `GroupOmega`: the general step of W20 Lemma 11.2 / W25 Lemma 12.2: if the a-relators Ω are consequences of a set
  rels₁ ⊆ F(Y) whose elements are trivial in G(S), the identity on the generators gives G(S) ≅ G_Ω(S)
  (`lemma_11_2`, `gΩGroupEquiv`, `lemma_11_2_gPres`, and `lemma_11_2_gΩDisk` for the disk presentation). That the
  relators hold in G(M) (W20 Lemma 11.1, W25 Lemma 12.1) is specific to the papers' machines and is a hypothesis.
* `CellCount`: the number of cells of a diagram whose relator satisfies a predicate (`Diagram.cellCount`),
  followed through dipole removal (`IsDipole.exists_remove`, the construction of `exists_area_add_two` with its
  cells recorded; `exists_dipoleFree_le`: every diagram can be made dipole-free without raising any count or the
  area) and through cut-and-paste (`exists_paste_cellCount`: `count(D') + count(Γ) = count(D) + count(E)` for
  every kind of cell).
* `Signature`: W25 §10.1 / W20 §9.1. The signature `s(Δ)` (numbers of disks, (θ, t)-cells, (θ, q)-cells and
  a-cells in `ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ`, `SDiagram.sig`), the 2- and 1-signatures, diminished, D-minimal and minimal
  diagrams and (M3) (`IsDiminished`, `IsDMinimal`, `IsM3`, `IsMinimal`). Which relators are disks (a set `Dk`)
  and which parts are `t`-letters (a set `tP`) are machine-specific parameters. Every word equal to `1` labels
  a diminished diagram (`exists_isDiminished`, the first step of W25 Lemmas 10.1 and 10.9, which the papers
  get from a grading and the strengthened van Kampen lemma; here from the well-foundedness of the lexicographic
  order and `exists_dipoleFree_le`), also one of least area among them (`exists_isDiminished_area_min`); a
  diminished diagram has least signature among all diagrams with its label (`IsDiminished.sig_le`), is
  D-minimal and satisfies (M3); a minimal diagram is M-minimal. **Cut and paste**: the subdiagram on one side of
  a simple closed path of a diminished (D-minimal, (M3)) diagram has least signature (number of disks,
  2-signature) among all diagrams with its contour label (`IsDiminished.sig_subdiagram_le`,
  `IsDMinimal.sig₁_subdiagram_le`, `IsM3.sig₂_subdiagram_le`), and a diminished diagram of least area has no
  such subdiagram whose label bounds a diagram of no larger signature and smaller area
  (`IsDiminished.false_of_paste_area`). `SignatureSubdiagram`: a dipole of such a subdiagram is a dipole of the
  diagram (`Diagram.dipoleFree_subdiagram`), so the subdiagram of a diminished (D-minimal, (M3)) diagram is
  diminished (D-minimal, (M3)) (`IsDiminished.subdiagram`, `IsDMinimal.subdiagram`, `IsM3.subdiagram`), as the
  papers note. **W25 Lemma 10.2 (W20 Lemma 9.2), general part**
  (`IsDiminished.false_of_two_aCells`, `IsDiminished.m2`): a diminished diagram satisfies (M2) given, for an
  a-band joining two distinct a-cells, a simple closed path around them whose label bounds a diagram `Γ₀` with
  no disks, no (θ, q)-cells and at most one a-cell. Building `Γ₀` is machine-specific in the papers (every rule
  of the band's history has the whole special-sector alphabet in its domain, so `u H v H⁻¹` reduces to `uv`
  by (θ, a)-cells, and `uv` is trivial in `B(A, n)`), so `Γ₀` is a hypothesis. With it, a diminished diagram
  satisfying (M1) is minimal (`IsDiminished.isMinimal_of_m1`, the remark after Lemma 10.2).
* `DiminishedAnnulus`: **W25 Lemma 10.1 (W20 Lemma 9.1), general part** (`lemma_10_1`,
  `IsDiminished.false_of_tAnnulusRegion`): over a presentation with relators in `M_Ω(S)` whose a-relators
  are not disk relators, a word is equal to `1` iff it labels a diminished diagram without θ-annuli, given two
  inputs: the region of an innermost θ-annulus (annulus and inside) is the side of a simple closed path
  (`TAnnulusRegion`; geometric, taken for granted in the papers and not derived here), and its contour label
  labels a diagram with at most one cell, an a-cell (machine-specific: by the specific part of Lemma 9.1(1)
  the label is a word over the special input sector's alphabet trivial in `B(A, n)`). The proof works with a
  diminished diagram of least area instead of counting θ-annuli; it uses that the inside of an innermost
  θ-annulus is nonempty and consists of a-cells.
* `TightBase`: revolving and tight bases (W20 §5, §8.5; W25 §9.6) over any finite alphabet `α`, with
  `K₀ = |α| + 1`: every word longer than `|α|` has a tight prefix of length at most `K₀` without tight proper
  prefix (`exists_tight_prefix`), and a word without tight proper prefix has length at most `K₀`
  (`length_le_of_not_tight_proper_prefix`). **Printed statement false**: "any tight base has length at most
  `K₀`" fails for words, since `u` in `u x v x` may repeat letters (`not_forall_tight_length_le`, `aⁿ b b`
  over `Bool`); whether such words occur as bases of θ-bands depends on the machine. The use in W25 §9.7
  (the basic width of a tight comb is at most `K₀`) holds for combs satisfying (C2'): no base has a tight
  proper prefix (`NoProperTight.length_le`); (C1) and (C2') imply (C1) and (C2) (`tightComb_of_noProper`),
  and the proof of W20 Lemma 8.9 / W25 Lemma 9.21 produces (C2').
* `Comb`: combs, handles and subcombs as subdiagrams, in the style of `TrapeziumRegion` (W20 §8.5, W25 §9.6):
  `CombRegion` (the side of a simple closed path with a handle, a q-band whose end q-edges and whose side
  `bot` lie on the contour of the region, every maximal θ-band of the region (`IsMaxTBandIn`) ending at an edge
  of `bot(Q)`), height, `BasicWidthLE`, bases read toward the handle, tight combs (`CombRegion.IsTight`, (C1)
  and (C2)) and strongly tight combs ((C1) and (C2'), `IsStronglyTight`; their bases have length at most
  `2(N + 1) + 1`, `IsStronglyTight.length_le`), subcombs (`IsSubcomb`: the handle is a maximal q-band of the
  diagram and the contour of the comb lies on `bot(Q)` and on the contour of the diagram) and derivative
  subcombs (`IsDerivative`). M-minimality is a property of the ambient diagram.
* `InitialEmbedding` (outside `SDiagram`): W25 Lemmas 13.1, 13.3 and 13.5, the initial embedding x ↦ x_{x,0}⋯x_{x,M−1}
  of G = ⟨X | R⟩ into G̃ = ⟨X̃ | R̃⟩: injective for M ≥ 1 (`embed_injective`), |φ(g)|_X̃ = M|g|_X
  (`wordLength_embed`, `wordLength_embed_inv_mul`), and G̃₁ ≅ G̃₂ for R₂ ⊆ R₁ presenting the same group (`tildeEquiv`).
  W25 cites 13.1–13.3 as Lemmas 3.2–3.4 of W20 but attributes the construction to Section 3 of Wagner, *Malnormal
  subgroups of finitely presented groups* (2024); W20's Lemmas 3.2–3.4 are about S-machines. The proofs here are
  elementary (retractions x_{x,j′} ↦ x or 1) instead of diagrammatic, and Lemma 13.5 does not use Lemma 13.2.
  Relators are elements of F(X) (Mathlib's `PresentedGroup`); a presentation `P` of this library has group
  `PresentedGroup (FreeGroup.mk '' P.rels)`. The presentation P̃ as a `Presentation` (relators r̃ as words) is not built.
* `notes/ERRATA.md`: the statements of W20 and W25 that are false as printed or need an added hypothesis, with the Lean
  counterexamples and the corrected forms.
* `notes/CITED.md`: the results W25 Sections 9–13 cite from W20 and other papers, where they are used, whether they
  are machine-independent, and their Lean names.
* `TrapeziumBand`, `Trapezium`, `TrapeziumBuild`: trapezia (W25 §7.3, W20 §6.3). The band lemma for cyclic
  S-machines (W20 Lemma 6.2, `IsTBand.exists_admits`): in a dipole-free diagram over M_Ω(S), the trimmed side of a
  θ-band whose first and last cells are (θ, q)-cells spells a θ-admissible word W, and its other side spells W·θ. A
  trapezium (`Trapezium`) is given by its decomposition into θ-bands, with height, history, base, and trimmed bottom
  and top. W25 Lemma 7.2 / W20 Lemma 6.4: the bands of a trapezium spell a reduced computation whose history is the
  history of the trapezium (`Trapezium.exists_comp`, `Trapezium.exists_reducedComp`). The algebraic and area content
  of W25 Lemma 7.3: every computation W₀ → ⋯ → W_t gives a diagram over M(S) with contour label p₁⁻¹W₀p₂W_t⁻¹, the
  history on p₂, and at most t·max‖W_i‖ cells (`exists_diagram_of_comp`).
* `TrapeziumConstr*`: W25 Lemma 7.3 by an explicit construction. A computation W₀ → ⋯ → W_t (t ≥ 1) with history H
  gives a diagram over any presentation containing the relators of M(S), one θ-band per rule application, with a
  trapezium whose trimmed bottom spells W₀, trimmed top spells W_t, history H and height t, and at most t·max‖W_i‖
  cells (`exists_spTrapezium`). `TrapeziumConstrEmb` follows cells and edges through the van Kampen constructions
  (one cell, rotation, disjoint union, folding two contour edges, folding a freely trivial contour segment);
  `TrapeziumConstrStrip` builds strips of cells and shows they are bands; `TrapeziumConstrBand` builds the θ-band of
  one rule application; `TrapeziumConstrZip` glues two band sides that spell the same word; `TrapeziumConstrPrep`
  prepares a band for gluing; `TrapeziumConstr` stacks the bands. The trapezium is an `SpTrapezium`
  (`TrapeziumConstrDef`): consecutive bands meet along words that spell the same S-machine word rather than along
  equal words, since literal equality fails for trapezia in general (the file gives an example); every `Trapezium` is
  an `SpTrapezium`, and Lemma 7.2 holds for `SpTrapezium` (`SpTrapezium.exists_reducedComp`).
  `TrapeziumConstrRed*`: for a reduced computation (`S.ReducedComp W h W'`, h ≠ []) the constructed diagram is
  dipole-free (`exists_spTrapezium_dipoleFree`), shown by proving that no two cells are mirror images across an edge;
  no cyclic hypothesis is needed.
* `TrapeziumBoundary`, `TrapeziumBoundaryWords`: trapezia by their contour, as W25 §7.3 / W20 §6.3 define them: a
  dipole-free diagram over M(S) whose contour reads p₁⁻¹q₁p₂q₂⁻¹, with p₁, p₂ sides of q-bands and q₁, q₂ the parts of
  sides of θ-bands from their first to their last q-edge (`TrapeziumBoundary`, `IsTrapezium`); bottom, top, sides,
  history, height and base read off the contour (`TrapeziumBoundary.contour_label`, `history_eq_right`,
  `history_length`). Lemma 7.2 in this form for a trapezium given with a decomposition into θ-bands glued up to
  spelling (`TrapeziumBoundary.exists_reducedComp_of_decomp`). Gluing up to cancellations of tape letters gives the
  gluing of `SpTrapezium` (`IsTBand.spells_of_tapeRed`), and a non-interleaving matching of the darts along the
  corridor between two bands gives such a gluing (`exists_tapeRed_corridor`).
* `TrapeziumDecomp*`: for a cyclic S-machine, every trapezium (`IsTrapezium`: a dipole-free diagram over M(S) with
  the contour of a trapezium) decomposes into its maximal θ-bands, glued up to spelling, with bottom, top and history
  read off the contour (`TrapeziumBoundary.exists_decomp`, `IsTrapezium.exists_decomp`); hence W25 Lemma 7.2 /
  W20 Lemma 6.4 for trapezia (`TrapeziumBoundary.lemma72`, `IsTrapezium.lemma72`; `lemma72_of_isMinimal` is the
  special case of minimal diagrams).
* `Diagram/Mixture`, `SDiagram/Length`, `SDiagram/LengthBands`, `SDiagram/Mixture`: lengths and mixtures (W25 §8.1
  and §8.3, W20 §7.1 and §7.3). The length of a word depends on a parameter δ: θ- and q-letters have length 1,
  a-letters length δ, (θ, a)-syllables length 1, and a word's length is the least length of a decomposition into
  letters and syllables (attained, `isLeast_mlen`); a path's length is that of its label. W25 Lemma 8.1 (a)–(d) (W20
  Lemma 7.1; Lemma 6.2 of Ol'shanskii–Sapir, Conjugacy problem in groups with quadratic Dehn function):
  `max_le_mlen`, `IsQBand.mlen_botLabel`, `mlen_append_le`, `mlen_add_mlen_sub_le`, `IsTBand.card_cells_bot`.
  Necklaces are lists of white and black beads up to rotation, with the sets `P_j` and the `J`-mixture; W25 Lemma 8.5
  (1)–(4) (W20 Lemma 7.3; Lemma 6.1 of Ol'shanskii–Sapir, J. Topology 5 (2012)): `mixture_le`,
  `mixture_remove_white`, `mixture_remove_black`, `mixture_remove_black_middle`. The mixture μ(Δ) of a diagram puts a
  white bead on each θ-edge and a black bead on each q-edge of the contour; it does not depend on where the contour
  starts or on its direction. Differences: δ is only assumed ≥ 0 (no smallness is used); (b) and the lower bound of
  (d) assume every αᵢ, ωᵢ of a rule has length ≤ 1, which the normalization of W25 Lemma 2.1 provides
  (`shortRules_of_isNormalized`); the cell-type hypotheses of (b) and (d) are proved over M(S), M_Ω(S), G(S) and
  G_Ω(S); (d) also holds in the sharper form l_a − l_b ≤ m ≤ l_a + l_b; the strict inequality of Lemma 8.5 (2) needs
  J ≥ 1; in (4) the bead v₂ lies on the arc from v₁ to v₃, as the paper's y₁, y₂ presuppose; removals are stated
  with the removed bead first (necklaces are lists up to rotation).
* `DiskPres`, `DiskWeight`: disks and weights (W25 §8.2, W20 §7.2). The disk presentations `gDiskPres S Dw` and
  `gΩDiskPres S Ω Dw` add the written-out configurations of a set `Dw` to the relators of G(S) and G_Ω(S); W25's set
  for its machine-specific ℓ is `diskConfigs S ℓ`. W25 Lemma 8.2 (W20 Lemma 7.2) as in the papers: when every rule
  locks the Q_N Q_0-sector, the trapezium of a computation of configurations has both sides labelled by the copy of
  the history in the letters θ₀^{±1} (`cEq_comp_config`, `exists_diagram_of_comp_config`), and one hub then gives a
  diagram for an accepted configuration with at most t·K + 1 cells (`exists_diagram_of_accepts`,
  `lemma_8_2_of_trapezium`); hence the disk presentations present G(S) and G_Ω(S) when Y_{s+1} = ∅ (`gDiskEquiv`,
  `gΩDiskEquiv`). Lemma 8.3 (for (θ, q) and (θ, a) in the contour-to-contour form) and Lemma 8.4 over the disk
  presentation of G_Ω(S) (`no_qAnnulus_gΩDisk`, `no_aAnnulus_gΩDisk`, `tBand_qBand_cross_at_most_once_gΩDisk`,
  `tBand_aBand_cross_at_most_once_gΩDisk`, `no_aBand_two_ends_gΩDisk`); they use only that disk relators have no
  θ-letters and only positive q-letters. The weight `wt` is the sum over cells of 1, C₁|∂Π|² or φ_{C₁}(‖∂Π‖), with
  φ_C(x) = C x² f₂(C x); φ_C is nondecreasing and superadditive, and φ_C(x − y) ≤ φ_C(x) − C x y f₂(C x) for
  0 ≤ y ≤ x (`phiC_monotoneOn`, `phiC_add_le`, `phiC_sub_le`), assuming C ≥ 0, f₂ nondecreasing on [0, ∞) and
  f₂(0) ≥ 0 (implied by the papers' hypotheses; the papers state the last inequality for x ≥ y only, and it fails
  for some y < 0). Differences: ℓ is a parameter (the set `Dw`); |∂Π| is the modified length of the relator and
  ‖∂Π‖ its number of letters; the hub gets the disk weight; that φ_C on ℕ is equivalent to n²f₂(n) is not
  formalized.

Differences from the papers in `SDiagram`: the relators of M(S) and the hub are reduced words for the relators of
`s-machine-emulation-lean` (the same relation sets, `mk_image_mRels`, `mk_image_gRels`), but each relator ω ∈ Ω of
M_Ω(S) and G_Ω(S) is replaced by its cyclic reduction (a conjugate), so there the relation sets agree only up to
conjugation; in all four cases the groups are isomorphic, not definitionally equal; the q-bands and
θ-bands are bands for all q-letters and all θ-letters rather than for one part `Q_i` or one rule (the same bands, see
`IsQBand.part_eq`, `IsTBand.rule_eq`); histories and bases are not freely reduced; dipole-free diagrams replace
reduced ones (dipole-free is weaker than reduced, so Lemmas 7.1 and 7.2 as proved here cover reduced diagrams; the
papers' diagrams are connected, and connectivity of a dipole-free diagram over M(S) is proved, not assumed); the
(θ, q)- and (θ, a)-annuli of Lemma 7.1 are excluded without the papers' condition on the corner cells, which is
stronger than the papers' statement; as in the papers, a-bands consist of (θ, a)-cells (`IsABand`), so the
(θ, a)-annulus statement assumes this of its a-band; "a maximal θ-band and a maximal q-band (a-band) that cross have
exactly one common cell" is stated as "any θ-band and q-band (a-band) have at most one common cell". `Trapezium` and
`SpTrapezium` describe a trapezium by its decomposition into θ-bands, `IsTrapezium` is the papers' definition by
the contour, and `exists_decomp` connects them; the band lemma and Lemma 7.2 assume a cyclic S-machine, as the papers do (W25 §7.1 and W20 §6.1 define
M(S) and G(S) only for cyclic recognizing S-machines; for a non-cyclic hardware the Lean M(S) still has the
relations of the wrap-around sector, so a θ-band can carry a base `Q_N Q_0` that is not admissible), while Lemma 7.1
holds for every S-machine; a side of a band spells a word (`Spells`) when the state letters agree and the tape words
are equal in F(Y); the bottom of the paper's j-th band is the top label of that band in the band API. Lemma 8.4 is
false for a-bands of length 0 and is proved for a-bands of positive length (see `ACellSelfGlue`). The (θ, q)- and
(θ, a)-statements of Lemmas 7.1 and 8.3 hold for any θ-band and any q-band (a-band) over every `IsSPres`
presentation, including G(S), G_Ω(S), M_Ω(S) and the disk presentations, without the papers' condition on corner
cells (`AnnuliOmegaAnnulus`). Not done: which trapezium regions are special for the G-weight (big and impeding
a-trapezia depend on the machine: bases, Move-full bases, step histories), and the derivation of a
`TrapeziumRegion` from the papers' a-trapezia given as diagrams (the regions are described by their contour edges).
Of W25 Lemma 9.1 (W20 Lemma 8.3) done are the absence of (θ, q)-cells in the region of a θ-annulus
(`ThetaAnnulusRegion`) and all of part (2) (`ThetaAnnulusMMinimal`, `SDiagram.IsMMinimal.no_tAnnulus`; the
self-glued a-cell case, which the papers exclude by the false length-0 case of Lemma 8.4, is proved from planarity,
cyclically reduced relators and (MM2) for a-bands of length 0); not done is the contour label of that region (a word
over the tape alphabet of the special input sector, which depends on the machine). Of W25 Lemmas 9.20 and 9.21 (W20 Lemmas 8.8, 8.9) done are the definitions (`Comb`) and the
word combinatorics of tight bases (`TightBase`); not done are the inequalities of Lemma 9.20 (weight, height,
basic width and a-lengths of a comb; they need the a-cell perimeter count `Σ|∂π| ≤ bh + α`, whose
machine-specific input is that a (θ, q)-cell has at most one a-edge of the special input sector, and the
comparison of consecutive θ-bands of a comb) and the diagrammatic part of Lemma 9.21 (a weight-minimal
subdiagram cut off by a maximal q-band); the derivation of a `CombRegion` from a q-band of a diagram (that a
maximal q-band divides a diagram into two parts) is not done either. Of W25 Lemmas 10.1, 10.2 and 10.9 (W20
Lemmas 9.1, 9.2, 9.9) done are the general parts listed above (`Signature`, `DiminishedAnnulus`); not done:
the geometric inputs (that the region of an innermost θ-annulus, and the subdiagram formed by two a-cells and
an a-band, are bounded by simple closed paths), that subdiagrams of minimal and M-minimal diagrams
satisfy (M1) and (M2), and the (M1) step of Lemma 10.9 (the transposition of an
a-cell and a θ-band, which also uses the machine-specific Lemmas 10.6 and 10.7 to exclude disks), so Lemma
10.9 is reduced to (M1) for a diminished diagram (`IsDiminished.isMinimal_of_m1`). Also not done: the other
results of W25 §9–13 marked as not formalized in `notes/CITED.md`.


**Designs in a disk (Ol'shanskii 2018, §8).** `BurnsideDehn/Designs/` formalizes §8 of A. Yu. Ol'shanskii,
*Polynomially-bounded Dehn functions of groups*, J. Comb. Algebra 2 (2018), arXiv:1710.00550, cited in W25 as
Lemma 8.2 (W25 10.15). Designs (disjoint chords and disjoint arcs in a disk) are modelled combinatorially: chords are
non-crossing integer intervals, regions are recorded by their enclosing chords, arcs are walks in the tree of
regions, and the planarity of the arcs is kept (pieces of different arcs inside a region have non-interleaving keys
on its boundary circle; without planarity the statement fails). `Design.PropertyP` is Definition 8.1,
`Design.exists_maximal` is Lemma 8.3 (arcs extend to arcs joining two different peripheral half-disks; maximality
`ChordSystem.Extends.eq_of_isLeaf`), and `Design.theorem_8_2` / `Design.exists_const` is Theorem 8.2 with the explicit
constant: Property P(λ, n) for 0 < λ < 1 implies ℓ(Q) ≤ ((2n − 1)/λ)·#T. The proof uses a parity argument for the
non-interleaving of the ends of disjoint arcs (`Design.ends_noncross`) and the special case of Harary, Cor. 11.9,
that a graph drawn without interleaving edges on points of a line has a vertex of degree at most 2
(`exists_le_two_neighbours`; not in Mathlib). No gap was found in the printed proof.

## Plan

1. Van Kampen diagrams over a presentation as planar maps, with the lemma "diagram ↔ product of conjugates", and
   the Dehn function. Candidates to reuse: `WordDisk` / `WordPicture` in openai/math (Apache-2.0),
   `greendlinger-dehn-lean` (pair-fold complexes; not planar maps).
2. Bands (q-, θ-, a-bands), annuli and trapezia in diagrams over the groups of S-machines; the machines M₁, M₂, M₃ of
   the paper (S-machines from `s-machine-emulation-lean`).
3. The lemmas that the 2025 paper `dehn-embedding-lean` cites: Lemma 3.4 (done, `Lemma34`), Section 8.6 (impeding
   a-trapezia, G-weight), Lemma 8.11, Sections 11.1–11.2 (Lemmas 11.1–11.6), and what they need; see
   `notes/CITED.md` for the full list and its status.
4. The main theorem.

Uses: `s-machine-emulation-lean` (S-machines). Used by: `dehn-embedding-lean`.

Only results proved in the paper (or in the published work it cites) are formalized here. Statements are meant to say at
least what the paper proves; any narrowing is listed here.

## Build

Lean 4.37.0-rc1 and Mathlib commit `31ce06e` (see `lean-toolchain` and `lakefile.toml`), and
[`s-machine-emulation-lean`](https://github.com/iamtrulygod/s-machine-emulation-lean): `lake build`.

## Third-party code

The folder `OAI/` contains 49 Lean modules of [openai/math](https://github.com/openai/math) at commit
`3344da59991ed94f9ba711217b29c1d760badfa6` (25 November 2026), licensed under the Apache License 2.0 (the same
licence text as `LICENSE`; openai/math has no NOTICE file). They are the modules that
`OAI.Geometry.HyperbolicGroups.WordPicture`, `WordPictureExist`, `WordPictureLiteral` and `WordPictureArea` need,
transitively, with the paths and module names they have under `lean/` upstream; they build as the Lean library `OAI`.
The upstream files have no copyright header. Three of them were modified to compile with Lean 4.37.0-rc1 and say so
in their first line; no statement was changed:

* `OAI/Geometry/HyperbolicGroups/InvolutionPairs.lean`: induction case tag `h` renamed `ind`;
* `OAI/Geometry/HyperbolicGroups/WordDisk.lean`, `OAI/Geometry/HyperbolicGroups/WordPictureExist.lean`: `Subgroup`
  carrier written as a set-builder.

All other files in `OAI/` are unmodified copies.

## Licence

Apache License 2.0, see `LICENSE`.
