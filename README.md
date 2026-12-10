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

## Plan

1. Van Kampen diagrams over a presentation as planar maps, with the lemma "diagram ↔ product of conjugates", and
   the Dehn function. Candidates to reuse: `WordDisk` / `WordPicture` in openai/math (Apache-2.0),
   `greendlinger-dehn-lean` (pair-fold complexes; not planar maps).
2. Bands (q-, θ-, a-bands), annuli and trapezia in diagrams over the groups of S-machines; the machines M₁, M₂, M₃ of
   the paper (S-machines from `s-machine-emulation-lean`).
3. The lemmas that the 2025 paper `dehn-embedding-lean` cites: Lemma 3.4, Section 8.6 (impeding a-trapezia, G-weight),
   Lemma 8.11, Sections 11.1–11.2 (Lemmas 11.1–11.6), and what they need.
4. The main theorem.

Uses: `s-machine-emulation-lean` (S-machines). Used by: `dehn-embedding-lean`.

Only results proved in the paper (or in the published work it cites) are formalized here. Statements are meant to say at
least what the paper proves; any narrowing is listed here.

## Build

Lean 4.37.0-rc1 and Mathlib commit `31ce06e` (see `lean-toolchain` and `lakefile.toml`): `lake build`.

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
