# Torsion Subgroups of Groups with Quadratic Dehn Function, in Lean

An unofficial Lean 4 formalization of

> Francis Wagner, *Torsion Subgroups of Groups with Quadratic Dehn Function*, [arXiv:2010.05381](https://arxiv.org/abs/2010.05381), published in Memoirs of the AMS 313 (2025), no. 1589.

It is not affiliated with or endorsed by the author. Main result of the paper: every infinite free Burnside group of exponent n ≥ 248 (n odd or divisible by 29) is a quasi-isometrically embedded subgroup of a finitely presented group with quadratic Dehn function.

## Status

Started 9 December 2026. Nothing is formalized yet. As of that date we found no formalization of this paper,
in Lean or any other proof assistant (GitHub code and repository search, web search, the Hexagon preprint server).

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

## Licence

Apache License 2.0, see `LICENSE`.
