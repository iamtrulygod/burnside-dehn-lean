/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Diagram.Presentation
import BurnsideDehn.Diagram.Basic
import BurnsideDehn.Diagram.Constructions
import BurnsideDehn.Diagram.VanKampen
import BurnsideDehn.Diagram.DehnFunction
import BurnsideDehn.Diagram.Dipole
import BurnsideDehn.Diagram.MapCut
import BurnsideDehn.Diagram.Subdiagram
import BurnsideDehn.Diagram.Paste
import BurnsideDehn.Diagram.Band
import BurnsideDehn.Diagram.Annulus
import BurnsideDehn.SDiagram.Groups
import BurnsideDehn.SDiagram.Bands
import BurnsideDehn.SDiagram.Annuli
import BurnsideDehn.SDiagram.AnnuliTheta
import BurnsideDehn.SDiagram.AnnuliCycle
import BurnsideDehn.SDiagram.AnnuliQ
import BurnsideDehn.SDiagram.AnnuliCross1
import BurnsideDehn.SDiagram.AnnuliCross
import BurnsideDehn.SDiagram.AnnuliA
import BurnsideDehn.SDiagram.AnnuliClosed
import BurnsideDehn.SDiagram.AnnuliReduced
import BurnsideDehn.SDiagram.AnnuliOmega
import BurnsideDehn.SDiagram.AnnuliOmegaCross
import BurnsideDehn.SDiagram.TrapeziumBand
import BurnsideDehn.SDiagram.Trapezium
import BurnsideDehn.SDiagram.TrapeziumBuild
import BurnsideDehn.SDiagram.TrapeziumConstrEmb
import BurnsideDehn.SDiagram.TrapeziumConstrStrip
import BurnsideDehn.SDiagram.TrapeziumConstrBand
import BurnsideDehn.SDiagram.TrapeziumConstrZip
import BurnsideDehn.SDiagram.TrapeziumConstrPrep
import BurnsideDehn.SDiagram.TrapeziumConstrDef
import BurnsideDehn.SDiagram.TrapeziumConstr
import BurnsideDehn.SDiagram.TrapeziumBoundary
import BurnsideDehn.SDiagram.TrapeziumBoundaryWords
import BurnsideDehn.SDiagram.TrapeziumConstrRedFold
import BurnsideDehn.SDiagram.TrapeziumConstrRedZip
import BurnsideDehn.SDiagram.TrapeziumConstrRedCell
import BurnsideDehn.SDiagram.TrapeziumConstrRedBand
import BurnsideDehn.SDiagram.TrapeziumConstrRedStack
import BurnsideDehn.SDiagram.TrapeziumConstrRedPrep
import BurnsideDehn.SDiagram.TrapeziumConstrRed
import BurnsideDehn.SDiagram.TrapeziumDecompFace
import BurnsideDehn.SDiagram.TrapeziumDecompBands
import BurnsideDehn.SDiagram.TrapeziumDecompOrder
import BurnsideDehn.SDiagram.TrapeziumDecompEnds
import BurnsideDehn.SDiagram.TrapeziumDecompSides
import BurnsideDehn.SDiagram.TrapeziumDecompCycle
import BurnsideDehn.SDiagram.TrapeziumDecompFields
import BurnsideDehn.SDiagram.TrapeziumDecompCorridor
import BurnsideDehn.SDiagram.TrapeziumDecompGlue
import BurnsideDehn.SDiagram.TrapeziumDecomp
import BurnsideDehn.Diagram.Mixture
import BurnsideDehn.SDiagram.Length
import BurnsideDehn.SDiagram.LengthBands
import BurnsideDehn.SDiagram.Mixture
import BurnsideDehn.SDiagram.DiskPres
import BurnsideDehn.SDiagram.DiskWeight
import BurnsideDehn.SDiagram.AnnuliOmegaCrossT
import BurnsideDehn.SDiagram.AnnuliOmegaAnnulus
import BurnsideDehn.SDiagram.GWeight
import BurnsideDehn.SDiagram.GWeightConvex
import BurnsideDehn.SDiagram.ThetaAnnulusRegion
import BurnsideDehn.SDiagram.TrapeziumRegion
import BurnsideDehn.SDiagram.MMinimal
import BurnsideDehn.SDiagram.ThetaAnnulusNest
import BurnsideDehn.SDiagram.CellLoop
import BurnsideDehn.SDiagram.ThetaAnnulusMMinimal
import BurnsideDehn.SDiagram.ACellSelfGlue
import BurnsideDehn.SDiagram.Lemma34
import BurnsideDehn.SDiagram.GroupOmega
import BurnsideDehn.SDiagram.CellCount
import BurnsideDehn.SDiagram.Signature
import BurnsideDehn.SDiagram.SignatureSubdiagram
import BurnsideDehn.SDiagram.DiminishedAnnulus
import BurnsideDehn.SDiagram.TightBase
import BurnsideDehn.SDiagram.Comb
import BurnsideDehn.Designs.Basic
import BurnsideDehn.Designs.Walk
import BurnsideDehn.Designs.Parity
import BurnsideDehn.Designs.Face
import BurnsideDehn.Designs.Outerplanar
import BurnsideDehn.Designs.Extension
import BurnsideDehn.Designs.Reduce
import BurnsideDehn.Designs.Theorem82
import BurnsideDehn.InitialEmbedding

/-!
# Torsion Subgroups of Groups with Quadratic Dehn Function

Unofficial Lean 4 formalization of Francis Wagner, *Torsion Subgroups of Groups with Quadratic Dehn Function*, arXiv:2010.05381.
Modules are added here as they are written; see `README.md` for the plan.
-/
