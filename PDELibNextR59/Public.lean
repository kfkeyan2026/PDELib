import PDELibNextR58
import PDELibNextR59.Benchmark.WeightedInterval
import PDELibNextR59.Bubble.RobinReciprocity
import PDELibNextR59.Bubble.DiskRobinSelection
import PDELibNextR59.Bubble.PhysicalRobinRows
import PDELibNextR59.Measure.DiskMass
import PDELibNextR59.Bubble.TranslatedDisk
import PDELibNextR59.Coupled.Synchronization
import PDELibNextR59.Coupled.LoadMultiplicity
import PDELibNextR59.Coupled.DiskBranch
import PDELibNextR59.Coupled.TransverseBarrier
import PDELibNextR59.Measure.SelectedMeasure
import PDELibNextR59.Measure.CoupledMass
import PDELibNextR59.Planar.LogPoleFlux
import CenteredGreenDisk
import PlanarPowerStress
import HarmonicEnergyWeights
import DiskEnergyFlux
import PDELibNextR59.Planar.PohozaevMass
import PDELibNextR59.Planar.BoundaryTrace
import PDELibNextR59.Planar.TranslationFlux
import PDELibNextR59.Planar.GreenMass
import PDELibNextR59.Planar.TranslationPDE
import PDELibNextR59.Planar.RobinDerivative
import PDELibNextR59.Planar.CartesianJet
import Prop28SourceLocalization
import AtomicPowerSource

/-!
# Public R59 entry point

This entry imports the existing public R58 target and the R59 production and
restored research modules whose project-source closure is present in this
public edition. The unmodified full historical entry is PDELibNextR59.lean.
Excluded imports and their missing dependencies are recorded in
inventory/r59-module-status.tsv. No theorem or hypothesis is changed here.
Original PDELib release integration, 2026-12-05; project LICENSE applies.
-/
