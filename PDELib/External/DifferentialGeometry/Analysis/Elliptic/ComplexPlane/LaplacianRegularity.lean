module

/-
Derived from qinz1yang/differential-geometry at fd2f07fba4c6c102ba626c59153ad98da8f0d442.
Original module: DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LaplacianRegularity.
Apache-2.0; see licenses/DifferentialGeometry-LICENSE.
Required dependency of the selected flat-boundary regularity theorems.
Public source hashes and credits: inventory/sources.tsv.
-/

public import PDELib.External.DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 3000000



noncomputable section

open InnerProductSpace Laplacian
open scoped ContDiff

namespace PDELib.External.DifferentialGeometry.Analysis




theorem continuous_laplacian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) : Continuous (laplacian f) := by
  exact continuous_iff_continuousAt.mpr (fun _ => hf.contDiffAt.continuousAt_laplacian)

end PDELib.External.DifferentialGeometry.Analysis
