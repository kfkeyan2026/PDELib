module

/- Source: qinz1yang/differential-geometry at 7a48598d35109aa99d1cc678e2724c213cdf4ff3 (Apache-2.0).
   PDELib adjusts imports and proof terms for the pinned compiler. See inventory/sources.tsv. -/
public import PDELib.External.DifferentialGeometry.Analysis.Schauder.Cutoff.Product

@[expose] public section

noncomputable section

namespace PDELib.External.DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def cutoffValueSupConst
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ‖chi‖₊ * ‖u‖₊

omit [NormedSpace Real V] in
theorem norm_cutoffValue_le
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) :
    ‖cutoffValue chi u‖ ≤ cutoffValueSupConst chi u := by
  simpa only [cutoffValue, cutoffValueSupConst, NNReal.coe_mul,
    coe_nnNorm] using norm_smul_le chi u

def cutoffValueHolderConst
    (Kchi Ku : NNReal)
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ‖chi‖₊ * Ku + ‖u‖₊ * Kchi

omit [NormedSpace Real V] in
theorem cutoffValue_holderWith
    {alpha Kchi Ku : NNReal}
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F)
    (hchi : HolderWith Kchi alpha (chi : V → Real))
    (hu : HolderWith Ku alpha (u : V → F)) :
    HolderWith (cutoffValueHolderConst Kchi Ku chi u) alpha
      (cutoffValue chi u : V → F) := by
  intro x y
  change edist (((chi : V → Real) • (u : V → F)) x)
    (((chi : V → Real) • (u : V → F)) y) ≤
      ↑(‖chi‖₊ * Ku + ‖u‖₊ * Kchi) * edist x y ^ (alpha : Real)
  exact (holderWith_smul_of_norm_le hchi hu
    (fun z ↦ by simpa using chi.norm_coe_le_norm z)
    (fun z ↦ by simpa using u.norm_coe_le_norm z)) x y

end PDELib.External.DifferentialGeometry.Analysis.Schauder

end
