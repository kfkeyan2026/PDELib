module

/- Adapted from qinz1yang/differential-geometry, commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3.
   Source: DifferentialGeometry/Analysis/Schauder/Elliptic/ConstantCoefficient/Estimate.lean,
   the whole-space Laplacian estimate. Apache-2.0; see licenses/. -/
public import PDELib.External.DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.Frozen
public import PDELib.External.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatPotential.Estimate
public import PDELib.External.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatSemigroup.Schauder

@[expose] public section
noncomputable section
open Set
open scoped NNReal
open PDELib.External.DifferentialGeometry.Analysis.Schauder
open PDELib.External.DifferentialGeometry.Analysis.Parabolic.Euclidean

namespace PDELib.Elliptic.Schauder
variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def laplacianSchauderConst
    (alpha K B : NNReal) (u : BoundedContinuousFunction V F) : NNReal :=
  heatSupSchauderConst (V := V) 1 u +
    heatDuhamelConstSchauderConst (V := V) alpha K B 1

theorem laplacian_schauder_estimate
    {alpha K B : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (hbound : ‖coreLap d2u‖ ≤ B)
    (hholder : HolderWith K alpha (coreLap d2u)) :
    eContDiffHolderGaugeOn 2 alpha Set.univ (u : V → F) ≤
      laplacianSchauderConst (V := V) alpha K B u := by
  have hulip : LipschitzWith ‖du‖₊ (u : V → F) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := Real)
    · exact fun x ↦ (hu x).differentiableAt
    · intro x
      rw [(hu x).fderiv]
      exact_mod_cast du.norm_coe_le_norm x
  have huzero : HolderWith (2 * ‖u‖₊) 0 (u : V → F) := by
    apply holderWith_zero_of_norm_le
    exact u.norm_coe_le_norm
  have huhalf : HolderWith (max (2 * ‖u‖₊) ‖du‖₊) (1 / 2 : NNReal)
      (u : V → F) :=
    huzero.of_le_of_le hulip.holderWith (by positivity) (by norm_num)
  have hrep : (u : V → F) =
      (fun x ↦ heatSup 1 u x) - heatDuhamel 1 (fun _ ↦ coreLap d2u) := by
    funext x
    rw [Pi.sub_apply, heatDuhamel_const_eq_integral_heatSup]
    have hprim := heatSup_primitive (t := 1) one_pos u du d2u hu hdu huhalf x
    rw [hprim]
    abel
  have huC2 : ContDiff Real 2 (u : V → F) :=
    contDiff_two_of_hasFDerivAt u du d2u hu hdu
  have hheatC2 : ContDiff Real 2 (fun x : V ↦ heatSup 1 u x) :=
    heatSup_contDiff_two one_pos u
  have hduhEq : heatDuhamel 1 (fun _ ↦ coreLap d2u) =
      (fun x ↦ heatSup 1 u x) - (u : V → F) := by
    rw [hrep]
    abel
  have hduhC2 : ContDiff Real 2 (heatDuhamel 1 (fun _ ↦ coreLap d2u)) := by
    rw [hduhEq]
    exact hheatC2.sub huC2
  rw [hrep]
  refine (eContDiffHolderGaugeOn_sub_le 2 alpha Set.univ _ _
    (fun _ _ ↦ hheatC2.contDiffAt)
    (fun _ _ ↦ hduhC2.contDiffAt)).trans ?_
  have hheat := heatSup_schauder_estimate halpha1.le one_pos u
  have hduh := heatDuhamel_const_schauder_estimate
    halpha0 halpha1 (T := 1) (S := 2) one_pos (by norm_num)
    (coreLap d2u) hbound hholder
  exact (add_le_add hheat hduh).trans_eq (by
    simp only [laplacianSchauderConst, ENNReal.coe_add])

end PDELib.Elliptic.Schauder
