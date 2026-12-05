module
public import PDELibNextR3.Elliptic.BallGreenKernel
public import PDELibNextR3.Elliptic.BallGreenRegularPart
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Lebesgue integration of the unit-ball Green kernel

The Kelvin kernel is symmetric and integrable against compact interior loads.
The integral has zero boundary values and decomposes on an open neighborhood of
the whole closed ball into a Newton potential minus a smooth reflection term. -/
@[expose] public noncomputable section
open Set Metric MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.BallGreenRepresentation
open NewtonPotential BallGreenKernel BallGreenRegularPart
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Integration is in the source variable, with the Euclidean volume measure. -/
def potential (f : X → ℝ) (x : X) : ℝ := ∫ a, kernel a x * f a

theorem regular_eq_correction (x a : X) : regular x a = correction a x := by
  by_cases h : a = 0
  · subst a
    simpa [correction] using regular_zero x
  · simpa [correction,h] using regular_reflected h x

/-- Reciprocity holds pointwise, including the chosen value on the diagonal. -/
theorem kernel_symmetric (a x : X) : kernel a x = kernel x a := by
  have hsym : denominator (x,a) = denominator (a,x) := by
    simp only [denominator,norm_sub_rev x a,mul_comm]
  simp only [kernel,pole,← regular_eq_correction,regular,hsym,norm_sub_rev x a]

theorem boundary (f : X → ℝ) {x : X} (hx : ‖x‖=1) : potential f x=0 := by
  simp [potential,BallGreenKernel.boundary hx]

/-- Source-variable pole integration agrees exactly with the normalized
whole-space Newton potential. -/
theorem integral_pole (f : X → ℝ) (x : X) : (∫ a, pole a x * f a) = solution f x := by
  let F (a : X) := pole a x * f a
  change ∫ a, F a = _
  rw [← integral_sub_left_eq_self F volume x,solution_eq_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change coefficient d * ‖x-(x-y)‖ ^ (2-(d:ℝ)) * f (x-y) = _
  simp [coefficient,mul_assoc]

/-- The physically normalized kernel is genuinely integrable against a continuous
interior density, including when the observation point lies in its support. -/
theorem integrable_kernel (hd : 1 ≤ d) {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) {x : X} (hx : ‖x‖ ≤ 1) :
    Integrable (fun a => kernel a x * f a) := by
  have hp : Integrable (fun a => pole a x * f a) := by
    simpa only [pole,norm_sub_rev x] using DirichletGreen.integrable_pole_test hd x hf hc
  have hr : ContinuousOn (regular x) (tsupport f) := by
    intro a ha
    have hpos := denominator_pos hx (mem_ball_zero_iff.mp (hs ha))
    exact (((regular_smoothAt (n := 0) hpos).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hsF := (Function.support_mul_subset_right (regular x) f).trans (subset_tsupport f)
  have hi := (integrableOn_iff_integrable_of_support_subset hsF).mp
    ((hr.mul hf.continuousOn).integrableOn_compact (μ := volume) hc)
  convert hp.sub hi using 1
  funext a
  simp only [kernel,Pi.sub_apply,regular_eq_correction,sub_mul]

theorem potential_eq_ballIntegral {f : X → ℝ} (hs : tsupport f ⊆ ball 0 1) (x : X) :
    potential f x = ∫ a in ball (0:X) 1, kernel a x * f a := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  rw [image_eq_zero_of_notMem_tsupport (fun h => ha (hs h)),mul_zero]

/-- Nonnegative continuous loads give nonnegative potentials at every interior
observation point. The value assigned to the singular diagonal has measure zero. -/
theorem nonnegative (hd : 3 ≤ d) {f : X → ℝ} (hs : tsupport f ⊆ ball 0 1)
    (hf : ∀ x ∈ ball (0:X) 1, 0 ≤ f x) {x : X} (hx : ‖x‖ < 1) : 0 ≤ potential f x := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  rw [potential_eq_ballIntegral hs]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne x)] with a ha hne
  exact mul_nonneg (positive hd (mem_ball_zero_iff.mp ha) hx hne.symm).le (hf a ha)

/-- The same integral is a left inverse on compact C² tests. This uses kernel
symmetry, so no additional derivative of the test's Laplacian is required. -/
theorem recovers_compact_test (hd : 3 ≤ d) {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 1) {x : X} (hx : ‖x‖ < 1) :
    potential (fun a => -Laplacian.laplacian φ a) x = φ x := by
  calc
    _ = ∫ a, kernel x a * (-Laplacian.laplacian φ a) := by
      apply integral_congr_ae
      filter_upwards with a
      rw [kernel_symmetric a x]
    _ = _ := test_point_source hd hx hφ hc hs

def reflectionDensity (f : X → ℝ) (x a : X) : ℝ := regular x a * f a

def reflectionPotential (f : X → ℝ) (x : X) : ℝ :=
  ∫ a in tsupport f, reflectionDensity f x a

/-- A single open neighborhood of the closed ball supports both the joint C²
kernel-density integrand and the Newton-minus-reflection decomposition. -/
theorem decomposition (hd : 1 ≤ d) {f : X → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) :
    ∃ U : Set X, IsOpen U ∧ closedBall 0 1 ⊆ U ∧
      ContDiffOn ℝ 2 (reflectionDensity f).uncurry (U ×ˢ tsupport f) ∧
      ContDiffOn ℝ 2 (reflectionPotential f) U ∧
      EqOn (potential f) (solution f - reflectionPotential f) U := by
  let K := tsupport f
  have hK : IsCompact K := hc
  obtain ⟨U,hU,hcl,hpos⟩ := exists_neighborhood hK hs
  let F := reflectionDensity f
  have hF : ContDiffOn ℝ 2 F.uncurry (U ×ˢ K) := fun p hp =>
    ((regular_smoothAt (hpos p.1 hp.1 p.2 hp.2)).mul
      (hf.contDiffAt.comp p contDiffAt_snd)).contDiffWithinAt
  let H (x : X) := ∫ a in K, F x a
  have hH : ContDiffOn ℝ 2 H U :=
    hF.parametric_integral hU hK (Subset.rfl) hK.measure_ne_top
  have eqU (x) (hx : x ∈ U) : potential f x = solution f x - H x := by
    have hp : Integrable (fun a => pole a x * f a) := by
      simpa only [pole,norm_sub_rev x] using
        DirichletGreen.integrable_pole_test hd x hf.continuous hc
    have hi : IntegrableOn (F x) K := (hF.continuousOn.uncurry_left x hx).integrableOn_compact hK
    have hsF : Function.support (F x) ⊆ K :=
      (Function.support_mul_subset_right (regular x) f).trans (subset_tsupport f)
    have hr := (integrableOn_iff_integrable_of_support_subset hsF).mp hi
    have hH' : H x = ∫ a, F x a := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      exact Function.notMem_support.mp (fun hh => ha (hsF hh))
    calc
      _ = ∫ a, pole a x * f a - F x a := by
        apply integral_congr_ae
        filter_upwards with a
        simp only [kernel,F,reflectionDensity,regular_eq_correction,sub_mul]
      _ = _ := by rw [integral_sub hp hr,integral_pole,← hH']
  exact ⟨U,hU,hcl,hF,hH,fun _ h => eqU _ h⟩

theorem smooth_closedBall (hd : 1 ≤ d) {f : X → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) {x : X} (hx : x ∈ closedBall (0:X) 1) :
    ContDiffAt ℝ 2 (potential f) x := by
  obtain ⟨U,hU,hcl,_,hH,he⟩ := decomposition hd hf hc hs
  apply ((contDiff_solution hd hf hc).contDiffAt.sub (hH.contDiffAt (hU.mem_nhds (hcl hx)))).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds (hcl hx)] with y hy using he hy

end PDELib.Elliptic.BallGreenRepresentation
