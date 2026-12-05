import PDELibNextR26.Bubble.JacobiAlternative
import PDELibNextR7.Bubble.ProjectionExamples

/-!
# A genuinely resonant Dirichlet Jacobi problem on the unit disk

Original private PDELib R27 proofs by OpenAI Codex /resonant_disk_r27.
The rational dilation mode of the planar Liouville bubble is proved to solve
its actual classical and weak PDE, with genuine zero boundary trace and a
nonzero value at the centre. Thus resonance is a conclusion, not an input.
The domain is the actual unit disk with exterior-disk Perron barriers.
We reuse the inherited coordinate-independent complex Laplacian, actual weak
Poisson uniqueness, and DifferentialGeometry integration by parts; all original
Mathlib, PDELib and DifferentialGeometry notices remain in force. Personal
research use only; no publication or external transmission. This fixed-scale
example does not assert a concentrating family or a scale-uniform inverse.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR27.ResonantDisk
open PDELibNextR7.MovingProjection
open PDELibNextR26.JacobiOperator

set_option maxHeartbeats 1500000

/-- The actual unit disk, with exterior disk barriers at every boundary point. -/
def domain : Domain := Domain.ofExteriorDisks (ball (0 : ℂ) 1) isOpen_ball
  (by rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]; exact isCompact_closedBall _ _) (by
    intro p hp
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hp
    have hn : ‖p‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hp
    refine ⟨(2 : ℝ) • p,1,by norm_num,?_,?_⟩
    · apply ball_disjoint_ball
      norm_num [dist_zero_right,hn]
    · rw [show p-(2 : ℝ) • p = -p by module,norm_neg,hn])

@[simp] theorem domain_region : domain.region = ball (0 : ℂ) 1 := rfl

/-- The normalized dilation field, smooth through the centre. -/
def mode (z : ℂ) : ℝ := (1-‖z‖^2)/(1+‖z‖^2)

/-- The actual fixed Liouville Jacobi potential. -/
def potential (z : ℂ) : ℝ := 8/(1+‖z‖^2)^2

@[simp] theorem mode_zero : mode 0 = 1 := by norm_num [mode]

@[simp] theorem potential_zero : potential 0 = 8 := by norm_num [potential]

theorem mode_smooth : ContDiff ℝ 2 mode := by
  unfold mode
  exact (contDiff_const.sub (contDiff_id.norm_sq ℝ)).div
    (contDiff_const.add (contDiff_id.norm_sq ℝ)) (fun z => by positivity)

theorem potential_continuous : Continuous potential := by
  unfold potential
  exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
    (fun z => by change (1+‖z‖^2)^2≠0; positivity)

def modeGradient (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-4*z.re/(1+‖z‖^2)^2) • Complex.reCLM +
  (-4*z.im/(1+‖z‖^2)^2) • Complex.imCLM

private theorem sq_norm_cartesian (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two]

theorem mode_fderiv (z : ℂ) : HasFDerivAt mode (modeGradient z) z := by
  have hr := Complex.reCLM.hasFDerivAt (x:=z)
  have hi := Complex.imCLM.hasFDerivAt (x:=z)
  have hQ := (hr.pow 2).add (hi.pow 2)
  have hn : (1 : ℝ)+(z.re^2+z.im^2)≠0 := by positivity
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt z (hQ.const_add 1)
  have h := (hQ.const_sub 1).mul hInv
  convert h using 1
  · funext w
    simp only [mode,sq_norm_cartesian,Complex.reCLM_apply,Complex.imCLM_apply,Pi.add_apply,Pi.mul_apply,Function.comp_apply,div_eq_mul_inv]
  · ext w
    simp [modeGradient,sq_norm_cartesian]
    field_simp
    ring

/-- The genuine classical Jacobi equation, also at the centre. -/
theorem mode_equation (z : ℂ) :
    -Laplacian.laplacian mode z = potential z * mode z := by
  have hr := Complex.reCLM.hasFDerivAt (x:=z)
  have hi := Complex.imCLM.hasFDerivAt (x:=z)
  have hQ := ((hr.pow 2).add (hi.pow 2)).const_add 1
  have hn : ((1 : ℝ)+(z.re^2+z.im^2))^2≠0 := by positivity
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt z (hQ.pow 2)
  have hX := ((hr.const_mul (-4)).mul hInv).smul_const Complex.reCLM
  have hY := ((hi.const_mul (-4)).mul hInv).smul_const Complex.imCLM
  have H := hX.add hY
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,Complex.reCLM_apply,
    Complex.imCLM_apply,← sq_norm_cartesian,← div_eq_mul_inv] at H
  change HasFDerivAt (𝕜:=ℝ) modeGradient _ z at H
  have hf : fderiv ℝ mode=modeGradient := funext fun w => (mode_fderiv w).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hf]
  rw [H.fderiv]
  simp [mode,potential,sq_norm_cartesian]
  field_simp
  ring

theorem mode_boundary {z : ℂ} (hz : z∈frontier domain.region) : mode z=0 := by
  rw [domain_region,frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ)≠0)] at hz
  have hn : ‖z‖=1 := by simpa only [mem_sphere,dist_zero_right] using hz
  norm_num [mode,hn]

def closedMode : C(closure domain.region,ℝ) :=
  ⟨fun z => mode z,mode_smooth.continuous.comp continuous_subtype_val⟩

def closedPotential : C(closure domain.region,ℝ) :=
  ⟨fun z => potential z,potential_continuous.comp continuous_subtype_val⟩

@[simp] theorem closedMode_apply (z : closure domain.region) : closedMode z=mode z := rfl
@[simp] theorem closedPotential_apply (z : closure domain.region) :
    closedPotential z=potential z := rfl

/-- Full physical weak Poisson identity for the actual smooth resonant mode. -/
theorem mode_isSolution : PDELibNextR25.DomainPoissonWellPosed.IsSolution domain
    (0+closedPotential*closedMode) mode := by
  refine ⟨mode_smooth.continuous.continuousOn,fun _ hz => mode_boundary hz,?_⟩
  intro φ hφ hc hs
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    (hφ.of_le (by simp) : ContDiff ℝ 2 φ) hc (fun x _ => mode_smooth.contDiffAt (x:=x))
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero]
  calc
    _ = ∫x : ℂ,φ x*Laplacian.laplacian mode x := by
      simpa only [smul_eq_mul,mul_comm] using hp.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : φ x=0
      · simp [hx]
      · have hxc : x∈closure domain.region := subset_closure (hs (subset_tsupport φ hx))
        have he : PDELibNextR25.DomainPoissonData.source domain
            (0+closedPotential*closedMode) x=potential x*mode x := by
          rw [show x=(⟨x,hxc⟩ : closure domain.region).val from rfl,
            PDELibNextR25.DomainPoissonData.source_apply]
          simp only [zero_add,ContinuousMap.mul_apply,closedPotential_apply,closedMode_apply]
        rw [he]
        have H := mode_equation x
        rw [neg_eq_iff_eq_neg.mp H]
        ring

/-- Actual resonance of the original weak Dirichlet equation, with no assumed kernel. -/
theorem isJacobiSolution : IsJacobiSolution domain closedPotential 0 closedMode := by
  apply poisson_candidate_congr domain (0+closedPotential*closedMode) mode_isSolution
  intro x hx
  exact PDELibNextR25.DomainContinuousExtension.extend_apply domain closedMode ⟨x,hx⟩

theorem closedMode_ne_zero : closedMode≠0 := by
  intro h
  have hz : (0 : ℂ)∈closure domain.region :=
    subset_closure (by simp only [domain_region,mem_ball,dist_self]; norm_num)
  have H := congrArg (fun f : C(closure domain.region,ℝ) => f ⟨0,hz⟩) h
  change mode 0=0 at H
  norm_num at H

/-- A concrete nonzero element of the actual original-domain Jacobi kernel. -/
theorem nonzero_kernel : closedMode∈(jacobi domain closedPotential).ker ∧ closedMode≠0 :=
  ⟨(mem_kernel_iff domain closedPotential closedMode).mpr isJacobiSolution,closedMode_ne_zero⟩

/-- The resonant homogeneous mode is strictly positive in the actual disk. -/
theorem mode_pos {z : ℂ} (hz : z∈domain.region) : 0<mode z := by
  have hn : ‖z‖<1 := mem_ball_zero_iff.mp hz
  have hn0 := norm_nonneg z
  unfold mode
  apply div_pos _ (by positivity)
  nlinarith

theorem potential_pos (z : ℂ) : 0<potential z := by
  unfold potential
  positivity

/-- Both zero and the nonzero positive mode solve this same physical problem. -/
theorem two_distinct_homogeneous_solutions :
    IsJacobiSolution domain closedPotential 0 0 ∧
    IsJacobiSolution domain closedPotential 0 closedMode ∧ closedMode≠0 := by
  exact ⟨(mem_kernel_iff domain closedPotential 0).mp (Submodule.zero_mem _),
    isJacobiSolution,closedMode_ne_zero⟩

theorem not_nonresonant : ¬PDELibNextR26.JacobiAlternative.Nonresonant domain closedPotential := by
  intro h
  exact closedMode_ne_zero (h closedMode isJacobiSolution)

end PDELibNextR27.ResonantDisk
