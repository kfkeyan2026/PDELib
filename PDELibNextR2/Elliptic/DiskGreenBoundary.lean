module

public import PDELib.Elliptic.DiskGreen
public import PDELib.Elliptic.DiskDirichlet
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Sharp formulas for the disk Green function near the boundary

For the positive Dirichlet kernel of `-Δ`, the outward derivative is negative.
The negative normalized harmonic correction is the positive Robin function.
显式计算圆盘 Green 核的边界衰减、外法向导数及 Robin 函数。 -/

@[expose] public noncomputable section
open Complex Metric Real Set Filter
open scoped Topology ComplexConjugate

namespace PDELib.Elliptic.DiskGreen

/-- The reflected-pole squared distance differs by the product of the two disk factors. -/
theorem reflected_distance_difference (w z : ℂ) :
    ‖1 - conj w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

private theorem no_reflected_pole {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj w * z ≠ 0 := by
  intro he
  have ht := congrArg norm (sub_eq_zero.mp he)
  simp only [norm_one, norm_mul, Complex.norm_conj] at ht
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg w)]

private theorem kernel_log_of_nonzero {w z : ℂ} (h : 1 - conj w * z ≠ 0) (h' : z ≠ w) :
    4 * Real.pi * kernel w z = Real.log
      (1 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2) := by
  have hd := (norm_pos_iff.mpr (sub_ne_zero.mpr h')).ne'
  have ha := (norm_pos_iff.mpr h).ne'
  have eq : ‖1 - conj w * z‖ ^ 2 / ‖z - w‖ ^ 2 =
      1 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := by
    field_simp
    linarith [reflected_distance_difference w z]
  rw [← eq, Real.log_div (pow_ne_zero _ ha) (pow_ne_zero _ hd), Real.log_pow, Real.log_pow]
  unfold kernel regularPart
  push_cast
  field_simp
  ring

/-- Exact expression up to and including the boundary, away from the pole. -/
theorem kernel_log_boundary_ratio {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ w) :
    4 * Real.pi * kernel w z = Real.log
      (1 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2) :=
  kernel_log_of_nonzero (no_reflected_pole hw hz) hne

/-- Two-sided rational estimates with matching first-order coefficient at the boundary. -/
theorem kernel_boundary_ratio_bounds {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ w) :
    let t := (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2
    2 * t / (t + 2) ≤ 4 * Real.pi * kernel w z ∧ 4 * Real.pi * kernel w z ≤ t := by
  dsimp only
  rw [kernel_log_boundary_ratio hw hz hne]
  generalize ht : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 = t
  have ht0 : 0 ≤ t := by
    rw [← ht]
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg z])
      (by nlinarith [norm_nonneg w])) (sq_nonneg _)
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
  exact ⟨Real.le_log_one_add_of_nonneg ht0, by linarith⟩

/-- Two-sided logarithmic estimates in terms of the actual distances `1 - ‖x‖`
to the unit circle and the separation of the two points. -/
theorem kernel_boundary_distance_bounds {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ w) :
    let b := (1 - ‖w‖) * (1 - ‖z‖) / ‖z - w‖ ^ 2
    Real.log (1+b) ≤ 4 * Real.pi * kernel w z ∧
      4 * Real.pi * kernel w z ≤ Real.log (1 + 4*b) := by
  let b := (1 - ‖w‖) * (1 - ‖z‖) / ‖z - w‖ ^ 2
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hz)) (sq_nonneg _)
  have he : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 =
      ((1+‖w‖)*(1+‖z‖))*b := by dsimp [b]; ring
  change Real.log (1+b) ≤ _ ∧ _ ≤ Real.log (1+4*b)
  rw [kernel_log_boundary_ratio hw hz hne, he]
  have hL : 1 ≤ (1+‖w‖)*(1+‖z‖) := by
    nlinarith [norm_nonneg z, norm_nonneg w, mul_nonneg (norm_nonneg w) (norm_nonneg z)]
  have hU : (1+‖w‖)*(1+‖z‖) ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg w)]
  constructor
  · apply Real.log_le_log (by linarith)
    linarith [mul_le_mul_of_nonneg_right hL hb]
  · apply Real.log_le_log (by nlinarith [mul_nonneg (show 0 ≤ (1+‖w‖)*(1+‖z‖) by linarith) hb])
    linarith [mul_le_mul_of_nonneg_right hU hb]

/-- The sign convention makes the Robin function positive away from the center. -/
def robin (w : ℂ) : ℝ := -(regularPart w w) / (2 * Real.pi)

theorem robin_eq {w : ℂ} (hw : ‖w‖ < 1) :
    robin w = -Real.log (1 - ‖w‖ ^ 2) / (2 * Real.pi) := by
  have h : 1 - conj w * w = (((1 - ‖w‖^2 : ℝ)) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp only [robin, regularPart, h, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by nlinarith [norm_nonneg w])]

theorem robin_pos {w : ℂ} (hw : ‖w‖ < 1) (hne : w ≠ 0) : 0 < robin w := by
  rw [robin_eq hw]
  apply div_pos _ (by positivity)
  exact neg_pos.mpr (Real.log_neg (by nlinarith [norm_nonneg w])
    (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]))

@[simp] theorem robin_zero : robin 0 = 0 := by norm_num [robin, regularPart]

/-- Removing the logarithmic pole recovers the negative of the Robin function. -/
theorem tendsto_renormalized_kernel {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (fun z : ℂ ↦ kernel w z + Real.log ‖z-w‖ / (2*Real.pi))
      (𝓝[≠] w) (𝓝 (-robin w)) := by
  have he (z : ℂ) : kernel w z + Real.log ‖z-w‖ / (2*Real.pi) =
      regularPart w z / (2*Real.pi) := by unfold kernel; ring
  simp_rw [he]
  have hc := ((harmonic_regularPart (z := w) hw hw.le).1.continuousAt.div_const (2*Real.pi)).tendsto
  rw [show -robin w = regularPart w w / (2 * Real.pi) by unfold robin; ring]
  exact hc.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))

/-- The positive Robin function diverges along every interior approach to the boundary. -/
theorem robin_tendsto_boundary {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto robin (𝓝[ball (0 : ℂ) 1] ζ) atTop := by
  have hdef (w : ℂ) (h : w ∈ ball (0 : ℂ) 1) : ‖w‖ < 1 := by
    simpa [mem_ball, dist_eq_norm] using h
  have hp : Tendsto (fun w : ℂ ↦ 1 - ‖w‖^2) (𝓝[ball (0:ℂ) 1] ζ) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun w : ℂ ↦ 1-‖w‖^2) := by fun_prop
      simpa only [hζ, one_pow, sub_self] using
        (hc.continuousAt (x := ζ)).tendsto.mono_left (nhdsWithin_le_nhds (s := ball (0:ℂ) 1))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact show 0 < 1 - ‖w‖^2 from by nlinarith [hdef w hw, norm_nonneg w]
  have ht := (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hp)).atTop_div_const
    (show 0 < 2*Real.pi by positivity)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (robin_eq (hdef w hw)).symm

/-- The full radial derivative at a boundary point; the Green formula extends
smoothly across that point when the pole is in the open disk. -/
theorem kernel_radial_hasDerivAt {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) :
    HasDerivAt (fun r : ℝ ↦ kernel w ((r : ℂ) * ζ))
      (-((1 - ‖w‖ ^ 2) / (2 * Real.pi * ‖ζ - w‖ ^ 2))) 1 := by
  let a (r : ℝ) := (1-r^2)*(1-‖w‖^2)
  let d (r : ℝ) := ‖(r : ℂ)*ζ-w‖^2
  have hζw : ζ ≠ w := by rintro rfl; linarith
  have hd1 : d 1 = ‖ζ-w‖^2 := by simp [d]
  have hd : d 1 ≠ 0 := by
    rw [hd1]
    exact pow_ne_zero _ (norm_pos_iff.mpr (sub_ne_zero.mpr hζw)).ne'
  have hdiff : DifferentiableAt ℝ d 1 := by
    dsimp only [d]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    fun_prop
  have ha : HasDerivAt a (-2*(1-‖w‖^2)) 1 := by
    dsimp only [a]
    convert (((hasDerivAt_id (1:ℝ)).pow 2).const_sub (1:ℝ)).mul_const (1-‖w‖^2) using 1 <;> norm_num
  have hlog := (((ha.div hdiff.hasDerivAt hd).const_add (1:ℝ)).log
    (by simp [a])).div_const (4*Real.pi)
  have hstar : HasDerivAt (fun r ↦ Real.log (1 + a r / d r) / (4*Real.pi))
      (-((1 - ‖w‖^2) / (2*Real.pi*‖ζ-w‖^2))) 1 := by
    convert hlog using 1
    simp [Pi.div_apply, a]
    rw [← hd1]
    field_simp
    ring
  apply hstar.congr_of_eventuallyEq
  have hr : ContinuousAt (fun r : ℝ ↦ 1 - conj w * ((r:ℂ)*ζ)) 1 := by fun_prop
  have hs : ContinuousAt (fun r : ℝ ↦ (r:ℂ)*ζ) 1 := by fun_prop
  filter_upwards [hr.eventually_ne (by simpa using no_reflected_pole (z := ζ) hw hζ.le),
    hs.eventually_ne (by simpa using hζw)] with r hr' hs'
  have hi := kernel_log_of_nonzero (w := w) (z := (r:ℂ)*ζ) hr' hs'
  rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hi
  apply (eq_div_iff (by positivity : (4*Real.pi:ℝ) ≠ 0)).2
  rw [mul_comm]
  exact hi

/-- Normalized boundary density for harmonic measure in unit-circle arc length. -/
theorem neg_radial_deriv_eq_poissonKernel {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) :
    -deriv (fun r : ℝ ↦ kernel w ((r:ℂ)*ζ)) 1 = poissonKernel 0 w ζ / (2*Real.pi) := by
  rw [(kernel_radial_hasDerivAt hw hζ).deriv, poissonKernel_def]
  simp only [neg_neg, sub_zero, hζ, one_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Green's boundary density reproduces the library's disk Dirichlet solution.
The factor `2π` converts normalized `circleAverage` to unit-circle arc length. -/
theorem dirichlet_solution_eq_normal_derivative {w : ℂ} (hw : ‖w‖ < 1) (g : ℂ → ℝ) :
    DiskDirichlet.solution g w = circleAverage (fun ζ : ℂ ↦
      (2*Real.pi) * (-deriv (fun r : ℝ ↦ kernel w ((r:ℂ)*ζ)) 1) * g ζ) 0 1 := by
  have hi : w ∈ ball (0:ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
  rw [DiskDirichlet.solution, ite_eq_left hi]
  apply circleAverage_congr_sphere
  intro ζ hζ
  have hu : ‖ζ‖ = 1 := by simpa using mem_sphere.mp hζ
  change poissonKernel 0 w ζ * g ζ =
    (2*Real.pi) * (-deriv (fun r : ℝ ↦ kernel w ((r:ℂ)*ζ)) 1) * g ζ
  rw [neg_radial_deriv_eq_poissonKernel hw hu]
  field_simp

end PDELib.Elliptic.DiskGreen
