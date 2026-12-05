module

public import Mathlib.Tactic
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # The scalar Dirichlet Green kernel of the unit disk

The harmonic image term cancels the logarithmic pole term on the unit circle.
Real logarithms in Lean have a totalized value at zero; the positivity and pole
statements below use the punctured disk. 
在单位圆盘上构造 Green 函数并证明对称性、正性与离极点调和性。
-/

@[expose] public noncomputable section
open Complex InnerProductSpace Metric Set Filter
open scoped Topology ComplexConjugate

namespace PDELib.Elliptic.DiskGreen

/-- The regular harmonic part, before division by `2π`. -/
def regularPart (w z : ℂ) : ℝ := Real.log ‖1 - conj w * z‖

/-- The positive Dirichlet kernel for `-Δ` on the disk, with pole `w`. -/
def kernel (w z : ℂ) : ℝ := (regularPart w z - Real.log ‖z-w‖) / (2*Real.pi)

private theorem norm_identity (z w : ℂ) :
    ‖1 - conj w * z‖^2 - ‖z-w‖^2 = (1-‖z‖^2)*(1-‖w‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

private theorem regular_nonzero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj w * z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_one, norm_mul, Complex.norm_conj] at he
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg w)]

theorem harmonic_regularPart {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    HarmonicAt (regularPart w) z :=
  (show AnalyticAt ℂ (fun y : ℂ => 1 - conj w*y) z by fun_prop).harmonicAt_log_norm
    (regular_nonzero hw hz)

theorem kernel_symmetric (w z : ℂ) : kernel w z = kernel z w := by
  have he : 1 - conj z * w = conj (1-conj w*z) := by simp [mul_comm]
  simp only [kernel, regularPart, he, Complex.norm_conj, norm_sub_rev z w]

theorem kernel_boundary {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) : kernel w z = 0 := by
  have hi := norm_identity z w
  rw [hz] at hi
  have he : ‖1-conj w*z‖ = ‖z-w‖ := by nlinarith [norm_nonneg (1-conj w*z),norm_nonneg (z-w)]
  simp [kernel, regularPart, he]

theorem kernel_positive {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    0 < kernel w z := by
  have hs (x : ℂ) (h : ‖x‖ < 1) : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have hi := norm_identity z w
  have hl : ‖z-w‖ < ‖1-conj w*z‖ := by
    nlinarith [mul_pos (hs z hz) (hs w hw), norm_nonneg (1-conj w*z), norm_nonneg (z-w)]
  exact div_pos (sub_pos.mpr (Real.strictMonoOn_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    ((norm_nonneg _).trans_lt hl) hl)) (by positivity)

/-- The kernel is classically harmonic away from its pole. -/
theorem harmonic_kernel {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ w) :
    HarmonicAt (kernel w) z := by
  have hlog := (show AnalyticAt ℂ (fun x : ℂ => x-w) z by fun_prop).harmonicAt_log_norm
    (sub_ne_zero.mpr hne)
  have h := ((harmonic_regularPart hw hz).sub hlog).const_smul (c := (2*Real.pi)⁻¹)
  convert h using 1
  funext x
  simp [kernel, div_eq_inv_mul]

/-- The logarithmic singularity is exact, including its coefficient. -/
theorem regularPart_eq (w z : ℂ) :
    (2*Real.pi) * kernel w z + Real.log ‖z-w‖ = regularPart w z := by
  unfold kernel
  field_simp
  ring

theorem kernel_tendsto_pole {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (kernel w) (𝓝[≠] w) atTop := by
  have hdist : Tendsto (fun z : ℂ => ‖z-w‖) (𝓝[≠] w) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hd : Continuous (fun x : ℂ => ‖x-w‖) := by fun_prop
      simpa using (hd.continuousAt (x := w)).tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hs := (harmonic_regularPart (z := w) hw hw.le).1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {w}ᶜ))
  have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdist)
  change Tendsto (fun z => (regularPart w z - Real.log ‖z-w‖)/(2*Real.pi)) _ _
  simpa only [sub_eq_add_neg, Function.comp_apply] using
    (hs.add_atTop hlog).atTop_div_const (show 0 < 2*Real.pi by positivity)

end PDELib.Elliptic.DiskGreen
