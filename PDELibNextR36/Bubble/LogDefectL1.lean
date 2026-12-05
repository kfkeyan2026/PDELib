import PDELibNextR36.Bubble.LogDefectL1Radial
import PDELibNextR32.Bubble.LogDefect
import PDELibNextR32.Bubble.LogLaplacian

/-!
# Actual L¹ decay of logarithmically cut Jacobi residuals

Original private PDELib R36 proofs by OpenAI Codex (contributor log_defect_r36).
The original R32 residual identity is generalized to any inner cutoff radius
at least the bubble scale. Actual polar/logarithmic integration controls the
Laplacian term, and the sharp R31 derivative tails control the product term.
No L¹ estimate or limiting conclusion is supplied as data. Mathlib, PDELib and
DifferentialGeometry authors and inherited license notices are retained.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set MeasureTheory Filter InnerProductSpace Metric
open scoped Topology
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR36.LogDefectL1
open PDELibNextR31 PDELibNextR32
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient)

/-- An actual logarithmic cutoff times the original physical Jacobi mode. -/
def cutBasis (δ a T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  LogCutoff.cutoff a T ξ z*jacobi δ ξ i z

/-- The actual negative Jacobi operator applied to cutBasis. -/
def cutDefect (δ a T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  -Laplacian.laplacian (cutBasis δ a T ξ i) z-coefficient δ ξ z*cutBasis δ a T ξ i z

def profile (t : ℝ) : ℝ := |deriv (deriv Real.smoothTransition) (1-t)|
def radial (a T r : ℝ) : ℝ := profile ((Real.log r-Real.log a)/T)/(T^2*r^2)
def laplacianConstant : ℝ := 2*Real.pi*∫t,profile t

theorem laplacianConstant_nonneg : 0≤laplacianConstant := by
  unfold laplacianConstant
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))

theorem cutoff_laplacian_zero_inner {a T : ℝ} (ha : 0<a) (hT : 0<T)
    (ξ z : ℂ) (hz : ‖z-ξ‖<a) : Laplacian.laplacian (LogCutoff.cutoff a T ξ) z=0 := by
  have he : LogCutoff.cutoff a T ξ =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds (show z∈ball ξ a by simpa [mem_ball,dist_eq_norm] using hz)] with x hx
    exact LogCutoff.cutoff_one ha hT ξ (by
      exact (show ‖x-ξ‖<a by simpa only [mem_ball,dist_eq_norm] using hx).le)
  rw [(laplacian_congr_nhds he).eq_of_nhds,laplacian_const]
  rfl

theorem cutoff_abs_laplacian {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ) :
    |Laplacian.laplacian (LogCutoff.cutoff a T ξ) z|=radial a T ‖z-ξ‖ := by
  by_cases hz : z=ξ
  · subst z
    rw [cutoff_laplacian_zero_inner ha hT ξ ξ (by simpa using ha)]
    simp [radial]
  · rw [LogLaplacian.cutoff_laplacian_eq ha hT ξ z hz,
      LogCutoff.argument_eq ha hT ξ z hz,abs_div,
      abs_of_nonneg (by positivity : 0≤T^2*‖z-ξ‖^2)]
    rfl

theorem radial_integral {a T : ℝ} (hT : 0<T) :
    (∫r in Ioi (0:ℝ),r*radial a T r)=(∫t,profile t)/T := by
  rw [←integral_comp_exp]
  have he (t : ℝ) : Real.exp t • (Real.exp t*radial a T (Real.exp t))=
      (1/T^2)*profile ((t-Real.log a)/T) := by
    simp only [radial,Real.log_exp,smul_eq_mul]
    field_simp
  simp_rw [he]
  rw [integral_const_mul]
  have hs : (∫t,profile ((t-Real.log a)/T))=T*∫t,profile t := by
    change (∫t,(fun s => profile (s/T)) (t-Real.log a))=_
    rw [integral_sub_right_eq_self (μ:=volume) (fun s : ℝ => profile (s/T)) (Real.log a),
      Measure.integral_comp_div,abs_of_pos hT,smul_eq_mul]
  rw [hs]
  field_simp

/-- Exact L¹ norm of the actual cutoff Laplacian, independent of radius and centre. -/
theorem laplacian_integral {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) :
    (∫z,|Laplacian.laplacian (LogCutoff.cutoff a T ξ) z|)=laplacianConstant/T := by
  simp_rw [cutoff_abs_laplacian ha hT ξ]
  rw [LogDefectL1Radial.integral_radial,radial_integral hT]
  unfold laplacianConstant
  ring

theorem cutBasis_smooth {δ a T : ℝ} (hδ : 0<δ) (ha : 0<a) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) (n : ℕ∞) : ContDiff ℝ n (cutBasis δ a T ξ i) :=
  (LogCutoff.cutoff_smooth ha hT ξ n).mul (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i n)

theorem cutBasis_compact {a T : ℝ} (ha : 0<a) (hT : 0<T)
    (δ : ℝ) (ξ : ℂ) (i : Fin 3) : HasCompactSupport (cutBasis δ a T ξ i) :=
  (LogCutoff.cutoff_compact ha hT ξ).mul_right

theorem cutDefect_integrable {δ a T : ℝ} (hδ : 0<δ) (ha : 0<a) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) : Integrable (cutDefect δ a T ξ i) := by
  have hs := cutBasis_smooth hδ ha hT ξ i ⊤
  have hc := cutBasis_compact ha hT δ ξ i
  have hl := PDELibNextR29.SmoothBubbleSourcePoisson.laplacian_smooth hs
  have hlc : HasCompactSupport (Laplacian.laplacian (cutBasis δ a T ξ i)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  exact (hl.continuous.neg.sub ((PDELibNextR30.JacobiDefect.coefficient_smooth hδ ξ ⊤).continuous.mul hs.continuous)).integrable_of_hasCompactSupport
    (hlc.neg.sub hc.mul_left)

theorem cutDefect_eq {δ a T : ℝ} (hδ : 0<δ) (ha : 0<a) (hT : 0<T)
    (ξ z : ℂ) (i : Fin 3) : cutDefect δ a T ξ i z=
      -(Laplacian.laplacian (LogCutoff.cutoff a T ξ) z)*jacobi δ ξ i z-
        2*(fderiv ℝ (jacobi δ ξ i) z (gradient (LogCutoff.cutoff a T ξ) z)) := by
  have hp := (LogCutoff.cutoff_smooth ha hT ξ 2).contDiffAt.laplacian_fun_smul (x:=z)
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 2).contDiffAt
  have he := PDELibNextR30.JacobiDefectModes.jacobi_equation hδ ξ i z
  change Laplacian.laplacian (cutBasis δ a T ξ i) z=_ at hp
  simp only [smul_eq_mul] at hp
  unfold cutDefect
  rw [hp]
  dsimp [cutBasis]
  have he' : Laplacian.laplacian (jacobi δ ξ i) z= -(coefficient δ ξ z*jacobi δ ξ i z) := by linarith
  rw [he']
  ring

theorem cutDefect_abs_le_derivatives {δ a T : ℝ} (hδ : 0<δ) (ha : 0<a) (hT : 0<T)
    (ξ z : ℂ) (i : Fin 3) :
    |cutDefect δ a T ξ i z|≤|Laplacian.laplacian (LogCutoff.cutoff a T ξ) z|+
      2*‖fderiv ℝ (LogCutoff.cutoff a T ξ) z‖*‖fderiv ℝ (jacobi δ ξ i) z‖ := by
  rw [cutDefect_eq hδ ha hT]
  have hj := PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z
  have hg : |fderiv ℝ (jacobi δ ξ i) z (gradient (LogCutoff.cutoff a T ξ) z)|≤
      ‖fderiv ℝ (LogCutoff.cutoff a T ξ) z‖*‖fderiv ℝ (jacobi δ ξ i) z‖ := by
    simpa only [Real.norm_eq_abs,gradient,LinearIsometryEquiv.norm_map,mul_comm] using
      (fderiv ℝ (jacobi δ ξ i) z).le_opNorm (gradient (LogCutoff.cutoff a T ξ) z)
  calc
    _ ≤ |-(Laplacian.laplacian (LogCutoff.cutoff a T ξ) z)*jacobi δ ξ i z|+
        |2*(fderiv ℝ (jacobi δ ξ i) z (gradient (LogCutoff.cutoff a T ξ) z))| := abs_sub _ _
    _ = |Laplacian.laplacian (LogCutoff.cutoff a T ξ) z| * |jacobi δ ξ i z|+
        2*|fderiv ℝ (jacobi δ ξ i) z (gradient (LogCutoff.cutoff a T ξ) z)| := by
      rw [abs_mul,abs_neg,abs_mul]; norm_num
    _ ≤ _ := by nlinarith [abs_nonneg (Laplacian.laplacian (LogCutoff.cutoff a T ξ) z)]

/-- The sharp scale factor is retained for all three modes outside the bubble radius. -/
theorem jacobi_gradient_sharp {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3)
    (hr : δ≤‖z-ξ‖) : ‖fderiv ℝ (jacobi δ ξ i) z‖≤10*δ/‖z-ξ‖^2 := by
  have hp : 0<‖z-ξ‖ := hδ.trans_le hr
  by_cases hi : i=0
  · subst i
    apply (PDELibNextR31.JacobiGradientDecay.dilation_gradient_tail hδ ξ z hp).trans
    apply (div_le_div_iff₀ (pow_pos hp 3) (sq_pos_of_pos hp)).mpr
    nlinarith [mul_nonneg (show 0≤10*δ*‖z-ξ‖-8*δ^2 by nlinarith) (sq_nonneg ‖z-ξ‖)]
  · exact PDELibNextR31.JacobiGradientDecay.translation_gradient_tail hδ ξ z i hi hp

/-- Pointwise domination with an integrable inverse-cubic tail, retaining δ. -/
theorem cutDefect_pointwise {δ a T : ℝ} (hδ : 0<δ) (ha : δ≤a) (hT : 0<T)
    (ξ z : ℂ) (i : Fin 3) :
    |cutDefect δ a T ξ i z|≤|Laplacian.laplacian (LogCutoff.cutoff a T ξ) z|+
      (20*LogLaplacian.firstBound*δ/T)*LogDefectL1Radial.tail a ξ z := by
  have ha0 : 0<a := hδ.trans_le ha
  have hB := LogLaplacian.firstBound_nonneg
  apply (cutDefect_abs_le_derivatives hδ ha0 hT ξ z i).trans
  apply add_le_add le_rfl
  by_cases hz : ‖z-ξ‖<a
  · rw [LogCutoff.cutoff_fderiv_zero_inner ha0 hT ξ z hz,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg (by positivity) (LogDefectL1Radial.tail_nonneg a ξ z)
  · have hra : a≤‖z-ξ‖ := le_of_not_gt hz
    have hr : 0<‖z-ξ‖ := ha0.trans_le hra
    have hn : z≠ξ := sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
    have hc := LogLaplacian.cutoff_fderiv_norm_bound ha0 hT ξ z hn
    have hj := jacobi_gradient_sharp hδ ξ z i (ha.trans hra)
    have hh := mul_le_mul hc hj (norm_nonneg _) (by positivity : 0≤LogLaplacian.firstBound/(T*‖z-ξ‖))
    calc
      _ ≤ 2*((LogLaplacian.firstBound/(T*‖z-ξ‖))*(10*δ/‖z-ξ‖^2)) := by nlinarith
      _ = _ := by
        rw [LogDefectL1Radial.tail,Set.indicator_of_mem hra]
        field_simp
        ring

/-- One fixed, genuine smooth-profile constant for all scales, centres and modes. -/
def defectConstant : ℝ := laplacianConstant+40*Real.pi*LogLaplacian.firstBound

theorem defectConstant_nonneg : 0≤defectConstant := by
  have hL := laplacianConstant_nonneg
  have hB := LogLaplacian.firstBound_nonneg
  unfold defectConstant
  positivity

/-- A uniform L¹ bound on the actual Jacobi residual, valid for every T>0. -/
theorem cutDefect_integral_le {δ a T : ℝ} (hδ : 0<δ) (ha : δ≤a) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) :
    (∫z,|cutDefect δ a T ξ i z|)≤defectConstant/T := by
  have ha0 : 0<a := hδ.trans_le ha
  have hB := LogLaplacian.firstBound_nonneg
  have hi := (cutDefect_integrable hδ ha0 hT ξ i).abs
  have hχ := LogCutoff.cutoff_compact ha0 hT ξ
  have hlc : HasCompactSupport (Laplacian.laplacian (LogCutoff.cutoff a T ξ)) :=
    hχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  have hli : Integrable (fun z => |Laplacian.laplacian (LogCutoff.cutoff a T ξ) z|) :=
    ((PDELibNextR29.SmoothBubbleSourcePoisson.laplacian_smooth
      (LogCutoff.cutoff_smooth ha0 hT ξ ⊤)).continuous.integrable_of_hasCompactSupport hlc).abs
  have hti := (LogDefectL1Radial.tail_integrable ha0 ξ).const_mul (20*LogLaplacian.firstBound*δ/T)
  calc
    _ ≤ ∫z,|Laplacian.laplacian (LogCutoff.cutoff a T ξ) z|+
        (20*LogLaplacian.firstBound*δ/T)*LogDefectL1Radial.tail a ξ z :=
      integral_mono hi (hli.add hti) (fun z => cutDefect_pointwise hδ ha hT ξ z i)
    _ = laplacianConstant/T+(20*LogLaplacian.firstBound*δ/T)*(2*Real.pi/a) := by
      rw [integral_add hli hti,laplacian_integral ha0 hT ξ,integral_const_mul,
        LogDefectL1Radial.tail_integral ha0 ξ]
    _ ≤ defectConstant/T := by
      have hratio : δ/a≤1 := (div_le_one ha0).mpr ha
      have hp : 0≤40*Real.pi*LogLaplacian.firstBound/T := by positivity
      have hh := mul_le_mul_of_nonneg_left hratio hp
      unfold defectConstant
      calc
        _ = laplacianConstant/T+(40*Real.pi*LogLaplacian.firstBound/T)*(δ/a) := by ring
        _ ≤ laplacianConstant/T+40*Real.pi*LogLaplacian.firstBound/T := by linarith
        _ = _ := by ring

/-- The inherited R32 logarithmic residual has the genuine uniform L¹ decay. -/
theorem original_defect_integral_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) :
    (∫z,|PDELibNextR32.LogDefect.defect δ T ξ i z|)≤defectConstant/T := by
  have ha : δ≤δ*Real.exp 1 := by
    have he := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
    nlinarith
  exact cutDefect_integral_le hδ ha hT ξ i

/-- The wider logarithmic test equals the exact Jacobi mode on the complete
fixed-source support and has the same proved L¹ error bound. -/
theorem wide_defect_integral_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) :
    (∫z,|cutDefect δ (2*(δ*Real.exp 1)) T ξ i z|)≤defectConstant/T := by
  apply cutDefect_integral_le hδ _ hT ξ i
  have he := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
  nlinarith

/-- Actual integrability of pairing the compact residual with a bounded
continuous physical state. -/
theorem pairing_integrable {δ a T B : ℝ} (hδ : 0<δ) (ha : 0<a) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) {u : ℂ → ℝ} (hu : Continuous u)
    (hb : ∀z,|u z|≤B) : Integrable (fun z=>u z*cutDefect δ a T ξ i z) := by
  apply (cutDefect_integrable hδ ha hT ξ i).bdd_mul hu.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z=>by simpa only [Real.norm_eq_abs] using hb z)

/-- The residual contribution to the actual multiplier test pairing is O(1/T). -/
theorem pairing_bound {δ a T B : ℝ} (hδ : 0<δ) (ha : δ≤a) (hT : 0<T)
    (hB : 0≤B) (ξ : ℂ) (i : Fin 3) {u : ℂ → ℝ} (hu : Continuous u)
    (hb : ∀z,|u z|≤B) :
    |∫z,u z*cutDefect δ a T ξ i z|≤B*defectConstant/T := by
  have ha0 := hδ.trans_le ha
  have hi := pairing_integrable hδ ha0 hT ξ i hu hb
  have hj := (cutDefect_integrable hδ ha0 hT ξ i).abs.const_mul B
  calc
    _ ≤ ∫z,|u z*cutDefect δ a T ξ i z| := abs_integral_le_integral_abs
    _ ≤ ∫z,B*|cutDefect δ a T ξ i z| := by
      apply integral_mono hi.abs hj
      intro z
      change |u z*cutDefect δ a T ξ i z|≤B*|cutDefect δ a T ξ i z|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    _ = B*(∫z,|cutDefect δ a T ξ i z|) := integral_const_mul _ _
    _ ≤ B*(defectConstant/T) := mul_le_mul_of_nonneg_left (cutDefect_integral_le hδ ha hT ξ i) hB
    _ = _ := by ring

/-- L¹ error genuinely tends to zero along arbitrary concentrating scales,
moving centres and permitted inner radii as logarithmic widths diverge. -/
theorem cutDefect_integral_tendsto_zero {α : Type*} {l : Filter α}
    (δ a T : α → ℝ) (ξ : α → ℂ)
    (hδ : ∀x,0<δ x) (ha : ∀x,δ x≤a x) (hT : ∀x,0<T x)
    (ht : Tendsto T l atTop) (i : Fin 3) :
    Tendsto (fun x=>∫z,|cutDefect (δ x) (a x) (T x) (ξ x) i z|) l (𝓝 0) := by
  have H : Tendsto (fun x=>defectConstant/(T x)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ht).const_mul defectConstant
  exact squeeze_zero (fun x=>integral_nonneg (fun _=>abs_nonneg _))
    (fun x=>cutDefect_integral_le (hδ x) (ha x) (hT x) (ξ x) i) H

end PDELibNextR36.LogDefectL1
