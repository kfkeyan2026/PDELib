import PDELibNextR13.Bubble.PolarArea
import PDELibNextR13.Bubble.AngularPhysical
import PDELibNextR12.Bubble.PeriodicCartesian

/-!
# Actual Cartesian high response and physical high source

Original private PDELib R14 proofs by OpenAI Codex, 2026. We use the same
improper Green series and the same original domain source as R8--R13. The
Cartesian source subtracts precisely the angular mean and first harmonics.
Inherited PDELib and Mathlib authorship/source notices remain in force.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
namespace PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR13.PolarDifferential
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR10.HighHalfSeries PDELibNextR10.HighHalfCartesian
open PDELibNextR11 HighWeakTensor PhysicalWeakSource
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR9.LocalHighMode (coefficients)

def highField (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (x : ℂ) : ℝ :=
  field δ ξ T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) x+
  field δ ξ T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) x

/-- Physical logarithmic radius; its value at the center is immaterial below. -/
def logRadius (δ : ℝ) (ξ x : ℂ) : ℝ := Real.log (‖x-ξ‖/δ)

/-- Actual Cartesian high source, after removing exactly modes 0 and ±1.
No Fourier convergence assumption or PDE equation occurs in this definition. -/
def cartesianSource (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (x : ℂ) : ℝ :=
  F x-(angularSource δ ξ F (fun _ => 1) (logRadius δ ξ x)/2+
    angularSource δ ξ F Real.cos (logRadius δ ξ x)*(x-ξ).re/‖x-ξ‖+
    angularSource δ ξ F Real.sin (logRadius δ ξ x)*(x-ξ).im/‖x-ξ‖)/‖x-ξ‖^2

theorem point_distance {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    ‖point δ ξ t θ-ξ‖=δ*Real.exp t := by
  rw [point_eq_circlePoint]
  exact circle_distance hδ ξ t θ

theorem point_ne_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    point δ ξ t θ≠ξ := by
  intro h
  have H := point_distance hδ ξ t θ
  rw [h,sub_self,norm_zero] at H
  have : 0<δ*Real.exp t := mul_pos hδ (Real.exp_pos t)
  linarith

theorem logRadius_point {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    logRadius δ ξ (point δ ξ t θ)=t := by
  rw [logRadius,point_distance hδ ξ t θ,
    mul_div_cancel_left₀ _ hδ.ne',Real.log_exp]

theorem point_re (δ : ℝ) (ξ : ℂ) (t θ : ℝ) :
    (point δ ξ t θ-ξ).re=δ*Real.exp t*Real.cos θ := by
  simp only [point,ray,add_sub_cancel_left,Complex.add_re,Complex.smul_re,
    Complex.one_re,Complex.I_re,smul_eq_mul,mul_one,mul_zero,add_zero]

theorem point_im (δ : ℝ) (ξ : ℂ) (t θ : ℝ) :
    (point δ ξ t θ-ξ).im=δ*Real.exp t*Real.sin θ := by
  simp only [point,ray,add_sub_cancel_left,Complex.add_im,Complex.smul_im,
    Complex.one_im,Complex.I_im,smul_eq_mul,mul_one,mul_zero,zero_add]

/-- The physical high source has exactly the required squared-radius Jacobian. -/
theorem cartesianSource_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (F : ℂ → ℝ) (t θ : ℝ) :
    (δ*Real.exp t)^2*cartesianSource δ ξ F (point δ ξ t θ)=
      highSource δ ξ F t θ := by
  rw [cartesianSource,logRadius_point hδ ξ t θ,point_distance hδ ξ t θ,
    point_re,point_im]
  unfold highSource
  rw [←point_eq_circlePoint]
  have hr : δ*Real.exp t≠0 := mul_ne_zero hδ.ne' (Real.exp_ne_zero _)
  field_simp

/-- On the principal open angle interval, the actual physical Green field
pulls back to precisely the original infinite cylinder series. -/
theorem field_pullback (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (g : ℕ → ℝ → ℝ) (t θ : ℝ) (hθ : θ∈Ioo (-Real.pi) Real.pi) :
    field δ ξ T g (angularFamily b) (point δ ξ t θ)=
      series T g (angularFamily b) (t,θ) := by
  rw [field_off_center δ ξ T g _ (point_ne_center hδ ξ t θ)]
  change series T g _ (logRadius δ ξ (point δ ξ t θ),_) = _
  rw [logRadius_point hδ ξ t θ]
  have he : point δ ξ t θ-ξ=(δ*Real.exp t : ℂ)*
      ((Real.cos θ : ℂ)+(Real.sin θ : ℂ)*Complex.I) := by
    simp only [point,ray,add_sub_cancel_left,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [he]
  have ha := Complex.arg_mul_cos_add_sin_mul_I (mul_pos hδ (Real.exp_pos t)) ⟨hθ.1,hθ.2.le⟩
  rw [Complex.ofReal_mul,←Complex.ofReal_cos,←Complex.ofReal_sin] at ha
  rw [ha]

theorem highField_pullback (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (t θ : ℝ) (hθ : θ∈Ioo (-Real.pi) Real.pi) :
    highField D hδ ξ T S hball (point δ ξ t θ)=
      series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
      series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ) := by
  unfold highField
  rw [field_pullback true hδ ξ T _ t θ hθ,field_pullback false hδ ξ T _ t θ hθ]

theorem cartesianSource_continuousAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (F : C(ℂ,ℝ)) {x : ℂ} (hx : x≠ξ) : ContinuousAt (cartesianSource δ ξ F) x := by
  have hn : ‖x-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hr : ContinuousAt (logRadius δ ξ) x :=
    (by fun_prop : ContinuousAt (fun z : ℂ => ‖z-ξ‖/δ) x).log (div_ne_zero hn hδ.ne')
  have h0 := (angularSource_continuous δ ξ F.continuous (continuous_const (y:=(1:ℝ)))).continuousAt.comp hr
  have hc := (angularSource_continuous δ ξ F.continuous Real.continuous_cos).continuousAt.comp hr
  have hs := (angularSource_continuous δ ξ F.continuous Real.continuous_sin).continuousAt.comp hr
  unfold cartesianSource
  exact F.continuous.continuousAt.sub (((h0.div_const 2).add
    ((hc.mul (by fun_prop)).div (by fun_prop) hn)).add
      ((hs.mul (by fun_prop)).div (by fun_prop) hn) |>.div (by fun_prop) (pow_ne_zero _ hn))

/-- C² regularity gives a genuinely continuous physical Laplacian. -/
theorem laplacian_continuous {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  have h1 := hf.fderiv_right (m:=1) (by norm_num)
  have h2 := (h1.fderiv_right (m:=0) (by norm_num)).continuous
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (h2.clm_apply continuous_const |>.clm_apply continuous_const).add
    (h2.clm_apply continuous_const |>.clm_apply continuous_const)

/-- The actual Laplacian vanishes wherever the original test vanishes locally. -/
theorem laplacian_zero_off_support {f : ℂ → ℝ} {x : ℂ} (hx : x∉tsupport f) :
    Laplacian.laplacian f x=0 := by
  have he : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have H := (laplacian_congr_nhds he).self_of_nhds
  change Laplacian.laplacian f x=Laplacian.laplacian (fun _ : ℂ => (0:ℝ)) x at H
  simpa only [laplacian_const,Pi.zero_apply] using H

theorem laplacian_support {f : ℂ → ℝ} :
    tsupport (Laplacian.laplacian f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra H
  exact hx (laplacian_zero_off_support H)

/-- Exact physical adjoint, with the normalized full bubble potential. -/
def adjoint (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  Laplacian.laplacian f x+Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x

theorem adjoint_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (adjoint δ ξ f) :=
  (laplacian_continuous hf).add ((Real.continuous_exp.comp
    (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)).mul hf.continuous)

theorem adjoint_support (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) :
    tsupport (adjoint δ ξ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra H
  exact hx (by simp [adjoint,laplacian_zero_off_support H,image_eq_zero_of_notMem_tsupport H])

/-- Continuity of a product only needs continuity of its first factor at the
closed support of its continuous second factor. -/
theorem continuous_mul_on_support {u q : ℂ → ℝ} (hq : Continuous q)
    (hu : ∀x∈tsupport q, ContinuousAt u x) : Continuous (fun x => u x*q x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x∈tsupport q
  · exact (hu x hx).mul hq.continuousAt
  · apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) x).congr_of_eventuallyEq
    have he : q =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    filter_upwards [he] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy,mul_zero]

/-- The original Cartesian high response has continuous compactly supported
adjoint pairing whenever the test is compactly supported inside the disk. -/
theorem inverse_density_continuous (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Continuous (fun x => highField D hδ ξ T S hball x*adjoint δ ξ f x) := by
  apply continuous_mul_on_support (adjoint_continuous hδ ξ hf)
  intro x hx
  have hb := hfdisk (adjoint_support δ ξ f hx)
  exact (PDELibNextR12.PeriodicCartesian.physical_continuousAt true D hδ ξ S hball hr hb).add
    (PDELibNextR12.PeriodicCartesian.physical_continuousAt false D hδ ξ S hball hr hb)

theorem inverse_density_compact (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    {f : ℂ → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun x => highField D hδ ξ T S hball x*adjoint δ ξ f x) := by
  have hq : HasCompactSupport (adjoint δ ξ f) :=
    hs.of_isClosed_subset (isClosed_tsupport _) (adjoint_support δ ξ f)
  exact hq.mul_left

/-- Source pairing continuity is proved through the Cartesian formula; the
arbitrary totalized value at the center is killed by the actual test support. -/
theorem source_density_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : C(ℂ,ℝ))
    {f : ℂ → ℝ} (hf : Continuous f) (hξ : ξ∉tsupport f) :
    Continuous (fun x => cartesianSource δ ξ F x*f x) := by
  apply continuous_mul_on_support hf
  intro x hx
  exact cartesianSource_continuousAt hδ ξ F (fun he => hξ (he ▸ hx))

theorem source_density_compact (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ)
    {f : ℂ → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun x => cartesianSource δ ξ F x*f x) := hs.mul_left

end PDELibNextR14.PhysicalWeakGeometry
