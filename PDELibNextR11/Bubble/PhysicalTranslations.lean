import PDELibNextR10.Bubble.PhysicalSupport

/-!
# Both physical translation directions and their actual planar Gram pairing

Original private PDELib R11 proofs, 2026. The R10 area formula is extended to
arbitrary physical directions, with the mixed angular integral computed, and
genuine continuity, compact support and integrability proved. Mathlib polar
change of variables and trigonometric integrals are reused. This is the explicit
continuous annular weight, not a smooth ball cutoff or the scale Jacobi mode.
All inherited authorship, provenance and private-use restrictions apply.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR11.PhysicalTranslations
open PDELibNextR10.PhysicalOrthogonality (logRadius cutoffWeight radialDensity radial_integral)
open PDELibNextR10.PhysicalSupport (cutoffWeight_inner cutoffWeight_outer cutoffWeight_continuous)
open PDELibNextR7.TranslationGreen (w cw)
open PDELibNextR7.TranslationCutoff (source)
open PDELibNextR9.OrthogonalKernel (pairing response responseGram responseGram_neg)

def angular (a : ℂ) (θ : ℝ) : ℝ := a.re*Real.cos θ+a.im*Real.sin θ
def dot (a b : ℂ) : ℝ := a.re*b.re+a.im*b.im
def dipole (δ : ℝ) (v : ℝ → ℝ) (a z : ℂ) : ℝ :=
  v (logRadius δ ‖z‖)*((a.re*z.re+a.im*z.im)/‖z‖)
def density (δ : ℝ) (v : ℝ → ℝ) (a b z : ℂ) : ℝ :=
  cutoffWeight δ z*dipole δ w a z*dipole δ v b z

theorem angular_integral (a b : ℂ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, angular a θ*angular b θ)=Real.pi*dot a b := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have E (θ : ℝ) : angular a θ*angular b θ=
      (a.re*b.re)*(Real.cos θ)^2+(a.im*b.im)*(Real.sin θ)^2+
      (a.re*b.im+a.im*b.re)*(Real.sin θ*Real.cos θ) := by unfold angular;ring
  simp_rw [E]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,integral_cos_sq,integral_sin_sq,integral_sin_mul_cos₁]
    simp [dot]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem polar_density (δ : ℝ) (v : ℝ → ℝ) (a b : ℂ) {r θ : ℝ} (hr : 0<r) :
    r*density δ v a b (Complex.polarCoord.symm (r,θ))=
      radialDensity δ v r*(angular a θ*angular b θ) := by
  have hn : ‖Complex.polarCoord.symm (r,θ)‖=r := by
    rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
  have hre : (Complex.polarCoord.symm (r,θ)).re=r*Real.cos θ := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_mul]
  have him : (Complex.polarCoord.symm (r,θ)).im=r*Real.sin θ := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_mul,zero_add]
  simp only [density,cutoffWeight,dipole,hn,hre,him,radialDensity,source,angular]
  field_simp

theorem area_pairing {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a b : ℂ) :
    (∫ z : ℂ, density δ v a b z)=Real.pi*dot a b*pairing v := by
  rw [←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        radialDensity δ v p.1*(angular a p.2*angular b p.2) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      exact polar_density δ v a b hp.1
    _ = (∫ r in Ioi (0:ℝ),radialDensity δ v r)*
        (∫ θ in Ioo (-Real.pi) Real.pi,angular a θ*angular b θ) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (radialDensity δ v)
        (fun θ : ℝ => angular a θ*angular b θ) _ _
    _ = _ := by rw [radial_integral hδ,angular_integral];ring

theorem area_pairing_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (v : ℝ → ℝ) (a b : ℂ) :
    (∫ z : ℂ, density δ v a b (z-ξ))=Real.pi*dot a b*pairing v := by
  rw [integral_sub_right_eq_self (μ:=volume) (density δ v a b) ξ]
  exact area_pairing hδ v a b

theorem density_inner {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a b : ℂ) {z : ℂ}
    (hz : ‖z‖≤δ*Real.exp (-1)) : density δ v a b z=0 := by
  simp only [density,cutoffWeight_inner hδ hz,zero_mul]

theorem density_outer {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a b : ℂ) {z : ℂ}
    (hz : δ*Real.exp 1≤‖z‖) : density δ v a b z=0 := by
  simp only [density,cutoffWeight_outer hδ hz,zero_mul]

theorem density_continuous {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v)
    (a b : ℂ) : Continuous (density δ v a b) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ (Real.exp_pos (-1)))] with z hz
    exact density_inner hδ v a b (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hz))
  · have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
    have hl : ContinuousAt (fun z : ℂ => logRadius δ ‖z‖) z :=
      (continuous_norm.continuousAt.div_const δ).log (div_ne_zero hn hδ.ne')
    have hd (c : ℂ) : ContinuousAt (fun z : ℂ => (c.re*z.re+c.im*z.im)/‖z‖) z := by
      apply ContinuousAt.div _ continuous_norm.continuousAt hn
      fun_prop
    exact ((cutoffWeight_continuous hδ).continuousAt.mul ((cw.continuousAt.comp hl).mul (hd a))).mul
      ((hv.continuousAt.comp hl).mul (hd b))

theorem density_compactSupport {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a b : ℂ) :
    HasCompactSupport (density δ v a b) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (δ*Real.exp 1))
  intro z hz
  have H : δ*Real.exp 1<‖z‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hz
  exact density_outer hδ v a b H.le

theorem density_integrable {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) (a b : ℂ) :
    Integrable (density δ v a b) :=
  (density_continuous hδ hv a b).integrable_of_hasCompactSupport (density_compactSupport hδ v a b)

theorem dot_self_pos {a : ℂ} (ha : a≠0) : 0<dot a a := by
  have H : a.re≠0 ∨ a.im≠0 := by
    by_contra h
    simp only [not_or,not_not] at h
    exact ha (Complex.ext (by simpa using h.1) (by simpa using h.2))
  unfold dot
  rcases H with h|h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a.im]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a.re]

/-- The genuine two-dimensional translation response Gram is negative definite. -/
theorem response_area_negative {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {a : ℂ} (ha : a≠0) : (∫ z : ℂ, density δ (response T) a a (z-ξ))<0 := by
  rw [area_pairing_center hδ ξ]
  exact mul_neg_of_pos_of_neg (mul_pos Real.pi_pos (dot_self_pos ha)) (responseGram_neg hT)

/-- Each constructed directional response is orthogonal to every translation
direction, not just to itself. Integrability is available separately above. -/
theorem projected_area_zero {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ a b : ℂ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z : ℂ, density δ (PDELibNextR9.OrthogonalInverse.projected T g) a b (z-ξ))=0 := by
  rw [area_pairing_center hδ ξ,PDELibNextR9.OrthogonalInverse.solution_orthogonal hT hg,mul_zero]

/-- A physical field with two independently prescribed radial translation profiles. -/
def field (δ : ℝ) (v₀ v₁ : ℝ → ℝ) (z : ℂ) : ℝ :=
  dipole δ v₀ 1 z+dipole δ v₁ Complex.I z

def fieldDensity (δ : ℝ) (v₀ v₁ : ℝ → ℝ) (a z : ℂ) : ℝ :=
  cutoffWeight δ z*dipole δ w a z*field δ v₀ v₁ z

theorem fieldDensity_eq (δ : ℝ) (v₀ v₁ : ℝ → ℝ) (a z : ℂ) :
    fieldDensity δ v₀ v₁ a z=density δ v₀ a 1 z+density δ v₁ a Complex.I z := by
  unfold fieldDensity field density
  ring

theorem fieldDensity_integrable {δ : ℝ} (hδ : 0<δ) {v₀ v₁ : ℝ → ℝ}
    (h₀ : Continuous v₀) (h₁ : Continuous v₁) (a : ℂ) : Integrable (fieldDensity δ v₀ v₁ a) := by
  change Integrable (fun z => fieldDensity δ v₀ v₁ a z)
  simp_rw [fieldDensity_eq]
  exact (density_integrable hδ h₀ a 1).add (density_integrable hδ h₁ a Complex.I)

theorem field_area_pairing {δ : ℝ} (hδ : 0<δ) {v₀ v₁ : ℝ → ℝ}
    (h₀ : Continuous v₀) (h₁ : Continuous v₁) (ξ a : ℂ) :
    (∫ z : ℂ, fieldDensity δ v₀ v₁ a (z-ξ))=
      Real.pi*(a.re*pairing v₀+a.im*pairing v₁) := by
  rw [integral_sub_right_eq_self (μ:=volume) (fieldDensity δ v₀ v₁ a) ξ]
  simp_rw [fieldDensity_eq]
  rw [integral_add (density_integrable hδ h₀ a 1) (density_integrable hδ h₁ a Complex.I),
    area_pairing hδ,area_pairing hδ]
  simp [dot]
  ring

/-- Two independent actual Green corrections satisfy both physical translation
moments simultaneously, and hence the moment in every real planar direction. -/
theorem projected_field_area_zero {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T)
    {g₀ g₁ : ℝ → ℝ} (h₀ : Continuous g₀) (h₁ : Continuous g₁) (ξ a : ℂ) :
    (∫ z : ℂ, fieldDensity δ (PDELibNextR9.OrthogonalInverse.projected T g₀)
      (PDELibNextR9.OrthogonalInverse.projected T g₁) a (z-ξ))=0 := by
  rw [field_area_pairing hδ (PDELibNextR9.OrthogonalInverse.projected_continuous T h₀)
    (PDELibNextR9.OrthogonalInverse.projected_continuous T h₁) ξ a,
    PDELibNextR9.OrthogonalInverse.solution_orthogonal hT h₀,
    PDELibNextR9.OrthogonalInverse.solution_orthogonal hT h₁]
  ring

end PDELibNextR11.PhysicalTranslations
