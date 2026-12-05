import PDELibNextR10.Bubble.PhysicalSupport

/-!
# The actual scale-independent annular weight mass

Original private PDELib R17 proofs by OpenAI Codex. The existing annular
weight is integrated with the true planar area measure, using the actual
polar Jacobian and logarithmic change of variables. Its positive mass is
independent of scale and center. All bounded-factor estimates retain genuine
integrability. Inherited authorship and private research-use scope remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.WeightMass
open PDELibNextR7.TranslationCutoff (cutoff cutoff_zero cutoff_continuous cutoff_nonneg)
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight logRadius)
open PDELibNextR10.PhysicalSupport (cutoffWeight_outer cutoffWeight_continuous)

/-- A fixed actual positive real integral, without a scale or center parameter. -/
def mass : ℝ := (2*Real.pi)*(∫t in (-1:ℝ)..1,cutoff t)

theorem mass_pos : 0<mass := by
  apply mul_pos (mul_pos (by norm_num) Real.pi_pos)
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<1) cutoff_continuous.continuousOn
  · intro t _;exact cutoff_nonneg t
  · refine ⟨0,by norm_num,?_⟩
    norm_num [cutoff]

theorem mass_nonneg : 0≤mass := mass_pos.le

theorem weight_nonneg (δ : ℝ) (x : ℂ) : 0≤cutoffWeight δ x :=
  div_nonneg (cutoff_nonneg _) (sq_nonneg _)

theorem weight_compactSupport {δ : ℝ} (hδ : 0<δ) :
    HasCompactSupport (cutoffWeight δ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (δ*Real.exp 1))
  intro x hx
  have H : δ*Real.exp 1<‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx
  exact cutoffWeight_outer hδ H.le

theorem weight_integrable {δ : ℝ} (hδ : 0<δ) : Integrable (cutoffWeight δ) :=
  (cutoffWeight_continuous hδ).integrable_of_hasCompactSupport (weight_compactSupport hδ)

def radial (δ r : ℝ) : ℝ := cutoff (logRadius δ r)/r

theorem radial_integral {δ : ℝ} (hδ : 0<δ) :
    (∫r in Ioi (0:ℝ),radial δ r)=∫t in (-1:ℝ)..1,cutoff t := by
  rw [←integral_comp_exp]
  have E (t : ℝ) : Real.exp t • radial δ (Real.exp t)=cutoff (t-Real.log δ) := by
    simp only [radial,logRadius,Real.log_div (Real.exp_ne_zero _) hδ.ne',Real.log_exp,smul_eq_mul]
    field_simp
  simp_rw [E]
  rw [integral_sub_right_eq_self (μ:=volume) cutoff (Real.log δ)]
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  by_contra H
  have Q : 1≤|t| := by
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at H
    rcases H with H|H
    · exact (by linarith : 1≤-t).trans (neg_le_abs t)
    · exact (by linarith : 1≤t).trans (le_abs_self t)
  exact ht (cutoff_zero Q)

theorem polar_weight (δ : ℝ) {r θ : ℝ} (hr : 0<r) :
    r*cutoffWeight δ (Complex.polarCoord.symm (r,θ))=radial δ r := by
  have hn : ‖Complex.polarCoord.symm (r,θ)‖=r := by
    rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
  simp only [cutoffWeight,hn,radial]
  field_simp

/-- The actual planar mass, including its angular factor and radial Jacobian. -/
theorem area_mass {δ : ℝ} (hδ : 0<δ) : (∫x : ℂ,cutoffWeight δ x)=mass := by
  rw [←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,radial δ p.1*(1:ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simpa only [smul_eq_mul,mul_one] using polar_weight δ (θ:=p.2) hp.1
    _ = (∫r in Ioi (0:ℝ),radial δ r)*(∫θ in Ioo (-Real.pi) Real.pi,(1:ℝ)) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (radial δ) (fun _ : ℝ => (1:ℝ)) _ _
    _ = _ := by
      rw [radial_integral hδ,←integral_Ioc_eq_integral_Ioo,
        ←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,mass]
      ring

theorem area_mass_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (∫x : ℂ,cutoffWeight δ (x-ξ))=mass := by
  rw [integral_sub_right_eq_self (μ:=volume) (cutoffWeight δ) ξ]
  exact area_mass hδ

theorem weight_center_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)) :=
  (weight_integrable hδ).comp_sub_right ξ

/-- Bounded continuous factors preserve actual integrability. -/
theorem factor_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v : ℂ → ℝ} (hv : Continuous v) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*v x) := by
  have C : Continuous (fun x : ℂ => cutoffWeight δ (x-ξ)) :=
    (cutoffWeight_continuous hδ).comp (by fun_prop)
  have S : HasCompactSupport (fun x : ℂ => cutoffWeight δ (x-ξ)) := by
    apply HasCompactSupport.intro (isCompact_closedBall ξ (δ*Real.exp 1))
    intro x hx
    have H : δ*Real.exp 1<‖x-ξ‖ := by
      simpa only [mem_closedBall,dist_eq_norm,not_le] using hx
    exact cutoffWeight_outer hδ H.le
  exact (C.mul hv).integrable_of_hasCompactSupport S.mul_right

/-- The true absolute integral has the same fixed bound for every bounded mode. -/
theorem factor_mass_bound {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v : ℂ → ℝ} (hv : Continuous v) (hbound : ∀x,|v x|≤1) :
    (∫x : ℂ,|cutoffWeight δ (x-ξ)*v x|)≤mass := by
  rw [←area_mass_center hδ ξ]
  apply integral_mono (factor_integrable hδ ξ hv).abs (weight_center_integrable hδ ξ)
  intro x
  dsimp only
  rw [abs_mul,abs_of_nonneg (weight_nonneg δ (x-ξ))]
  exact (mul_le_mul_of_nonneg_left (hbound x) (weight_nonneg δ (x-ξ))).trans_eq (mul_one _)

end PDELibNextR17.WeightMass
