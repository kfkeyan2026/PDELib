import PDELibNextR14.Bubble.PhysicalWeakGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Actual planar small-disk integral bounds for center removal

Original private PDELib R15 proofs by OpenAI Codex, 2026. The constants below
come from the actual volume of a complex-plane disk and ordinary integral norm
bounds. Pointwise estimates retain the small center amplitude explicitly; no
removability, decay rate or vanishing error integral is assumed. Preserve the
inherited PDELib/Mathlib author notices and personal research-use scope.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR15.CenterIntegral

/-- Actual real volume of a nonnegative-radius complex disk. -/
theorem volume_closedBall_real (ξ : ℂ) {R : ℝ} (hR : 0≤R) :
    volume.real (Metric.closedBall ξ R)=Real.pi*R^2 := by
  rw [Measure.real,Complex.volume_closedBall]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR,
    ENNReal.coe_toReal,NNReal.coe_real_pi]
  ring

/-- Compact support inside the actual disk gives genuine integrability. -/
theorem integrable_of_continuous_disk {ξ : ℂ} {R : ℝ} {h : ℂ → ℝ}
    (hc : Continuous h) (hs : tsupport h ⊆ Metric.closedBall ξ R) : Integrable h := by
  have hcompact : HasCompactSupport h :=
    (isCompact_closedBall ξ R).of_isClosed_subset (isClosed_tsupport _) hs
  exact hc.integrable_of_hasCompactSupport hcompact

/-- A genuine integrable density is bounded using the actual planar area. -/
theorem integral_abs_le_closedBall {ξ : ℂ} {R B : ℝ} {h : ℂ → ℝ}
    (hR : 0≤R) (_hi : Integrable h)
    (hs : tsupport h ⊆ Metric.closedBall ξ R)
    (hb : ∀x∈Metric.closedBall ξ R, |h x|≤B) :
    |∫x : ℂ, h x|≤Real.pi*R^2*B := by
  have he : (∫x : ℂ, h x)=∫x in Metric.closedBall ξ R, h x := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
  rw [he,←Real.norm_eq_abs]
  calc
    _ ≤ B*volume.real (Metric.closedBall ξ R) :=
      norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
        (fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx)
    _ = _ := by rw [volume_closedBall_real ξ hR]; ring

/-- Both integrability and the numerical area bound follow from continuity
and the proved support and pointwise estimates. -/
theorem continuous_integral_abs_le_closedBall {ξ : ℂ} {R B : ℝ} {h : ℂ → ℝ}
    (hR : 0≤R) (hc : Continuous h)
    (hs : tsupport h ⊆ Metric.closedBall ξ R)
    (hb : ∀x∈Metric.closedBall ξ R, |h x|≤B) :
    Integrable h ∧ |∫x : ℂ, h x|≤Real.pi*R^2*B := by
  have hi := integrable_of_continuous_disk hc hs
  exact ⟨hi,integral_abs_le_closedBall hR hi hs hb⟩

/-- The actual doubled-radius cutoff disk has area `4π ε²`. -/
theorem integral_abs_le_cutoff_disk {ξ : ℂ} {ε B : ℝ} {h : ℂ → ℝ}
    (hε : 0<ε) (hi : Integrable h)
    (hs : tsupport h ⊆ Metric.closedBall ξ (2*ε))
    (hb : ∀x∈Metric.closedBall ξ (2*ε), |h x|≤B) :
    |∫x : ℂ, h x|≤4*Real.pi*ε^2*B := by
  convert integral_abs_le_closedBall (by positivity : 0≤2*ε) hi hs hb using 1; ring

/-- Pointwise estimate for the complete cutoff residual, including both
physical Cartesian derivative directions. -/
theorem error_point_bound {K η A M ε b q u f d₁ d₂ c₁ c₂ lap : ℝ}
    (_hK : 0≤K) (hη : 0≤η) (hA : 0≤A) (hM : 0≤M) (hε : 0<ε)
    (hb : |b|≤1) (hq : |q|≤K) (hu : |u|≤η) (hf : |f|≤A)
    (hd₁ : |d₁|≤A) (hd₂ : |d₂|≤A)
    (hc₁ : |c₁|≤M/ε) (hc₂ : |c₂|≤M/ε) (hlap : |lap|≤2*M/ε^2) :
    |b*q+u*f*lap+2*u*(d₁*c₁+d₂*c₂)|≤
      K+η*A*(2*M/ε^2)+4*η*A*(M/ε) := by
  have hMε : 0≤M/ε := div_nonneg hM hε.le
  have hL : 0≤2*M/ε^2 := by positivity
  have h0 : |b*q|≤K := by
    rw [abs_mul]
    calc
      |b| * |q| ≤ 1*K := mul_le_mul hb hq (abs_nonneg _) (by norm_num)
      _ = K := one_mul _
  have h1 : |u*f*lap|≤η*A*(2*M/ε^2) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hu hf (abs_nonneg _) hη) hlap (abs_nonneg _) (mul_nonneg hη hA)
  have hinner : |d₁*c₁+d₂*c₂|≤2*A*(M/ε) := by
    calc
      _ ≤ |d₁*c₁|+|d₂*c₂| := abs_add_le _ _
      _ ≤ A*(M/ε)+A*(M/ε) := add_le_add
        (by rw [abs_mul];exact mul_le_mul hd₁ hc₁ (abs_nonneg _) hA)
        (by rw [abs_mul];exact mul_le_mul hd₂ hc₂ (abs_nonneg _) hA)
      _ = _ := by ring
  have h2 : |2*u*(d₁*c₁+d₂*c₂)|≤4*η*A*(M/ε) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*η)*(2*A*(M/ε)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hu (by norm_num)) hinner (abs_nonneg _)
        (mul_nonneg (by norm_num) hη)
      _ = _ := by ring
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2))

/-- Radius powers exactly cancel the second-derivative blowup in dimension two. -/
theorem error_area_simplify {K η A M ε : ℝ} (hε : 0<ε) :
    4*Real.pi*ε^2*(K+η*A*(2*M/ε^2)+4*η*A*(M/ε))=
      4*Real.pi*K*ε^2+8*Real.pi*η*A*M+16*Real.pi*η*A*M*ε := by
  field_simp
  ring

/-- Integral estimate for the complete, genuinely integrable cutoff residual.
Continuity at the center will be used separately to make η small. -/
theorem error_integral_bound {ξ : ℂ} {K η A M ε : ℝ} {h : ℂ → ℝ}
    (hε : 0<ε) (hi : Integrable h)
    (hs : tsupport h ⊆ Metric.closedBall ξ (2*ε))
    (hb : ∀x∈Metric.closedBall ξ (2*ε),
      |h x|≤K+η*A*(2*M/ε^2)+4*η*A*(M/ε)) :
    |∫x : ℂ, h x|≤4*Real.pi*K*ε^2+8*Real.pi*η*A*M+16*Real.pi*η*A*M*ε := by
  have H := integral_abs_le_cutoff_disk hε hi hs hb
  rwa [error_area_simplify hε] at H

end PDELibNextR15.CenterIntegral
