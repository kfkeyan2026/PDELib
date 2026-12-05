import PDELibNextR8.Bubble.HarmonicCenter

/-!
# Quantitative continuous centre derivative of the actual Perron correction

Original private PDELib proofs, 2026. This file continues the R8 actual Perron
construction and uses mathlib's complex field, operator norm, and calculus APIs.
The derivative difference estimate is proved from the boundary logarithm; no
regularity or operator stability estimate is assumed. This is regularity in the
centre as a map into continuous functions, not joint spatial regularity and not
a Robin Hessian theorem. Private research use; retain inherited attributions.
-/
noncomputable section
open Set InnerProductSpace Real
namespace PDELibNextR9.HarmonicCenterC1
open PDELibNextR7.MovingProjection PDELib.Elliptic.DomainPerron
open PDELibNextR8.HarmonicCenter

/-- An exact quotient expression for the derivative of the boundary logarithm. -/
theorem linearData_eq_re_div (ξ h z : ℂ) :
    linearData ξ h z = -4 * (h / (z-ξ)).re := by
  rw [linearData, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.div_re, Complex.normSq_eq_norm_sq]
  change -4 * (h.re * (z-ξ).re - h.im * (-(z-ξ).im)) / ‖z-ξ‖^2 = _
  ring

/-- A sharp, diameter-independent derivative difference estimate, uniform on
any set of points separated from both centres. -/
theorem linearData_sub_bound {d : ℝ} {ξ η h z : ℂ}
    (hd : 0<d) (hξ : d≤‖z-ξ‖) (hη : d≤‖z-η‖) :
    |linearData ξ h z-linearData η h z| ≤ (4/d^2)*‖ξ-η‖*‖h‖ := by
  have hzξ : z-ξ ≠ 0 := norm_pos_iff.mp (hd.trans_le hξ)
  have hzη : z-η ≠ 0 := norm_pos_iff.mp (hd.trans_le hη)
  have hden : d^2 ≤ ‖z-ξ‖ * ‖z-η‖ := by
    calc
      d^2 = d*d := pow_two d
      _ ≤ ‖z-ξ‖ * ‖z-η‖ := mul_le_mul hξ hη hd.le (norm_nonneg _)
  have hdiff : h/(z-ξ)-h/(z-η) = h*((ξ-η)/((z-ξ)*(z-η))) := by
    simp only [div_eq_mul_inv, ← mul_sub, inv_sub_inv hzξ hzη]
    congr 2
    abel
  calc
    |linearData ξ h z-linearData η h z|
        = 4 * |(h/(z-ξ)-h/(z-η)).re| := by
          rw [linearData_eq_re_div,linearData_eq_re_div,Complex.sub_re]
          rw [show -4*(h/(z-ξ)).re-(-4*(h/(z-η)).re) =
            -4*((h/(z-ξ)).re-(h/(z-η)).re) by ring,abs_mul]
          norm_num
    _ ≤ 4 * ‖h/(z-ξ)-h/(z-η)‖ := by
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 4*‖h‖*(‖ξ-η‖/(‖z-ξ‖*‖z-η‖)) := by
      rw [hdiff,norm_mul,norm_div,norm_mul]
      ring
    _ ≤ 4*‖h‖*(‖ξ-η‖/d^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd) hden
    _ = (4/d^2)*‖ξ-η‖*‖h‖ := by ring

/-- Lipschitz stability of the actual boundary derivative in operator norm. -/
theorem boundaryDerivative_sub_bound {D : Domain} {d : ℝ} {ξ η : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) (hη : Separated D d η) :
    ‖boundaryDerivative D hd hξ-boundaryDerivative D hd hη‖
      ≤ (4/d^2)*‖ξ-η‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖linearData ξ h z-linearData η h z‖ ≤ _
  rw [Real.norm_eq_abs]
  exact linearData_sub_bound hd (hξ z z.property) (hη z z.property)

/-- The same sharp bound holds for the derivative into continuous functions on
the entire closed domain, by the actual Perron maximum principle. -/
theorem centerDerivative_sub_bound {D : Domain} {d : ℝ} {ξ η : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) (hη : Separated D d η) :
    ‖centerDerivative D hd hξ-centerDerivative D hd hη‖
      ≤ (4/d^2)*‖ξ-η‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖PDELibNextR8.HarmonicLift.operator D (boundaryDerivative D hd hξ h) -
    PDELibNextR8.HarmonicLift.operator D (boundaryDerivative D hd hη h)‖ ≤ _
  rw [← map_sub]
  apply (PDELibNextR8.HarmonicLift.norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖linearData ξ h z-linearData η h z‖ ≤ _
  rw [Real.norm_eq_abs]
  exact linearData_sub_bound hd (hξ z z.property) (hη z z.property)

/-- A version without proof-dependent derivative choices. -/
theorem fderiv_regularFunction_sub_bound {D : Domain} {d : ℝ} {ξ η : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) (hη : Separated D d η) :
    ‖fderiv ℝ (regularFunction D) ξ-fderiv ℝ (regularFunction D) η‖
      ≤ (4/d^2)*‖ξ-η‖ := by
  rw [(regularFunction_hasFDerivAt hd hξ).fderiv,
    (regularFunction_hasFDerivAt hd hη).fderiv]
  exact centerDerivative_sub_bound hd hξ hη

/-- A fixed separated centre has a whole explicit neighbourhood of separated
centres, with no geometry imposed on the shape of the domain. -/
theorem separated_of_mem_ball {D : Domain} {d : ℝ} {ξ η : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) (hη : η ∈ Metric.ball ξ (d/8)) :
    Separated D (d/2) η := by
  have hh : ‖η-ξ‖≤d/8 := (show ‖η-ξ‖<d/8 by
    simpa only [Metric.mem_ball,dist_eq_norm] using hη).le
  have H := separated_shift hd hξ hh
  rwa [show ξ+(η-ξ)=η by abel] at H

/-- Continuity of the actual uniform derivative, proved quantitatively rather
than assumed as an abstract regularity hypothesis. -/
theorem continuousAt_fderiv_regularFunction {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) :
    ContinuousAt (fderiv ℝ (regularFunction D)) ξ := by
  apply (Metric.continuousAt_iff (f := fderiv ℝ (regularFunction D)) (a := ξ)).mpr
  intro ε hε
  let K : ℝ := 4/(d/2)^2
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨min (d/8) (ε/K), by positivity, ?_⟩
  intro η hη
  have hball : η ∈ Metric.ball ξ (d/8) := hη.trans_le (min_le_left _ _)
  have hηsep := separated_of_mem_ball hd hξ hball
  have hξsep : Separated D (d/2) ξ := by
    intro z hz
    exact (by linarith : d/2≤d).trans (hξ z hz)
  rw [dist_eq_norm (fderiv ℝ (regularFunction D) η) (fderiv ℝ (regularFunction D) ξ)]
  have H := fderiv_regularFunction_sub_bound (by linarith : 0<d/2) hηsep hξsep
  apply H.trans_lt
  change K*‖η-ξ‖<ε
  have hn : ‖η-ξ‖<ε/K := by
    simpa only [dist_eq_norm] using hη.trans_le (min_le_right (d/8) (ε/K))
  calc
    K*‖η-ξ‖ < K*(ε/K) := mul_lt_mul_of_pos_left hn hK
    _ = ε := by field_simp

/-- The actual Perron correction is genuinely `C¹` in its centre, uniformly
on the entire closed domain. This is a Banach-valued, not pointwise, theorem. -/
theorem regularFunction_contDiffAt {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) :
    ContDiffAt ℝ 1 (regularFunction D) ξ := by
  have H : ContDiffAt ℝ ((0:ℕ)+1) (regularFunction D) ξ := by
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fderiv ℝ (regularFunction D), ?_, ?_⟩
    · refine ⟨Metric.ball ξ (d/8), Metric.ball_mem_nhds ξ (by positivity), ?_⟩
      intro η hη
      exact (regularFunction_hasFDerivAt (by linarith : 0<d/2)
        (separated_of_mem_ball hd hξ hη)).differentiableAt.hasFDerivAt
    · apply contDiffAt_zero.mpr
      refine ⟨Metric.ball ξ (d/8), Metric.ball_mem_nhds ξ (by positivity), ?_⟩
      intro η hη
      exact (continuousAt_fderiv_regularFunction (by linarith : 0<d/2)
        (separated_of_mem_ball hd hξ hη)).continuousWithinAt
  simpa using H

/-- An explicit neighbourhood of centres on which the actual correction is `C¹`. -/
theorem regularFunction_contDiffOn_ball {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hξ : Separated D d ξ) :
    ContDiffOn ℝ 1 (regularFunction D) (Metric.ball ξ (d/8)) := by
  intro η hη
  exact (regularFunction_contDiffAt (by linarith : 0<d/2)
    (separated_of_mem_ball hd hξ hη)).contDiffWithinAt

/-- Openness gives the separation used above at every interior centre. -/
theorem exists_separated_of_mem {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) :
    ∃ d : ℝ, 0<d ∧ Separated D d ξ := by
  rcases Metric.isOpen_iff.mp D.isOpen ξ hξ with ⟨d,hd,hball⟩
  refine ⟨d,hd,?_⟩
  intro z hz
  have hzout : z ∉ D.region := by
    rw [D.isOpen.frontier_eq] at hz
    exact hz.2
  by_contra! hdist
  apply hzout
  apply hball
  simpa only [Metric.mem_ball,dist_eq_norm] using hdist

/-- On every regular bounded domain in the existing Perron interface, the
actual correction is `C¹` in every interior centre, in the uniform norm. -/
theorem regularFunction_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (regularFunction D) D.region := by
  intro ξ hξ
  rcases exists_separated_of_mem hξ with ⟨d,hd,hsep⟩
  exact (regularFunction_contDiffAt hd hsep).contDiffWithinAt

/-- Evaluating the Banach-valued result gives a genuine `C¹` scalar family at
every fixed physical point, including points on the boundary. -/
theorem regularLift_contDiffOn {D : Domain} {z : ℂ} (hz : z∈closure D.region) :
    ContDiffOn ℝ 1 (fun ξ => regularLift D ξ z) D.region := by
  have H := (ContinuousMap.evalCLM ℝ (⟨z,hz⟩ : closure D.region)).contDiff.comp_contDiffOn
    (regularFunction_contDiffOn D)
  apply H.congr
  intro ξ hξ
  rcases exists_separated_of_mem hξ with ⟨d,hd,hsep⟩
  exact (regularFunction_apply hd hsep ⟨z,hz⟩).symm

end PDELibNextR9.HarmonicCenterC1
