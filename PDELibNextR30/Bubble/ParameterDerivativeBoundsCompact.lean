import PDELibNextR30.Bubble.ParameterDerivativeBounds
import PDELibNextR29.Bubble.SmoothBubbleSource

/-!
# Uniform parameter-derivative bounds derived from actual compact profiles

Original private PDELib R30 proofs by OpenAI Codex (contributor derivative_bounds_r30).
Constants are constructed from the actual compact profile, its continuous
Frechet derivative and its radial derivative. The resulting inverse-scale and
inverse-cube bounds hold at every positive scale and moving centre. They do
not assert an unweighted bound at concentration scale zero. Preserve inherited
Mathlib, PDELib and DifferentialGeometry authorship. Personal research only.
-/
noncomputable section
open Set
open scoped ContDiff
namespace PDELibNextR30.ParameterDerivativeBoundsCompact
open ParameterDerivativeBounds

/-- Compact C1 profiles control their values, derivatives and radial derivatives
by one actual finite constant. -/
theorem exists_profile_bounds {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ z, ‖f z‖≤C ∧ ‖fderiv ℝ f z‖≤C ∧
      ‖fderiv ℝ f z z‖≤C := by
  obtain ⟨A,hA⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hd := hf.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hw : Continuous (fun z : ℂ => ‖fderiv ℝ f z‖*‖z‖) := hd.norm.mul continuous_norm
  have hcW : HasCompactSupport (fun z : ℂ => ‖fderiv ℝ f z‖*‖z‖) :=
    (hc.fderiv ℝ).norm.mul_right
  obtain ⟨R,hR⟩ := hw.bounded_above_of_compact_support hcW
  refine ⟨max (max A B) (max R 0),(le_max_right R 0).trans (le_max_right _ _),?_⟩
  intro z
  refine ⟨(hA z).trans ((le_max_left A B).trans (le_max_left _ _)),
    (hB z).trans ((le_max_right A B).trans (le_max_left _ _)),?_⟩
  apply (ContinuousLinearMap.le_opNorm (fderiv ℝ f z) z).trans
  have hz : ‖fderiv ℝ f z‖*‖z‖≤R := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hR z
  exact hz.trans ((le_max_left R 0).trans (le_max_right _ _))

/-- The entire scale/centre derivative of an actual compact profile costs δ⁻¹. -/
theorem exists_profile_parameter_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_hδ : 0<δ) (ξ z : ℂ),
      ‖fderiv ℝ (fun p : Parameter => profileFamily f p z) (δ,ξ)‖≤C/δ := by
  obtain ⟨C,hC,hbound⟩ := exists_profile_bounds hf hc
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro δ hδ ξ z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [profile_fderiv_apply (hf.differentiable (by norm_num)) _ hδ.ne']
  have hrad := (hbound (point (δ,ξ) z)).2.2
  have hd := (hbound (point (δ,ξ) z)).2.1
  have ha : ‖h.1 * fderiv ℝ f (point (δ,ξ) z) (point (δ,ξ) z)‖≤‖h‖*C := by
    rw [norm_mul]
    exact mul_le_mul (norm_fst_le h) hrad (norm_nonneg _) (norm_nonneg _)
  have hb : ‖fderiv ℝ f (point (δ,ξ) z) h.2‖≤C*‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hd (norm_snd_le h) (norm_nonneg _) hC)
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
  calc
    _ ≤ δ⁻¹*(‖h‖*C+C*‖h‖) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add ha hb)) (inv_nonneg.mpr hδ.le)
    _ = (2*C/δ)*‖h‖ := by ring

/-- The actual inverse-square source profile has a δ⁻³ parameter derivative. -/
theorem exists_source_parameter_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_hδ : 0<δ) (ξ z : ℂ),
      ‖fderiv ℝ (fun p : Parameter => sourceFamily f p z) (δ,ξ)‖≤C/δ^3 := by
  obtain ⟨C,hC,hbound⟩ := exists_profile_bounds hf hc
  refine ⟨4*C,mul_nonneg (by norm_num) hC,?_⟩
  intro δ hδ ξ z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [source_fderiv_apply (hf.differentiable (by norm_num)) _ hδ.ne']
  have hval := (hbound (point (δ,ξ) z)).1
  have hrad := (hbound (point (δ,ξ) z)).2.2
  have hd := (hbound (point (δ,ξ) z)).2.1
  have ha : ‖2*h.1*f (point (δ,ξ) z)‖≤2*‖h‖*C := by
    rw [norm_mul,norm_mul,show ‖(2:ℝ)‖=2 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le h) (by norm_num))
      hval (norm_nonneg _) (by positivity)
  have hb : ‖h.1 * fderiv ℝ f (point (δ,ξ) z) (point (δ,ξ) z)‖≤‖h‖*C := by
    rw [norm_mul]
    exact mul_le_mul (norm_fst_le h) hrad (norm_nonneg _) (norm_nonneg _)
  have hdv : ‖fderiv ℝ f (point (δ,ξ) z) h.2‖≤C*‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hd (norm_snd_le h) (norm_nonneg _) hC)
  rw [norm_mul,norm_neg,norm_pow,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
  calc
    _ ≤ δ⁻¹^3*(2*‖h‖*C+‖h‖*C+C*‖h‖) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ha hb)) hdv)) (by positivity)
    _ = (4*C/δ^3)*‖h‖ := by rw [inv_pow]; ring

/-- Actual bubble basis: one finite constant for every positive scale and centre. -/
theorem exists_basis_parameter_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_hδ : 0<δ) (ξ z : ℂ),
      ‖fderiv ℝ (fun p : Parameter =>
        PDELibNextR29.SmoothBubbleParameterSmooth.basisFamily i (p,z)) (δ,ξ)‖≤C/δ := by
  exact exists_profile_parameter_bound
    (PDELibNextR29.SmoothBubbleBasis.basis_smooth (by norm_num : (0:ℝ)<1) 0 i 1)
    (PDELibNextR29.SmoothBubbleBasis.basis_compact (by norm_num : (0:ℝ)<1) 0 i)

/-- Actual differentiated source: the parameter derivative costs δ⁻³. -/
theorem exists_bubble_source_parameter_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_hδ : 0<δ) (ξ z : ℂ),
      ‖fderiv ℝ (fun p : Parameter =>
        PDELibNextR29.SmoothBubbleParameterSmooth.sourceFamily i (p,z)) (δ,ξ)‖≤C/δ^3 := by
  exact exists_source_parameter_bound
    (f:=PDELibNextR29.SmoothBubbleSource.source (by norm_num : (0:ℝ)<1) 0 i)
    ((PDELibNextR29.SmoothBubbleSource.source_smooth (by norm_num : (0:ℝ)<1) 0 i).of_le (by simp))
    (PDELibNextR29.SmoothBubbleSource.source_compact (by norm_num : (0:ℝ)<1) 0 i)

end PDELibNextR30.ParameterDerivativeBoundsCompact
