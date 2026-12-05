import PDELibNextR29.Bubble.SmoothBubbleBasis
import PDELibNextR29.Bubble.SmoothBubbleScaling

/-!
# Fixed-profile identities for the actual smooth bubble section

Original private PDELib R29 proofs by OpenAI Codex (contributor smooth_parameters_r29).
We identify the actual canonical smooth bump and the accepted physical Jacobi
modes with one fixed profile under translation and dilation. All normalizations
are proved from their actual definitions. Mathlib bump and derivative APIs,
and inherited PDELib/DifferentialGeometry source credits, remain in force.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set InnerProductSpace
namespace PDELibNextR29.SmoothBubbleParameters
open SmoothBubbleBasis
open PDELibNextR28.BubbleMomentModes (jacobi)

theorem dipole_scaling {δ : ℝ} (hδ : 0<δ) (a y : ℂ) :
    PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w a y =
      PDELibNextR11.PhysicalTranslations.dipole 1 PDELibNextR7.TranslationGreen.w a (δ⁻¹ • y) := by
  rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ,
    PDELibNextR11.PhysicalJacobi.dipole_rational (by norm_num : (0:ℝ)<1)]
  have hn : ‖δ⁻¹ • y‖^2=δ⁻¹^2*‖y‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),mul_pow]
  have hd : PDELibNextR11.PhysicalTranslations.dot a (δ⁻¹ • y)=
      δ⁻¹*PDELibNextR11.PhysicalTranslations.dot a y := by
    simp only [PDELibNextR11.PhysicalTranslations.dot,Complex.smul_re,Complex.smul_im]
    ring
  rw [hn,hd]
  have hden : δ^2+‖y‖^2≠0 := by positivity
  have hden1 : 1+δ⁻¹^2*‖y‖^2≠0 := by positivity
  simp only [one_pow,mul_one]
  field_simp

theorem jacobi_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    jacobi δ ξ i z = jacobi 1 0 i (δ⁻¹ • (z-ξ)) := by
  fin_cases i
  · change (‖z-ξ‖^2-δ^2)/(δ^2+‖z-ξ‖^2)=
      (‖δ⁻¹ • (z-ξ)-0‖^2-1^2)/(1^2+‖δ⁻¹ • (z-ξ)-0‖^2)
    simp only [sub_zero,one_pow]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),mul_pow]
    have hden : δ^2+‖z-ξ‖^2≠0 := by positivity
    have hden1 : 1+δ⁻¹^2*‖z-ξ‖^2≠0 := by positivity
    field_simp
  · change PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w 1 (z-ξ) =
      PDELibNextR11.PhysicalTranslations.dipole 1 PDELibNextR7.TranslationGreen.w 1
        (δ⁻¹ • (z-ξ)-0)
    simpa only [sub_zero] using
      dipole_scaling hδ 1 (z-ξ)
  · change PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w Complex.I (z-ξ) =
      PDELibNextR11.PhysicalTranslations.dipole 1 PDELibNextR7.TranslationGreen.w Complex.I
        (δ⁻¹ • (z-ξ)-0)
    simpa only [sub_zero] using
      dipole_scaling hδ Complex.I (z-ξ)

theorem cutoff_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    cutoff hδ ξ z = cutoff (by norm_num : (0:ℝ)<1) 0 (δ⁻¹ • (z-ξ)) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  have he : Real.exp (1:ℝ)≠0 := (Real.exp_pos _).ne'
  have hd : δ≠0 := hδ.ne'
  simp only [cutoff,one_mul,sub_zero]
  have hr : 2*(δ*Real.exp 1)/(δ*Real.exp 1)=(2:ℝ) := by field_simp
  have hr1 : 2*Real.exp 1/Real.exp 1=(2:ℝ) := by field_simp
  rw [hr,hr1,smul_smul,mul_inv_rev]

/-- Actual basis equals a fixed smooth compact profile at the rescaled point. -/
theorem basis_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    basis hδ ξ i z = basis (by norm_num : (0:ℝ)<1) 0 i (δ⁻¹ • (z-ξ)) := by
  rw [basis,cutoff_scaling hδ,jacobi_scaling hδ]
  rfl

/-- Exact source scaling is a consequence of the actual basis identity. -/
theorem source_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    -Laplacian.laplacian (basis hδ ξ i) z =
      δ⁻¹^2 * (-Laplacian.laplacian
        (basis (by norm_num : (0:ℝ)<1) 0 i) (δ⁻¹ • (z-ξ))) := by
  have hb : basis hδ ξ i = SmoothBubbleScaling.rescale δ ξ
      (basis (by norm_num : (0:ℝ)<1) 0 i) := funext (fun z => basis_scaling hδ ξ z i)
  rw [hb]
  exact SmoothBubbleScaling.source_rescale
    (basis_smooth (by norm_num : (0:ℝ)<1) 0 i 2) δ ξ z

/-- A finite constant is obtained from the actual compact profile source.
The same constant works at every positive scale and every moving centre. -/
theorem exists_source_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ z : ℂ),
      ‖-Laplacian.laplacian (basis hδ ξ i) z‖≤C/δ^2 := by
  obtain ⟨C,hC,hbound⟩ := SmoothBubbleScaling.exists_uniform_scaled_source_bound
    (basis_smooth (by norm_num : (0:ℝ)<1) 0 i 2)
    (basis_compact (by norm_num : (0:ℝ)<1) 0 i)
  refine ⟨C,hC,?_⟩
  intro δ hδ ξ z
  have hb : basis hδ ξ i = SmoothBubbleScaling.rescale δ ξ
      (basis (by norm_num : (0:ℝ)<1) 0 i) := funext (fun z => basis_scaling hδ ξ z i)
  rw [hb]
  exact hbound δ ξ z

/-- One actual bound controls all three smooth physical source profiles. -/
theorem exists_common_source_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3),
      ‖-Laplacian.laplacian (basis hδ ξ i) z‖≤C/δ^2 := by
  choose C hC hbound using exists_source_bound
  refine ⟨∑ i : Fin 3,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro δ hδ ξ z i
  exact (hbound i δ hδ ξ z).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (sq_nonneg δ))

abbrev PositiveParameter := {p : ℝ × ℂ // 0<p.1}

/-- Translation and dilation of the actual fixed profile are jointly continuous. -/
theorem rescaledPoint_continuous : Continuous
    (fun q : PositiveParameter × ℂ => q.1.val.1⁻¹ • (q.2-q.1.val.2)) := by
  have hd : Continuous (fun q : PositiveParameter × ℂ => q.1.val.1) := by fun_prop
  exact (hd.inv₀ (fun q => q.1.property.ne')).smul (by fun_prop)

theorem basis_joint_continuous (i : Fin 3) : Continuous
    (fun q : PositiveParameter × ℂ => basis q.1.property q.1.val.2 i q.2) := by
  have h := (basis_continuous (by norm_num : (0:ℝ)<1) 0 i).comp
    rescaledPoint_continuous
  convert h using 1
  funext q
  exact basis_scaling q.1.property q.1.val.2 q.2 i

/-- Continuity here is proved for the actual differentiated source, using its
exact scaling identity and the fixed profile's C∞ regularity. -/
theorem source_joint_continuous (i : Fin 3) : Continuous
    (fun q : PositiveParameter × ℂ =>
      -Laplacian.laplacian (basis q.1.property q.1.val.2 i) q.2) := by
  have hd : Continuous (fun q : PositiveParameter × ℂ => q.1.val.1) := by fun_prop
  have hc := ((PDELib.External.DifferentialGeometry.Analysis.continuous_laplacian_complex
    (basis_smooth (by norm_num : (0:ℝ)<1) 0 i 2)).neg).comp rescaledPoint_continuous
  have h := ((hd.inv₀ (fun q => q.1.property.ne')).pow 2).mul hc
  convert h using 1
  funext q
  exact source_scaling q.1.property q.1.val.2 q.2 i

end PDELibNextR29.SmoothBubbleParameters
