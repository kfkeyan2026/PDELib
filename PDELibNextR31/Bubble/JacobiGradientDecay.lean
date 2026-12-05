import PDELibNextR30.Bubble.JacobiDefectModes

/-!
# Actual spatial derivative tails of the physical Jacobi modes

Original private PDELib R31 proofs by OpenAI Codex (contributor decay_r31).
These are norm estimates on the genuine Fréchet derivative, obtained from the
accepted rational derivative formulas and physical scaling. No derivative
bound is supplied as data. Preserve Mathlib and inherited PDELib authors and
license notices. Personal research use only; no external publication.
-/
noncomputable section
namespace PDELibNextR31.JacobiGradientDecay
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR29.SmoothBubbleBasis
open PDELibNextR30.JacobiDefectModes

/-- A direct operator-norm estimate in the genuine real tangent space of the plane. -/
theorem coordinate_norm_le (a b : ℝ) :
    ‖a • Complex.reCLM+b • Complex.imCLM‖≤|a|+|b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  intro v
  change ‖a*v.re+b*v.im‖≤(|a|+|b|)*‖v‖
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |a*v.re|+|b*v.im| := abs_add_le _ _
    _ = |a| *|v.re|+|b| *|v.im| := by rw [abs_mul,abs_mul]
    _ ≤ |a| *‖v‖+|b| *‖v‖ := add_le_add
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (abs_nonneg _))
    _ = _ := by ring

/-- The actual unit dilation derivative is O(r/(1+r²)²), including its centre. -/
theorem unit_dilation_gradient_bound (z : ℂ) :
    ‖fderiv ℝ (jacobi 1 0 0) z‖≤8*‖z‖/(1+‖z‖^2)^2 := by
  have he : jacobi 1 0 0 = -PDELibNextR27.ResonantDisk.mode := by
    funext w
    rw [jacobi_rational (by norm_num)]
    simp [PDELibNextR27.ResonantDisk.mode]
    ring
  rw [he,((PDELibNextR27.ResonantDisk.mode_fderiv z).neg).fderiv,norm_neg]
  unfold PDELibNextR27.ResonantDisk.modeGradient
  apply (coordinate_norm_le _ _).trans
  have hd : 0<(1+‖z‖^2)^2 := by positivity
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hd]
  norm_num only [abs_neg]
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have hr:=Complex.abs_re_le_norm z
  have hi:=Complex.abs_im_le_norm z
  nlinarith

/-- Actual unit translation derivatives, uniform over the two coordinate modes. -/
theorem translation_gradient_bound (a b : ℝ) (z : ℂ) :
    ‖translationGradient a b z‖≤10*(|a|+|b|)/(1+‖z‖^2) := by
  let A : ℝ := |a|+|b|
  let L : ℝ := a*z.re+b*z.im
  let d : ℝ := 1+‖z‖^2
  have hA : 0≤A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hd : 0<d := by dsimp [d]; positivity
  have hr:=Complex.abs_re_le_norm z
  have hi:=Complex.abs_im_le_norm z
  have hL : |L|≤A*‖z‖ := by
    calc
      _ ≤ |a*z.re|+|b*z.im| := abs_add_le _ _
      _ = |a| *|z.re|+|b| *|z.im| := by rw [abs_mul,abs_mul]
      _ ≤ |a| *‖z‖+|b| *‖z‖ := add_le_add
        (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
      _ = _ := by dsimp [A]; ring
  have hs (x y : ℝ) : |x-y|≤|x|+|y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  unfold translationGradient
  apply (coordinate_norm_le _ _).trans
  change |2*a/d-4*z.re*L/d^2|+|2*b/d-4*z.im*L/d^2|≤10*A/d
  calc
    _ ≤ (|2*a/d|+|4*z.re*L/d^2|)+(|2*b/d|+|4*z.im*L/d^2|) :=
      add_le_add (hs _ _) (hs _ _)
    _ = 2*A/d+4*(|z.re|+|z.im|)*|L|/d^2 := by
      simp only [abs_div,abs_mul,abs_of_pos hd,abs_of_nonneg (sq_nonneg d)]
      norm_num only
      dsimp [A]
      ring
    _ ≤ 2*A/d+8*A*‖z‖^2/d^2 := by
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ (sq_nonneg d)
      have hcoord : |z.re|+|z.im|≤2*‖z‖ := by linarith
      have hm := mul_le_mul hcoord hL (abs_nonneg L) (by positivity : 0≤2*‖z‖)
      nlinarith
    _ ≤ 2*A/d+8*A/d := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ (sq_pos_of_pos hd) hd).mpr
      have hgap : 0≤8*A*d*(d-‖z‖^2) := by
        have he : d-‖z‖^2=1 := by dsimp [d]; ring
        rw [he]
        positivity
      nlinarith
    _ = 10*A/d := by ring

/-- The two actual unit translations have a genuine derivative-norm bound. -/
theorem unit_translation_gradient_bound (i : Fin 3) (hi : i≠0) (z : ℂ) :
    ‖fderiv ℝ (jacobi 1 0 i) z‖≤10/(1+‖z‖^2) := by
  fin_cases i
  · exact (hi rfl).elim
  · change ‖fderiv ℝ (jacobi 1 0 1) z‖≤10/(1+‖z‖^2)
    have he : jacobi 1 0 1=translation 1 0 := by
      funext w
      rw [jacobi_rational (by norm_num)]
      simp [translation]
    rw [he,(translation_fderiv 1 0 z).fderiv]
    simpa using translation_gradient_bound 1 0 z
  · change ‖fderiv ℝ (jacobi 1 0 2) z‖≤10/(1+‖z‖^2)
    have he : jacobi 1 0 2=translation 0 1 := by
      funext w
      rw [jacobi_rational (by norm_num)]
      simp [translation]
    rw [he,(translation_fderiv 0 1 z).fderiv]
    simpa using translation_gradient_bound 0 1 z

/-- Chain rule in the physical spatial variable, including the moving centre. -/
theorem jacobi_fderiv_scaling_bound {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    ‖fderiv ℝ (jacobi δ ξ i) z‖≤
      δ⁻¹*‖fderiv ℝ (jacobi 1 0 i) (δ⁻¹ • (z-ξ))‖ := by
  have he : jacobi δ ξ i=fun x => jacobi 1 0 i (δ⁻¹ • (x-ξ)) :=
    funext fun x => PDELibNextR29.SmoothBubbleParameters.jacobi_scaling hδ ξ x i
  have hf : Differentiable ℝ (jacobi 1 0 i) :=
    (jacobi_smooth (by norm_num : (0:ℝ)<1) 0 i 1).differentiable (by norm_num)
  have hm := ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const ξ).const_smul δ⁻¹
  have hd := (hf (δ⁻¹ • (z-ξ))).hasFDerivAt.comp z hm
  change HasFDerivAt (fun x : ℂ => jacobi 1 0 i (δ⁻¹ • (x-ξ))) _ z at hd
  rw [he,hd.fderiv]
  calc
    _ ≤ ‖fderiv ℝ (jacobi 1 0 i) (δ⁻¹ • (z-ξ))‖*
        ‖δ⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by
      rw [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hδ),mul_one,mul_comm]

/-- Genuine translation derivative bound across all scales and centres. -/
theorem translation_gradient_bound_scaled {δ : ℝ} (hδ : 0<δ)
    (ξ z : ℂ) (i : Fin 3) (hi : i≠0) :
    ‖fderiv ℝ (jacobi δ ξ i) z‖≤10*δ/(δ^2+‖z-ξ‖^2) := by
  apply (jacobi_fderiv_scaling_bound hδ ξ z i).trans
  calc
    _ ≤ δ⁻¹*(10/(1+‖δ⁻¹ • (z-ξ)‖^2)) := mul_le_mul_of_nonneg_left
      (unit_translation_gradient_bound i hi _) (inv_nonneg.mpr hδ.le)
    _ = _ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
      have hd : δ≠0 := hδ.ne'
      have hd1 : 1+(δ⁻¹*‖z-ξ‖)^2≠0 := by positivity
      have hd2 : δ^2+‖z-ξ‖^2≠0 := by positivity
      field_simp

/-- Translation spatial derivatives decay at the inverse-square radius rate. -/
theorem translation_gradient_tail {δ : ℝ} (hδ : 0<δ)
    (ξ z : ℂ) (i : Fin 3) (hi : i≠0) (hr : 0<‖z-ξ‖) :
    ‖fderiv ℝ (jacobi δ ξ i) z‖≤10*δ/‖z-ξ‖^2 := by
  apply (translation_gradient_bound_scaled hδ ξ z i hi).trans
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr)
  nlinarith [sq_nonneg δ]

/-- Actual dilation spatial derivatives retain the stronger squared-scale factor. -/
theorem dilation_gradient_bound_scaled {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    ‖fderiv ℝ (jacobi δ ξ 0) z‖≤8*δ^2*‖z-ξ‖/(δ^2+‖z-ξ‖^2)^2 := by
  apply (jacobi_fderiv_scaling_bound hδ ξ z 0).trans
  calc
    _ ≤ δ⁻¹*(8*‖δ⁻¹ • (z-ξ)‖/(1+‖δ⁻¹ • (z-ξ)‖^2)^2) :=
      mul_le_mul_of_nonneg_left (unit_dilation_gradient_bound _) (inv_nonneg.mpr hδ.le)
    _ = _ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
      have hd : δ≠0 := hδ.ne'
      have hd1 : 1+(δ⁻¹*‖z-ξ‖)^2≠0 := by positivity
      have hd2 : δ^2+‖z-ξ‖^2≠0 := by positivity
      field_simp

/-- The true scale-mode derivative decays cubically in the spatial radius. -/
theorem dilation_gradient_tail {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ)
    (hr : 0<‖z-ξ‖) :
    ‖fderiv ℝ (jacobi δ ξ 0) z‖≤8*δ^2/‖z-ξ‖^3 := by
  apply (dilation_gradient_bound_scaled hδ ξ z).trans
  have hp : 0<δ^2+‖z-ξ‖^2 := by positivity
  calc
    _ ≤ 8*δ^2*‖z-ξ‖/(‖z-ξ‖^2)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (sq_pos_of_pos hr))
      have hle : ‖z-ξ‖^2≤δ^2+‖z-ξ‖^2 := by nlinarith [sq_nonneg δ]
      exact pow_le_pow_left₀ (sq_nonneg _) hle 2
    _ = _ := by field_simp

end PDELibNextR31.JacobiGradientDecay
