import PDELibNextR11.Bubble.PhysicalTranslations
import PDELibNextR7.Bubble.MovingProjection

/-!
# Normalized physical dipoles are actual center derivatives of the bubble core

Original private PDELib R11 proofs, 2026. The scale factor is calculated rather
than suppressed: the center derivative is (2/delta) times the normalized dipole.
The core is the existing actual moving Liouville core. Mathlib elementary real
calculus is reused; all original attribution and private-use scope are retained.
This does not identify derivatives of the full harmonic projection.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR11.PhysicalJacobi
open PDELibNextR11.PhysicalTranslations
open PDELibNextR10.PhysicalOrthogonality (logRadius)
open PDELibNextR7.TranslationGreen (w)
open PDELibNextR7.MovingProjection (core sqDist)

theorem w_log {δ r : ℝ} (hδ : 0<δ) (hr : 0<r) :
    w (logRadius δ r)=2*δ*r/(δ^2+r^2) := by
  have he : Real.exp (Real.log (r/δ))=r/δ := Real.exp_log (div_pos hr hδ)
  have he2 : Real.exp (2*Real.log (r/δ))=(r/δ)^2 := by
    rw [show 2*Real.log (r/δ)=Real.log (r/δ)+Real.log (r/δ) by ring,Real.exp_add,he]
    ring
  unfold w logRadius PDELibBubble.Jacobi.z
  rw [he,he2]
  have H : δ^2+r^2≠0 := by positivity
  have K : (r/δ)^2+1≠0 := by positivity
  field_simp; ring

/-- The normalized dipole has a nonsingular rational representative at the center. -/
theorem dipole_rational {δ : ℝ} (hδ : 0<δ) (a z : ℂ) :
    dipole δ w a z=2*δ*dot a z/(δ^2+‖z‖^2) := by
  by_cases hz : z=0
  · subst z;simp [dipole,dot]
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  unfold dipole
  rw [w_log hδ hn]
  unfold dot
  field_simp

private theorem core_path (δ : ℝ) (ξ a z : ℂ) (s : ℝ) :
    core (δ^2) (ξ+(s:ℂ)*a) z=
      -2*Real.log (δ^2+(z.re-ξ.re-s*a.re)^2+(z.im-ξ.im-s*a.im)^2) := by
  unfold core sqDist
  rw [←Complex.normSq_eq_norm_sq]
  congr 2
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

/-- Actual directional differentiation in the moving center, including z=ξ. -/
theorem core_center_deriv {δ : ℝ} (hδ : 0<δ) (ξ a z : ℂ) :
    HasDerivAt (fun s : ℝ => core (δ^2) (ξ+(s:ℂ)*a) z)
      ((2/δ)*dipole δ w a (z-ξ)) 0 := by
  have hx : HasDerivAt (fun s : ℝ => z.re-ξ.re-s*a.re) (-a.re) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const a.re |>.const_sub (z.re-ξ.re)
  have hy : HasDerivAt (fun s : ℝ => z.im-ξ.im-s*a.im) (-a.im) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const a.im |>.const_sub (z.im-ξ.im)
  have H := (((hx.pow 2).const_add (δ^2)).add (hy.pow 2)).log
    (show δ^2+(z.re-ξ.re-0*a.re)^2+(z.im-ξ.im-0*a.im)^2≠0 by positivity)
  have HH := H.const_mul (-2)
  simp only [Pi.add_apply,Pi.pow_apply,zero_mul,sub_zero,Nat.cast_ofNat,
    show 2-1=1 from rfl,pow_one] at HH
  simp_rw [core_path]
  convert HH using 1
  rw [dipole_rational hδ]
  unfold dot
  rw [←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  field_simp
  ring

/-- Pairing against the actual center derivative, with its physical scale. -/
def coreDensity (δ : ℝ) (ξ a : ℂ) (v₀ v₁ : ℝ → ℝ) (z : ℂ) : ℝ :=
  PDELibNextR10.PhysicalOrthogonality.cutoffWeight δ (z-ξ)*
    deriv (fun s : ℝ => core (δ^2) (ξ+(s:ℂ)*a) z) 0*field δ v₀ v₁ (z-ξ)

theorem coreDensity_eq {δ : ℝ} (hδ : 0<δ) (ξ a : ℂ) (v₀ v₁ : ℝ → ℝ) (z : ℂ) :
    coreDensity δ ξ a v₀ v₁ z=(2/δ)*fieldDensity δ v₀ v₁ a (z-ξ) := by
  unfold coreDensity
  rw [(core_center_deriv hδ ξ a z).deriv]
  unfold fieldDensity
  ring

theorem coreDensity_integrable {δ : ℝ} (hδ : 0<δ) (ξ a : ℂ) {v₀ v₁ : ℝ → ℝ}
    (h₀ : Continuous v₀) (h₁ : Continuous v₁) : Integrable (coreDensity δ ξ a v₀ v₁) := by
  change Integrable (fun z => coreDensity δ ξ a v₀ v₁ z)
  simp_rw [coreDensity_eq hδ]
  exact ((fieldDensity_integrable hδ h₀ h₁ a).comp_sub_right ξ).const_mul (2/δ)

/-- Both independent actual corrections are orthogonal to every actual core
center derivative. This is not a statement about the projected bubble derivative. -/
theorem actual_center_moment_zero {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T)
    (ξ a : ℂ) {g₀ g₁ : ℝ → ℝ} (h₀ : Continuous g₀) (h₁ : Continuous g₁) :
    (∫ z : ℂ, coreDensity δ ξ a (PDELibNextR9.OrthogonalInverse.projected T g₀)
      (PDELibNextR9.OrthogonalInverse.projected T g₁) z)=0 := by
  simp_rw [coreDensity_eq hδ]
  rw [integral_const_mul,projected_field_area_zero hδ hT h₀ h₁ ξ a,mul_zero]

end PDELibNextR11.PhysicalJacobi
