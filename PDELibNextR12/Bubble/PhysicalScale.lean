import PDELibNextR11.Bubble.PhysicalJacobi
import PDELibNextR7.Bubble.ProjectionResidual

/-!
# The actual physical dilation mode and its normalization

Original private PDELib R12 proofs, 2026. The rational mode extends across the
bubble centre with value -1. The existing core excludes log(8 delta^2), whereas
the existing wholeBubble includes it, so their scale derivatives differ by
2/delta. Both formulas are proved, rather than identifying the two objects.
Inherited PDELib authors and Mathlib calculus provenance are retained for
personal research use. No derivative of the full harmonic projection is claimed.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR12.PhysicalScale
open PDELibNextR7.MovingProjection (core sqDist)
open PDELibNextR7.MovingProjection (wholeBubble)
open PDELibNextR10.PhysicalOrthogonality (logRadius)

/-- The nonsingular physical scale Jacobi mode, including its centre value. -/
def mode (δ : ℝ) (z : ℂ) : ℝ := (‖z‖^2-δ^2)/(δ^2+‖z‖^2)

theorem mode_zero {δ : ℝ} (hδ : 0<δ) : mode δ 0 = -1 := by
  simp only [mode,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub,add_zero]
  exact neg_div_self (pow_ne_zero 2 hδ.ne')

theorem mode_continuous {δ : ℝ} (hδ : 0<δ) : Continuous (mode δ) := by
  unfold mode
  exact ((continuous_norm.pow 2).sub continuous_const).div
    (continuous_const.add (continuous_norm.pow 2)) (fun z => by positivity)

theorem mode_abs_le {δ : ℝ} (hδ : 0<δ) (z : ℂ) : |mode δ z|≤1 := by
  have hd : 0<δ^2+‖z‖^2 := by positivity
  unfold mode
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg ‖z‖]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg δ]

theorem mode_log {δ : ℝ} (hδ : 0<δ) {x : ℂ} (hx : x≠0) :
    mode δ x=PDELibBubble.Jacobi.z (logRadius δ ‖x‖) := by
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  have H : Real.exp (2*Real.log (‖x‖/δ))=(‖x‖/δ)^2 := by
    rw [show 2*Real.log (‖x‖/δ)=Real.log (‖x‖/δ)+Real.log (‖x‖/δ) by ring,
      Real.exp_add,Real.exp_log (div_pos hr hδ)]
    ring
  unfold mode PDELibBubble.Jacobi.z logRadius
  rw [H]
  field_simp
  ring

/-- Differentiating the existing unnormalized core in the positive radius. -/
theorem core_radius_deriv {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    HasDerivAt (fun s : ℝ => core (s^2) ξ x)
      ((2/δ)*(mode δ (x-ξ)-1)) δ := by
  have H := (((hasDerivAt_id δ).pow 2).add_const (sqDist ξ x)).log
    (show δ^2+sqDist ξ x≠0 by unfold sqDist;positivity)
  have D := H.const_mul (-2)
  simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,mul_one] at D
  unfold core
  convert D using 1
  unfold mode sqDist
  field_simp [hδ.ne']
  ring

/-- The actual normalized whole bubble has precisely the scale Jacobi derivative. -/
theorem whole_radius_deriv {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    HasDerivAt (fun s : ℝ => wholeBubble (s^2) ξ x)
      ((2/δ)*mode δ (x-ξ)) δ := by
  have N := (((hasDerivAt_id δ).pow 2).const_mul 8).log
    (show (8:ℝ)*δ^2≠0 by positivity)
  simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,mul_one] at N
  have D := N.add (core_radius_deriv hδ ξ x)
  unfold wholeBubble
  convert D using 1
  field_simp [hδ.ne']
  ring

/-- Logarithmic scale changes have no residual normalization factor. -/
theorem whole_logscale_deriv {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    HasDerivAt (fun s : ℝ => wholeBubble ((δ*Real.exp s)^2) ξ x)
      (2*mode δ (x-ξ)) 0 := by
  have E : HasDerivAt (fun s : ℝ => δ*Real.exp s) δ 0 := by
    simpa using (Real.hasDerivAt_exp (0:ℝ)).const_mul δ
  have W : HasDerivAt (fun s : ℝ => wholeBubble (s^2) ξ x)
      ((2/δ)*mode δ (x-ξ)) (δ*Real.exp 0) := by simpa using whole_radius_deriv hδ ξ x
  have D := W.comp 0 E
  convert D using 1
  · rfl
  · field_simp [hδ.ne']

/-- The corresponding logarithmic derivative of core differs by the constant 2. -/
theorem core_logscale_deriv {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    HasDerivAt (fun s : ℝ => core ((δ*Real.exp s)^2) ξ x)
      (2*(mode δ (x-ξ)-1)) 0 := by
  have E : HasDerivAt (fun s : ℝ => δ*Real.exp s) δ 0 := by
    simpa using (Real.hasDerivAt_exp (0:ℝ)).const_mul δ
  have W : HasDerivAt (fun s : ℝ => core (s^2) ξ x)
      ((2/δ)*(mode δ (x-ξ)-1)) (δ*Real.exp 0) := by simpa using core_radius_deriv hδ ξ x
  have D := W.comp 0 E
  convert D using 1
  · rfl
  · field_simp [hδ.ne']

theorem whole_center_logscale {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    deriv (fun s : ℝ => wholeBubble ((δ*Real.exp s)^2) ξ ξ) 0 = -2 := by
  rw [(whole_logscale_deriv hδ ξ ξ).deriv,sub_self,mode_zero hδ]
  ring

theorem core_center_logscale {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    deriv (fun s : ℝ => core ((δ*Real.exp s)^2) ξ ξ) 0 = -4 := by
  rw [(core_logscale_deriv hδ ξ ξ).deriv,sub_self,mode_zero hδ]
  ring

/-- The cylinder representative is an actual homogeneous Jacobi solution. -/
theorem radial_equation (t : ℝ) :
    deriv (deriv PDELibBubble.Jacobi.z) t+
      2*PDELibBubble.Jacobi.p t*PDELibBubble.Jacobi.z t=0 := by
  rw [show deriv PDELibBubble.Jacobi.z=PDELibBubble.Jacobi.p from
    funext fun s => (PDELibBubble.Jacobi.dz s).deriv,
    (PDELibBubble.Jacobi.dp t).deriv]
  ring

end PDELibNextR12.PhysicalScale
