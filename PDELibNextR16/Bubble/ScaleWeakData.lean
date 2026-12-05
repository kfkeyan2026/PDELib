import PDELibNextR13.Bubble.ScaleCartesian
import PDELibNextR14.Bubble.PhysicalSourceCenter

/-!
# Actual radial scale field and its continuous physical forcing

Original private PDELib R16 implementation by OpenAI Codex, 2026. The R13
solution-orthogonal scale inverse is retained, including its actual nonzero
center value and constructed multiplier. The physical load is the true angular
mean minus the actual compact Jacobi source; no weak PDE is assumed here.
Inherited PDELib, DifferentialGeometry and Mathlib authorship is retained.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PDELibNextR16.ScaleWeakData
open PDELibNextR13
open PDELibNextR12
open PDELibNextR14.PhysicalSourceCenter
open PDELibNextR13.PolarDifferential PDELibNextR13.PolarSupport
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight)
open PDELibNextR10.PhysicalSupport (cutoffWeight_continuous)

/-- The genuine orthogonal radial Green response is twice continuously differentiable. -/
theorem solution_contDiff (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (ScaleOrthogonal.solution T g) := by
  let v' := fun t => ScaleOrthogonal.inverseSlope T (ScaleSource.project T g) t-
    ScaleOrthogonal.correction T g*ScaleOrthogonal.inverseSlope T ScaleSource.source t
  have E : deriv (ScaleOrthogonal.solution T g)=v' :=
    funext fun t => (ScaleOrthogonal.solution_hasDeriv T t hg).deriv
  have D (t : ℝ) : HasDerivAt v'
      ((ScaleSource.project T g t-2*PDELibBubble.Jacobi.p t*
          PDELibBubble.HalfLine.zeroTrace T (ScaleSource.project T g) t)-
        ScaleOrthogonal.correction T g*(ScaleSource.source t-2*PDELibBubble.Jacobi.p t*
          PDELibBubble.HalfLine.zeroTrace T ScaleSource.source t)) t :=
    (ScaleOrthogonal.slope_hasDeriv T t (ScaleSource.project_continuous T hg)).sub
      ((ScaleOrthogonal.slope_hasDeriv T t ScaleSource.source_continuous).const_mul _)
  have EE : deriv v'=fun t =>
      g t-ScaleOrthogonal.multiplier T g*ScaleSource.source t-
        2*PDELibBubble.Jacobi.p t*ScaleOrthogonal.solution T g t := by
    funext t
    have H := ScaleOrthogonal.solution_equation T t hg
    rw [E] at H
    linarith
  have cp : Continuous PDELibBubble.Jacobi.p := by
    unfold PDELibBubble.Jacobi.p
    exact continuous_const.sub (PDELibBubble.Jacobi.cz.pow 2)
  have C : ContDiff ℝ 1 v' := contDiff_one_iff_deriv.mpr
    ⟨fun t => (D t).differentiableAt,by
      rw [EE]
      exact (hg.sub (continuous_const.mul ScaleSource.source_continuous)).sub
        ((continuous_const.mul cp).mul (ScaleOrthogonal.solution_continuous T hg))⟩
  change ContDiff ℝ ((1:ℕ∞ω)+1) (ScaleOrthogonal.solution T g)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (ScaleOrthogonal.solution_hasDeriv T t hg).differentiableAt,by simp,?_⟩
  rw [E]
  exact C

/-- The actual compact physical scale correction, continuously zero near the center. -/
def correctionSource (δ : ℝ) (ξ x : ℂ) : ℝ :=
  cutoffWeight δ (x-ξ)*PhysicalScale.mode δ (x-ξ)

theorem correctionSource_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (correctionSource δ ξ) :=
  ((cutoffWeight_continuous hδ).mul (PhysicalScale.mode_continuous hδ)).comp
    (continuous_id.sub continuous_const)

@[simp] theorem correctionSource_center (δ : ℝ) (ξ : ℂ) : correctionSource δ ξ ξ=0 := by
  simp [correctionSource]

/-- The unweighted physical mean is defined at the center by its real angular integral. -/
def source (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (c : ℝ) (x : ℂ) : ℝ :=
  radiusCoefficient ξ F (fun _ => 1) ‖x-ξ‖/2-c*correctionSource δ ξ x

theorem source_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {F : ℂ → ℝ}
    (hF : Continuous F) (c : ℝ) : Continuous (source δ ξ F c) :=
  (((radiusCoefficient_continuous ξ hF continuous_const).comp
    (continuous_id.sub continuous_const).norm).div_const 2).sub
    (continuous_const.mul (correctionSource_continuous hδ ξ))

@[simp] theorem source_center (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (c : ℝ) :
    source δ ξ F c ξ=F ξ := by
  simp only [source,sub_self,norm_zero,radiusCoefficient_zero_mean,
    correctionSource_center,mul_zero,sub_zero]
  ring

/-- Exact radial pullback of the same field, without a principal-angle seam. -/
theorem field_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ)
    (t θ : ℝ) : ScaleCartesian.field δ ξ T g (point δ ξ t θ)=
      ScaleOrthogonal.solution T g t := by
  have hn : point δ ξ t θ≠ξ := by
    intro he
    have hp := point_distance hδ ξ t θ
    rw [he,sub_self,norm_zero] at hp
    exact (ne_of_gt (mul_pos hδ (Real.exp_pos t))) hp.symm
  rw [ScaleCartesian.field_off_center δ ξ T g hn,point_distance hδ,
    mul_div_cancel_left₀ (Real.exp t) hδ.ne',Real.log_exp]

/-- The full physical compact source includes precisely the radial Jacobian factor. -/
theorem correctionSource_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    (δ*Real.exp t)^2*correctionSource δ ξ (point δ ξ t θ)=ScaleSource.source t := by
  have hn : point δ ξ t θ-ξ≠0 := by
    apply norm_ne_zero_iff.mp
    rw [point_distance hδ]
    exact (mul_pos hδ (Real.exp_pos t)).ne'
  rw [correctionSource,PhysicalScale.mode_log hδ hn]
  unfold cutoffWeight PDELibNextR10.PhysicalOrthogonality.logRadius
  rw [point_distance hδ,mul_div_cancel_left₀ (Real.exp t) hδ.ne',Real.log_exp]
  unfold ScaleSource.source
  field_simp

/-- The actual angular mean and compact correction pull back to the existing radial RHS. -/
theorem source_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ)
    (c t θ : ℝ) :
    (δ*Real.exp t)^2*source δ ξ F c (point δ ξ t θ)=
      PDELibNextR8.FourierSource.angularSource δ ξ F (fun _ => 1) t/2-
        c*ScaleSource.source t := by
  unfold source
  rw [point_distance hδ,angularSource_radius]
  have H := correctionSource_pullback hδ ξ t θ
  linear_combination -c*H

end PDELibNextR16.ScaleWeakData
