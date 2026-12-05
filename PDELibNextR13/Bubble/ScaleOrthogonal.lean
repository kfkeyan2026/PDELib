import PDELibNextR13.Bubble.ScaleResolvent

/-!
# Constructed solution-orthogonal augmented scale inverse

Original private PDELib R13 proofs, 2026. Starting with the R12 source-projected
bounded inverse U, subtract its actual solution moment divided by the explicit
response moment. The denominator is proved negative for a stated large-radius
threshold. The result has zero outer trace and zero solution scale moment,
solves the actual augmented radial equation, and has a finite actual inner limit.
Its source moment is not asserted to vanish. All inherited authorship is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.ScaleOrthogonal
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total center zeroTrace)
open PDELibNextR12
open ScaleSource (source gram sourceSize)
open ScaleResolvent

/-- Actual correction coefficient enforcing solution orthogonality. -/
def correction (T : ℝ) (g : ℝ → ℝ) := moment (ScaleSource.solution T g)/denominator T

def multiplier (T : ℝ) (g : ℝ → ℝ) := ScaleSource.coefficient T g+correction T g

def solution (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  ScaleSource.solution T g t-correction T g*response T t

theorem solution_continuous (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (solution T g) :=
  (zeroTrace_continuous T (ScaleSource.project_continuous T hg)).sub
    (continuous_const.mul (response_continuous T))

theorem moment_sub {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    moment (u-v)=moment u-moment v := by
  unfold moment prim
  simp only [Pi.sub_apply,mul_sub]
  exact intervalIntegral.integral_sub
    ((ScaleSource.source_continuous.mul hu).intervalIntegrable _ _)
    ((ScaleSource.source_continuous.mul hv).intervalIntegrable _ _)

/-- The solution moment, not the source moment, is zero. -/
theorem solution_orthogonal {T : ℝ} (hT : threshold≤T) {g : ℝ → ℝ}
    (hg : Continuous g) : moment (solution T g)=0 := by
  have E : solution T g=ScaleSource.solution T g-(fun t => correction T g*response T t) := rfl
  rw [E,moment_sub (show Continuous (ScaleSource.solution T g) from zeroTrace_continuous T (ScaleSource.project_continuous T hg))
    (show Continuous (fun t => correction T g*response T t) from
      continuous_const.mul (response_continuous T)),moment_const_mul]
  change moment (ScaleSource.solution T g)-correction T g*denominator T=0
  unfold correction
  field_simp [denominator_ne hT]
  ring

/-- An explicit derivative of the actual half-line Green inverse. -/
def inverseSlope (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  slope T g t+k t*total T (z*g)-p t*total T (h*g)-(center T g T/z T)*p t

theorem inverse_hasDeriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (zeroTrace T g) (inverseSlope T g t) t :=
  ((((dgreen T t hg).add ((dh t).mul_const _)).sub ((dz t).mul_const _)).sub
    ((dz t).const_mul _))

theorem slope_hasDeriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (inverseSlope T g) (g t-2*p t*zeroTrace T g t) t := by
  have H := ((((dslope T t hg).add ((dk t).mul_const (total T (z*g)))).sub
    ((dp t).mul_const (total T (h*g)))).sub ((dp t).const_mul (center T g T/z T)))
  convert H using 1
  · rfl
  · unfold zeroTrace PDELibBubble.HalfLine.center
    ring

theorem solution_hasDeriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (solution T g)
      (inverseSlope T (ScaleSource.project T g) t-correction T g*inverseSlope T source t) t :=
  (inverse_hasDeriv T t (ScaleSource.project_continuous T hg)).sub
    ((inverse_hasDeriv T t ScaleSource.source_continuous).const_mul _)

/-- Actual radial PDE with its constructed multiplier and compact scale source. -/
theorem solution_equation (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (solution T g)) t+2*p t*solution T g t=g t-multiplier T g*source t := by
  have E : deriv (solution T g)=(fun t => inverseSlope T (ScaleSource.project T g) t-
      correction T g*inverseSlope T source t) := funext (fun t => (solution_hasDeriv T t hg).deriv)
  have H : HasDerivAt (fun t => inverseSlope T (ScaleSource.project T g) t-
      correction T g*inverseSlope T source t)
      ((ScaleSource.project T g t-2*p t*zeroTrace T (ScaleSource.project T g) t)-
        correction T g*(source t-2*p t*zeroTrace T source t)) t :=
    (slope_hasDeriv T t (ScaleSource.project_continuous T hg)).sub
      ((slope_hasDeriv T t ScaleSource.source_continuous).const_mul (correction T g))
  rw [E,H.deriv]
  unfold solution multiplier response ScaleSource.solution ScaleSource.project
  ring

theorem solution_trace {T : ℝ} (hT : threshold≤T) (g : ℝ → ℝ) : solution T g T=0 := by
  have Z : z T≠0 := (ScaleSource.z_pos (by linarith [threshold_ge_eight])).ne'
  unfold solution response
  rw [ScaleSource.solution_trace T g Z,PDELibBubble.HalfLine.boundary T source Z]
  ring

def innerValue (T : ℝ) (g : ℝ → ℝ) :=
  ScaleInner.innerValue T g-correction T g*(center T source T/z T)

/-- Finite actual center value; it need not be zero. -/
theorem solution_inner_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    Tendsto (solution T g) atBot (𝓝 (innerValue T g)) :=
  (ScaleInner.solution_inner_limit hg hi).sub
    ((ScaleInner.zeroTrace_inner_limit ScaleSource.source_continuous
      (ScaleSource.source_integrable T)).const_mul (correction T g))

end PDELibNextR13.ScaleOrthogonal
