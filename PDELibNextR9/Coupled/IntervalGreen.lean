import PDELibNextR8.Coupled.SpatialWeight
import PDELibBubble.Jacobi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An actual Dirichlet inverse preserving a boundary-degenerate weight

Original private PDELib proofs, 2026. We reuse mathlib's interval integral FTC
and R8's background-relative Banach spaces. This is an actual one-dimensional
elliptic inverse on (0,1), not an assumed abstract block operator. The result
bridges physical Dirichlet boundary behavior to the relative weighted space.
It is not a general-domain or concentrating Lane--Emden inverse theorem.
-/
noncomputable section
open Real Set MeasureTheory BoundedContinuousFunction
namespace PDELibNextR9.Coupled.IntervalGreen
open PDELibBubble.Jacobi (prim dprim)
open PDELibNextR8.Coupled.SpatialWeight
open PDELibNextR7.Coupled (Functions)

abbrev Interval := Ioo (0:ℝ) 1

def background : Background Interval where
  value x := x.val*(1-x.val)
  positive x := mul_pos x.property.1 (sub_pos.mpr x.property.2)
  continuous := continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)

def leftMoment (f : ℝ → ℝ) (x : ℝ) := prim 0 (fun t => t*f t) x
def rightMoment (f : ℝ → ℝ) (x : ℝ) := ∫ t in x..1, (1-t)*f t

def green (f : ℝ → ℝ) (x : ℝ) := (1-x)*leftMoment f x+x*rightMoment f x

def slope (f : ℝ → ℝ) (x : ℝ) := -leftMoment f x+rightMoment f x

theorem leftMoment_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (leftMoment f) (x*f x) x := dprim 0 x (continuous_id.mul hf)

theorem rightMoment_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (rightMoment f) (-(1-x)*f x) x := by
  have H := (dprim 1 x (g := fun t => (1-t)*f t) ((continuous_const.sub continuous_id).mul hf)).neg
  convert H using 1
  · funext y
    exact intervalIntegral.integral_symm 1 y (f := fun t : ℝ => (1-t)*f t)
  · ring

theorem green_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (green f) (slope f x) x := by
  convert (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).mul (leftMoment_deriv hf x)).add
    ((hasDerivAt_id x).mul (rightMoment_deriv hf x)) using 1
  · rfl
  · simp only [slope,Pi.sub_apply,id_eq]
    ring

theorem slope_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (slope f) (-f x) x := by
  convert (leftMoment_deriv hf x).neg.add (rightMoment_deriv hf x) using 1
  · rfl
  · ring

/-- Actual classical differential equation, with no solver as a premise. -/
theorem equation {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    -deriv (deriv (green f)) x=f x := by
  rw [show deriv (green f)=slope f from funext fun x => (green_deriv hf x).deriv,
    (slope_deriv hf x).deriv]
  ring

@[simp] theorem trace_zero (f : ℝ → ℝ) : green f 0=0 := by
  simp [green,leftMoment,prim]

@[simp] theorem trace_one (f : ℝ → ℝ) : green f 1=0 := by
  simp [green,rightMoment]

theorem green_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (green f) :=
  continuous_iff_continuousAt.mpr fun x => (green_deriv hf x).continuousAt

theorem leftMoment_bound {f : ℝ → ℝ} (hf : Continuous f) {M x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hb : ∀ t∈Icc (0:ℝ) 1, |f t|≤M) :
    |leftMoment f x|≤M*x^2/2 := by
  have hc : Continuous (fun t => t*f t) := continuous_id.mul hf
  calc
    |leftMoment f x| ≤ ∫ t in (0:ℝ)..x, |t*f t| := intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ t in (0:ℝ)..x, M*t := by
      apply intervalIntegral.integral_mono_on hx.1 (hc.abs.intervalIntegrable _ _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      intro t ht
      rw [abs_mul,abs_of_nonneg ht.1]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb t ⟨ht.1,ht.2.trans hx.2⟩) ht.1
    _ = M*x^2/2 := by rw [intervalIntegral.integral_const_mul,integral_id]; ring

theorem rightMoment_bound {f : ℝ → ℝ} (hf : Continuous f) {M x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hb : ∀ t∈Icc (0:ℝ) 1, |f t|≤M) :
    |rightMoment f x|≤M*(1-x)^2/2 := by
  have hc : Continuous (fun t => (1-t)*f t) := (continuous_const.sub continuous_id).mul hf
  calc
    |rightMoment f x| ≤ ∫ t in x..(1:ℝ), |(1-t)*f t| := intervalIntegral.abs_integral_le_integral_abs hx.2
    _ ≤ ∫ t in x..(1:ℝ), M*(1-t) := by
      apply intervalIntegral.integral_mono_on hx.2 (hc.abs.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      intro t ht
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb t ⟨hx.1.trans ht.1,ht.2⟩) (sub_nonneg.mpr ht.2)
    _ = M*(1-x)^2/2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => t) (continuous_const.intervalIntegrable _ _)
          (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring

/-- Boundary decay follows from the actual Green formula, uniformly in f. -/
theorem weighted_bound {f : ℝ → ℝ} (hf : Continuous f) {M x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hb : ∀ t∈Icc (0:ℝ) 1, |f t|≤M) :
    |green f x|≤(M/2)*(x*(1-x)) := by
  have A := leftMoment_bound hf hx hb
  have B := rightMoment_bound hf hx hb
  unfold green
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  calc
    (1-x)*|leftMoment f x|+x*|rightMoment f x| ≤
        (1-x)*(M*x^2/2)+x*(M*(1-x)^2/2) :=
      add_le_add (mul_le_mul_of_nonneg_left A (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left B hx.1)
    _ = _ := by ring

/-- The relative correction is bounded and continuous, despite the vanishing
weight at both ends. -/
def relative (f : ℝ →ᵇ ℝ) : Functions Interval :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Interval => green f x/(x.val*(1-x.val)))
    (((green_continuous f.continuous).comp continuous_subtype_val).div
      background.continuous (fun x => (background.positive x).ne'))
    (‖f‖/2) (fun x => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0<x.val*(1-x.val) from background.positive x)]
      apply (div_le_iff₀ (background.positive x)).mpr
      exact weighted_bound f.continuous ⟨x.property.1.le,x.property.2.le⟩
        (fun t _ => f.norm_coe_le_norm t))

def weightedSolution (f : ℝ →ᵇ ℝ) : Space background := ofCoordinates background (relative f)

theorem physical_solution (f : ℝ →ᵇ ℝ) (x : Interval) :
    value (weightedSolution f) x=green f x := by
  change (x.val*(1-x.val))*(green f x/(x.val*(1-x.val)))=green f x
  exact mul_div_cancel₀ _ (show x.val*(1-x.val)≠0 from (background.positive x).ne')

theorem norm_weightedSolution (f : ℝ →ᵇ ℝ) : ‖weightedSolution f‖≤‖f‖/2 := by
  rw [weightedSolution,norm_ofCoordinates]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  rw [Real.norm_eq_abs]
  change |green f x/(x.val*(1-x.val))|≤‖f‖/2
  rw [abs_div,abs_of_pos (show 0<x.val*(1-x.val) from background.positive x)]
  apply (div_le_iff₀ (background.positive x)).mpr
  exact weighted_bound f.continuous ⟨x.property.1.le,x.property.2.le⟩
    (fun t _ => f.norm_coe_le_norm t)

theorem green_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    green (f+g)=green f+green g := by
  funext x
  simp only [green,leftMoment,rightMoment,prim,Pi.add_apply,mul_add]
  rw [intervalIntegral.integral_add (f := fun t : ℝ => t*f t) (g := fun t : ℝ => t*g t) ((continuous_id.mul hf).intervalIntegrable _ _)
      ((continuous_id.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun t : ℝ => (1-t)*f t) (g := fun t : ℝ => (1-t)*g t) (((continuous_const.sub continuous_id).mul hf).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul hg).intervalIntegrable _ _)]
  ring

theorem green_smul (f : ℝ → ℝ) (c : ℝ) : green (c • f)=c • green f := by
  funext x
  simp only [green,leftMoment,rightMoment,prim,Pi.smul_apply,smul_eq_mul]
  simp_rw [show ∀ t : ℝ, t*(c*f t)=c*(t*f t) by intro t;ring,
    show ∀ t : ℝ, (1-t)*(c*f t)=c*((1-t)*f t) by intro t;ring]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

/-- A constructed bounded PDE inverse into the actual boundary-weighted space. -/
def inverse : (ℝ →ᵇ ℝ) →L[ℝ] Space background :=
  LinearMap.mkContinuous
    { toFun := weightedSolution
      map_add' := fun f g => by
        apply Subtype.ext
        funext x
        change value (weightedSolution (f+g)) x=value (weightedSolution f) x+value (weightedSolution g) x
        simp only [physical_solution]
        exact congrFun (green_add f.continuous g.continuous) x
      map_smul' := fun c f => by
        apply Subtype.ext
        funext x
        change value (weightedSolution (c • f)) x=c*value (weightedSolution f) x
        simp only [physical_solution]
        exact congrFun (green_smul f c) x }
    (1/2) (fun f => by
      change ‖weightedSolution f‖≤(1/2)*‖f‖
      simpa [div_eq_mul_inv,mul_comm] using norm_weightedSolution f)

theorem inverse_norm : ‖inverse‖≤1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖weightedSolution f‖≤(1/2)*‖f‖
  simpa [div_eq_mul_inv,mul_comm] using norm_weightedSolution f

end PDELibNextR9.Coupled.IntervalGreen
