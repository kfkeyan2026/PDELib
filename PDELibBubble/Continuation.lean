import PDELibBubble.Reduction
import PDELibBubble.Physical
/-! Integrating the linearized response at fixed peak builds the nonlinear correction.
No nonlinear PDE solution is an input to the integration identity. -/
noncomputable section
open Real MeasureTheory
namespace PDELibBubble.Continuation
open Disk Jacobi Physical

/-- Shooting Jacobi inverse on the parameter forcing -2p, regular with zero central value. -/
def response (t : ℝ) := -(1+z t)
theorem response_equation (t : ℝ) :
    deriv (deriv response) t + 2*p t*response t = -2*p t := by
  have D (s : ℝ) : HasDerivAt response (-p s) s := by
    exact (((dz s).const_add 1).neg)
  rw [show deriv response=fun s => -p s from funext fun s => (D s).deriv]
  have Q : HasDerivAt (fun s => -p s) _ t := (dp t).neg
  rw [Q.deriv];unfold response;ring

def velocity (a s e : ℝ) := -2*(s*Real.exp e)/(a+s*Real.exp e)
def path (a x y e : ℝ) := 2*Real.log (1+a)-2*Real.log (a+radiusSq x y*Real.exp e)

theorem velocity_is_inverse {a s : ℝ} (ha : 0<a) (hs : 0<s) (e : ℝ) :
    velocity a s e = response (logRadius (a/Real.exp e) s) := by
  unfold velocity response; rw [dilation (div_pos ha (Real.exp_pos e)) hs]
  have hn : s*Real.exp e+a≠0 := by positivity
  field_simp;ring

theorem velocity_bound {a s : ℝ} (ha : 0<a) (hs : 0≤s) (e : ℝ) :
    |velocity a s e| ≤ 2 := by
  unfold velocity
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hs (Real.exp_pos e).le]) (by positivity))]
  rw [←neg_div]; apply (div_le_iff₀ (by positivity)).2; linarith

theorem path_deriv {a : ℝ} (ha : 0<a) (x y e : ℝ) :
    HasDerivAt (path a x y) (velocity a (radiusSq x y) e) e := by
  let s := radiusSq x y
  have hs : 0≤s := by dsimp [s,radiusSq]; positivity
  have hd := ((((Real.hasDerivAt_exp e).const_mul s).const_add a).log (by positivity : a+s*Real.exp e≠0))
  have H : HasDerivAt (path a x y) _ e := (hasDerivAt_const e (2*Real.log (1+a))).sub (hd.const_mul 2)
  convert H using 1
  unfold velocity; dsimp [s];ring

theorem path_is_shot {a : ℝ} (ha : 0<a) (x y e : ℝ) :
    path a x y e = shot a (load a*Real.exp e) x y := by
  let s := radiusSq x y
  let b := a/Real.exp e
  have hs : 0≤s := by dsimp [s,radiusSq]; positivity
  have hb : 0<b := div_pos ha (Real.exp_pos _)
  have hl := load_pos ha
  have sc : shotScale a (load a*Real.exp e) = b := by unfold shotScale b;field_simp
  apply Real.exp_injective
  unfold path shot
  rw [sc,Real.exp_add,density hb]
  rw [shift,Real.exp_log (div_pos (load_pos hb) (mul_pos hl (Real.exp_pos e))),Real.exp_sub]
  change Real.exp (2*Real.log (1+a))/Real.exp (2*Real.log (a+s*Real.exp e))=_
  rw [two_mul,two_mul,Real.exp_add,Real.exp_add,Real.exp_log (by positivity : 0<1+a),
    Real.exp_log (by positivity : 0<a+s*Real.exp e)]
  change _=(1+b)^2/(b+s)^2*(load b/(load a*Real.exp e))
  unfold load; dsimp [b]; field_simp

/-- Along an arbitrary logarithmic load displacement, the exact nonlinear correction
is the integral of the uniformly bounded linear right-inverse response. -/
theorem integrate_response {a : ℝ} (ha : 0<a) (x y e : ℝ) :
    (∫ η in 0..e, velocity a (radiusSq x y) η) =
      correction a (load a*Real.exp e) x y := by
  have hs : 0≤radiusSq x y := by unfold radiusSq;positivity
  have h : Continuous (velocity a (radiusSq x y)) := by
    unfold velocity; fun_prop (disch := exact fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => path_deriv ha x y t) (h.intervalIntegrable _ _),
      path_is_shot ha x y e]
  simp [path,profile,correction]

end PDELibBubble.Continuation
