import PDELibNextR6.Bubble.TranslationModes

/-!
Cartesian realization of the resonant angular frequency one.
Original Lean implementation for the private PDELib research project. Reuses
the project's logarithmic radial coordinate and mathlib differentiation APIs.
This file proves actual Cartesian identities; it does not assert a domain inverse.
-/
noncomputable section
open Real Filter Topology Set
namespace PDELibNextR7.Dipole
open PDELibBubble.Disk PDELibBubble.Physical

def radial (a : ℝ) (v : ℝ → ℝ) (s : ℝ) :=
  Real.exp (-logRadius a s)*v (logRadius a s)

def field (a : ℝ) (v : ℝ → ℝ) (x y : ℝ) :=
  x*radial a v (radiusSq x y)

theorem radial_deriv {a s : ℝ} (ha : 0<a) (hs : 0<s)
    {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) :
    HasDerivAt (radial a v)
      (Real.exp (-logRadius a s)*(v' (logRadius a s)-v (logRadius a s))/(2*s)) s := by
  have H := ((dchart ha hs).neg.exp).mul ((hv _).comp s (dchart ha hs))
  convert H using 1
  · rfl
  · dsimp;ring

theorem radial_slope_deriv {a s : ℝ} (ha : 0<a) (hs : 0<s)
    {v v' v'' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (v'' t) t) :
    HasDerivAt (fun s => Real.exp (-logRadius a s)*
      (v' (logRadius a s)-v (logRadius a s))/(2*s))
      (Real.exp (-logRadius a s)*
        (v'' (logRadius a s)-4*v' (logRadius a s)+3*v (logRadius a s))/(4*s^2)) s := by
  have H := ((((dchart ha hs).neg.exp).mul
    (((hv' _).comp s (dchart ha hs)).sub ((hv _).comp s (dchart ha hs)))).div
      ((hasDerivAt_id s).const_mul 2) (by positivity : 2*s≠0))
  convert H using 1
  · rfl
  · simp [id];field_simp;ring

private theorem linear_first {h h' : ℝ → ℝ}
    (dh : ∀ s, 0<s → HasDerivAt h (h' s) s) (b c d x : ℝ) (hs : 0<x^2+d) :
    HasDerivAt (fun t => (b*t+c)*h (t^2+d))
      (b*h (x^2+d)+(b*x+c)*h' (x^2+d)*(2*x)) x := by
  have H := (((hasDerivAt_id x).const_mul b).add_const c).mul
    ((dh _ hs).comp x (((hasDerivAt_id x).pow 2).add_const d))
  convert H using 1
  · rfl
  · simp [id];ring

private theorem linear_second {h h' h'' : ℝ → ℝ}
    (dh : ∀ s, 0<s → HasDerivAt h (h' s) s)
    (dh' : ∀ s, 0<s → HasDerivAt h' (h'' s) s)
    (b c d x : ℝ) (hs : 0<x^2+d) :
    deriv (deriv (fun t => (b*t+c)*h (t^2+d))) x =
      (6*b*x+2*c)*h' (x^2+d)+4*x^2*(b*x+c)*h'' (x^2+d) := by
  have hn : ∀ᶠ t in 𝓝 x, 0<t^2+d :=
    (isOpen_lt continuous_const (show Continuous (fun t : ℝ => t^2+d) by fun_prop)).mem_nhds hs
  have heq : deriv (fun t => (b*t+c)*h (t^2+d)) =ᶠ[𝓝 x]
      (fun t => b*h (t^2+d)+(b*t+c)*h' (t^2+d)*(2*t)) :=
    hn.mono fun t ht => (linear_first dh b c d t ht).deriv
  rw [heq.deriv_eq]
  have Q := ((hasDerivAt_id x).pow 2).add_const d
  have H := (((dh _ hs).comp x Q).const_mul b).add
    (((((hasDerivAt_id x).const_mul b).add_const c).mul
      ((dh' _ hs).comp x Q)).mul ((hasDerivAt_id x).const_mul 2))
  convert H.deriv using 1
  · rfl
  · simp [id];ring

theorem cartesian_lap {a : ℝ} (ha : 0<a) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (v'' t) t)
    {x y : ℝ} (hs : 0<radiusSq x y) :
    lap (field a v) x y = x*Real.exp (-logRadius a (radiusSq x y))*
      (v'' (logRadius a (radiusSq x y))-v (logRadius a (radiusSq x y)))/radiusSq x y := by
  let h' := fun s => Real.exp (-logRadius a s)*(v' (logRadius a s)-v (logRadius a s))/(2*s)
  let h'' := fun s => Real.exp (-logRadius a s)*
    (v'' (logRadius a s)-4*v' (logRadius a s)+3*v (logRadius a s))/(4*s^2)
  have D (s : ℝ) (hs : 0<s) : HasDerivAt (radial a v) (h' s) s := radial_deriv ha hs hv
  have DD (s : ℝ) (hs : 0<s) : HasDerivAt h' (h'' s) s := radial_slope_deriv ha hs hv hv'
  have X : (fun t => field a v t y)=(fun t => ((1:ℝ)*t+0)*radial a v (t^2+y^2)) := by
    funext t;simp [field,radiusSq]
  have Y : (fun t => field a v x t)=(fun t => ((0:ℝ)*t+x)*radial a v (t^2+x^2)) := by
    funext t;simp [field,radiusSq,add_comm]
  unfold lap
  rw [X,Y,linear_second D DD 1 0 (y^2) x hs,
    linear_second D DD 0 x (x^2) y (by simpa [radiusSq,add_comm] using hs)]
  dsimp [h',h'',radiusSq]
  rw [show y^2+x^2=x^2+y^2 by ring]
  have hn : x^2+y^2≠0 := hs.ne'
  field_simp;ring

theorem angular_factor_bound {a x y : ℝ} (ha : 0<a) (hs : 0<radiusSq x y) :
    |x*Real.exp (-logRadius a (radiusSq x y))|≤Real.sqrt a := by
  have EE : (Real.exp (-logRadius a (radiusSq x y)))^2=a/radiusSq x y := by
    rw [←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-logRadius a (radiusSq x y))=
      -(2*logRadius a (radiusSq x y)) by ring,Real.exp_neg,exp_chart ha hs]
    simp
  have H : (x*Real.exp (-logRadius a (radiusSq x y)))^2≤a := by
    rw [mul_pow,EE,← mul_div_assoc]
    apply (div_le_iff₀ hs).2
    convert (mul_le_mul_of_nonneg_right (show x^2≤radiusSq x y by unfold radiusSq;nlinarith [sq_nonneg y]) ha.le) using 1; ring
  have Q := Real.sq_sqrt ha.le
  nlinarith [sq_abs (x*Real.exp (-logRadius a (radiusSq x y))),
    abs_nonneg (x*Real.exp (-logRadius a (radiusSq x y))),Real.sqrt_nonneg a]

end PDELibNextR7.Dipole
