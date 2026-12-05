import PDELibNextR6.Bubble.AngularBounds
import PDELibBubble.Physical

/-! Cartesian realization of the n=2 angular Green inverse.
Original private PDELib proofs, using the project's AngularGreen and Physical
coordinates, and mathlib derivative APIs. The PDE statements are on the punctured
plane (and the bound on an annulus inside the disk); no centre extension or Fourier
synthesis is asserted. -/
noncomputable section
open Real Filter Topology Set
namespace PDELibNextR6.Quadrupole
open PDELibBubble.Disk PDELibBubble.Physical PDELibBubble.Jacobi

/-- The radial factor multiplying the harmonic polynomial x²−y². -/
def radial (a : ℝ) (v : ℝ → ℝ) (s : ℝ) := v (logRadius a s)/s

def field (a : ℝ) (v : ℝ → ℝ) (x y : ℝ) := (x^2-y^2)*radial a v (radiusSq x y)

private theorem radial_deriv {a s : ℝ} (ha : 0<a) (hs : 0<s)
    {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) :
    HasDerivAt (radial a v) ((v' (logRadius a s)/2-v (logRadius a s))/s^2) s := by
  have H := ((hv _).comp s (dchart ha hs)).div (hasDerivAt_id s) hs.ne'
  convert H using 1
  · rfl
  · simp [id];field_simp

private theorem radial_slope_deriv {a s : ℝ} (ha : 0<a) (hs : 0<s)
    {v v' v'' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (v'' t) t) :
    HasDerivAt (fun s => (v' (logRadius a s)/2-v (logRadius a s))/s^2)
      ((v'' (logRadius a s)/4-3*v' (logRadius a s)/2+2*v (logRadius a s))/s^3) s := by
  have H := (((((hv' _).comp s (dchart ha hs)).div_const 2).sub
    ((hv _).comp s (dchart ha hs))).div ((hasDerivAt_id s).pow 2) (pow_ne_zero _ hs.ne'))
  convert H using 1
  · rfl
  · simp [id];field_simp;ring

private theorem poly_first {h h' : ℝ → ℝ}
    (dh : ∀ s, 0<s → HasDerivAt h (h' s) s) (b c d x : ℝ) (hs : 0<x^2+d) :
    HasDerivAt (fun t => (b*t^2+c)*h (t^2+d))
      (2*b*x*h (x^2+d)+(b*x^2+c)*h' (x^2+d)*(2*x)) x := by
  have Q := ((hasDerivAt_id x).pow 2).add_const d
  have H := ((((hasDerivAt_id x).pow 2).const_mul b).add_const c).mul ((dh _ hs).comp x Q)
  convert H using 1
  · rfl
  · simp [id];ring

private theorem poly_second {h h' h'' : ℝ → ℝ}
    (dh : ∀ s, 0<s → HasDerivAt h (h' s) s)
    (dh' : ∀ s, 0<s → HasDerivAt h' (h'' s) s)
    (b c d x : ℝ) (hs : 0<x^2+d) :
    deriv (deriv (fun t => (b*t^2+c)*h (t^2+d))) x =
      2*b*h (x^2+d)+(10*b*x^2+2*c)*h' (x^2+d)+
        4*x^2*(b*x^2+c)*h'' (x^2+d) := by
  have hn : ∀ᶠ t in 𝓝 x, 0<t^2+d :=
    (isOpen_lt continuous_const (show Continuous (fun t : ℝ => t^2+d) by fun_prop)).mem_nhds hs
  have heq : deriv (fun t => (b*t^2+c)*h (t^2+d)) =ᶠ[𝓝 x]
      (fun t => 2*b*t*h (t^2+d)+(b*t^2+c)*h' (t^2+d)*(2*t)) :=
    hn.mono fun t ht => (poly_first dh b c d t ht).deriv
  rw [heq.deriv_eq]
  have Q := ((hasDerivAt_id x).pow 2).add_const d
  have A := (((hasDerivAt_id x).const_mul (2*b)).mul ((dh _ hs).comp x Q))
  have B := (((((hasDerivAt_id x).pow 2).const_mul b).add_const c).mul
    ((dh' _ hs).comp x Q)).mul ((hasDerivAt_id x).const_mul 2)
  have H := A.add B
  convert H.deriv using 1
  · rfl
  · simp [id];ring

/-- The actual Cartesian second derivatives produce the n=2 angular term. -/
theorem cartesian_lap {a : ℝ} (ha : 0<a) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (v'' t) t)
    {x y : ℝ} (hs : 0<radiusSq x y) :
    lap (field a v) x y = (x^2-y^2)*
      (v'' (logRadius a (radiusSq x y))-4*v (logRadius a (radiusSq x y)))/(radiusSq x y)^2 := by
  let h' := fun s => (v' (logRadius a s)/2-v (logRadius a s))/s^2
  let h'' := fun s => (v'' (logRadius a s)/4-3*v' (logRadius a s)/2+2*v (logRadius a s))/s^3
  have D (s : ℝ) (hs : 0<s) : HasDerivAt (radial a v) (h' s) s := radial_deriv ha hs hv
  have DD (s : ℝ) (hs : 0<s) : HasDerivAt h' (h'' s) s := radial_slope_deriv ha hs hv hv'
  have X : (fun t => field a v t y)=(fun t => ((1:ℝ)*t^2+(-y^2))*radial a v (t^2+y^2)) := by
    funext t;simp [field,radiusSq,sub_eq_add_neg]
  have Y : (fun t => field a v x t)=(fun t => ((-1:ℝ)*t^2+x^2)*radial a v (t^2+x^2)) := by
    funext t
    unfold field radiusSq
    rw [show t^2+x^2=x^2+t^2 by ring]
    ring
  unfold lap
  rw [X,Y,poly_second D DD 1 (-y^2) (y^2) x hs,
    poly_second D DD (-1) (x^2) (x^2) y (by simpa [radiusSq,add_comm] using hs)]
  dsimp [h',h'',radial,radiusSq]
  rw [show y^2+x^2=x^2+y^2 by ring]
  have hn : x^2+y^2≠0 := hs.ne'
  field_simp
  ring

/-- The quadrupole Green solution: cos(2 angle) times the n=2 radial inverse. -/
def solution (a L : ℝ) (g : ℝ → ℝ) := field a (AngularGreen.inverse L (outer a) 2 g)

theorem solution_formula (a L x y : ℝ) (g : ℝ → ℝ) :
    solution a L g x y=(x^2-y^2)/radiusSq x y*
      AngularGreen.inverse L (outer a) 2 g (logRadius a (radiusSq x y)) := by
  unfold solution field radial;ring

/-- Right inverse of the physical linearized Liouville operator in a genuine
nonradial channel, away from the origin. -/
theorem equation {a : ℝ} (ha : 0<a) (L : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {x y : ℝ} (hs : 0<radiusSq x y) :
    radiusSq x y*(lap (solution a L g) x y+
      8*a/(a+radiusSq x y)^2*solution a L g x y)=
      (x^2-y^2)/radiusSq x y*g (logRadius a (radiusSq x y)) := by
  let T := outer a
  let c := AngularGreen.source L T 2 g T/AngularGreen.q 2 T
  let v := AngularGreen.inverse L T 2 g
  let v' := fun t => AngularGreen.sourceSlope L T 2 g t-c*AngularGreen.dq 2 t
  let v'' := fun t => (2^2-2*p t)*AngularGreen.source L T 2 g t+g t-
    c*((2^2-2*p t)*AngularGreen.q 2 t)
  have D (t : ℝ) : HasDerivAt v (v' t) t :=
    (AngularGreen.source_deriv L T 2 t hg).sub ((AngularGreen.q_deriv 2 t).const_mul c)
  have DD (t : ℝ) : HasDerivAt v' (v'' t) t :=
    (AngularGreen.slope_deriv (by norm_num : (1:ℝ)<2) L T t hg).sub
      ((AngularGreen.dq_deriv 2 t).const_mul c)
  change radiusSq x y*(lap (field a v) x y+8*a/(a+radiusSq x y)^2*field a v x y)=_
  rw [cartesian_lap ha D DD hs]
  have hn : radiusSq x y≠0 := hs.ne'
  have haS : a+radiusSq x y≠0 := by positivity
  have pot : radiusSq x y*(8*a/(a+radiusSq x y)^2)=2*p (logRadius a (radiusSq x y)) := by
    unfold p
    rw [PDELibBubble.Physical.dilation ha hs,add_comm (radiusSq x y) a]
    field_simp;ring
  have ode : v'' (logRadius a (radiusSq x y))+
      (2*p (logRadius a (radiusSq x y))-4)*v (logRadius a (radiusSq x y))=
        g (logRadius a (radiusSq x y)) := by
    dsimp [v'',v,AngularGreen.inverse];ring
  unfold field radial
  field_simp at pot ⊢
  linear_combination (x^2-y^2)*(a+radiusSq x y)^2*ode+
    (x^2-y^2)*v (logRadius a (radiusSq x y))*pot

theorem outer_zero {a L x y : ℝ} {g : ℝ → ℝ} (hb : radiusSq x y=1) :
    solution a L g x y=0 := by
  rw [solution_formula,hb]
  change (x^2-y^2)/1*AngularGreen.inverse L (outer a) 2 g (outer a)=0
  rw [AngularGreen.trace (by norm_num : (1:ℝ)<2),mul_zero]

theorem uniform_bound {a L x y : ℝ} (ha : 0<a) (hs : 0<radiusSq x y)
    (hinner : L≤logRadius a (radiusSq x y)) (hb : radiusSq x y≤1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    |solution a L g x y|≤3*AngularGreen.mass L (outer a) g := by
  have houter : logRadius a (radiusSq x y)≤outer a := by
    change Real.log (radiusSq x y/a)/2≤Real.log (1/a)/2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hs ha) (div_le_div_of_nonneg_right hb ha.le)) (by norm_num)
  have H := AngularGreen.uniform (n:=(2:ℝ)) (by norm_num) hinner houter hg
  have Q : |(x^2-y^2)/radiusSq x y|≤1 := by
    rw [abs_div,abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    apply abs_le.mpr
    constructor <;> dsimp [radiusSq] <;> nlinarith [sq_nonneg x,sq_nonneg y]
  rw [solution_formula,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) Q).trans H

theorem interchange (a L x y : ℝ) (g : ℝ → ℝ) :
    solution a L g y x= -solution a L g x y := by
  unfold solution field
  rw [show radiusSq y x=radiusSq x y by simp [radiusSq,add_comm]]
  ring

end PDELibNextR6.Quadrupole
