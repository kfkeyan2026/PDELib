import PDELibBubble.Continuation

/-! Reimpose zero trace after a fixed-peak shot.  The residual is exactly one
scalar multiple of the positive density.  The load component is removed at the
center, and the remaining scalar equation has a simple root on the blow-up branch. -/
noncomputable section
open Real Filter Topology MeasureTheory
namespace PDELibBubble.DirichletReduction
open Disk Continuation

def phi (a l x y : ℝ) := profile (shotScale a l) x y-profile a x y
def approx (a l x y : ℝ) := profile a x y+phi a l x y
def residual (u : ℝ → ℝ → ℝ) (l x y : ℝ) := -lap u x y-l*Real.exp (u x y)
def removeLoad (u f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  f x y - (f 0 0 / Real.exp (u 0 0)) * Real.exp (u x y)

theorem corrected (a l x y : ℝ) : approx a l x y=profile (shotScale a l) x y := by
  unfold approx phi;ring

theorem trace {x y : ℝ} (h : radiusSq x y=1) (a l : ℝ) :
    phi a l x y=0 ∧ approx a l x y=0 := by simp [phi,corrected,boundary h]

theorem smooth {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    ContDiff ℝ ⊤ (fun v : ℝ×ℝ => approx a l v.1 v.2) := by
  simp only [corrected,profile,radiusSq]
  have hp := shot_pos ha hl
  fun_prop (disch := first | positivity | exact fun v => by positivity)

theorem residual_eq {a l : ℝ} (ha : 0<a) (hl : 0<l) (x y : ℝ) :
    residual (approx a l) l x y = (load (shotScale a l)-l)*Real.exp (approx a l x y) := by
  have E : approx a l = profile (shotScale a l) := funext₂ (corrected a l)
  rw [E]; unfold residual; rw [classical_equation (shot_pos ha hl)];ring

theorem removeLoad_idempotent (u f : ℝ → ℝ → ℝ) (x y : ℝ) :
    removeLoad u (removeLoad u f) x y = removeLoad u f x y := by
  simp [removeLoad,Real.exp_ne_zero]

theorem projected_equation {a l : ℝ} (ha : 0<a) (hl : 0<l) (x y : ℝ) :
    removeLoad (approx a l) (residual (approx a l) l) x y=0 := by
  simp [removeLoad,residual_eq ha hl,Real.exp_ne_zero]

theorem root_iff {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    residual (approx a l) l 0 0=0 ↔ l=load a := by
  have hb := shot_pos ha hl
  rw [residual_eq ha hl,mul_eq_zero,or_iff_left (Real.exp_ne_zero _),sub_eq_zero,
    ←reduced_iff ha hl]
  unfold shift
  have P := div_pos (load_pos hb) hl
  constructor
  · intro H; simp [H,hl.ne']
  · intro H
    have V := congrArg Real.exp H
    rw [Real.exp_log P,Real.exp_zero] at V
    exact (div_eq_one_iff_eq hl.ne').mp V

theorem variation {a : ℝ} (ha : 0<a) (x y e : ℝ) :
    phi a (load a*Real.exp e) x y =
      (∫ s in 0..e, velocity a (radiusSq x y) s) -
      (∫ s in 0..e, velocity a (radiusSq 1 0) s) := by
  rw [integrate_response ha,integrate_response ha]
  have hb : radiusSq 1 0=1 := by norm_num [radiusSq]
  simp [phi,correction,shot,boundary hb]; ring

theorem phi_bound {a : ℝ} (ha : 0<a) (x y e : ℝ) :
    |phi a (load a*Real.exp e) x y| ≤ 4*|e| := by
  have H (q : ℝ) (hq : 0≤q) :
      |∫ s in 0..e, velocity a q s| ≤ 2*|e| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=e) (f:=velocity a q) (C:=2) (fun s _ => velocity_bound ha hq s)
  rw [variation ha]
  refine (abs_sub _ _).trans ?_
  linarith [H (radiusSq x y) (by unfold radiusSq; positivity), H (radiusSq 1 0) (by norm_num [radiusSq])]

theorem correction_nonzero {a l : ℝ} (ha : 0<a) (hl : 0<l) (detuned : l≠load a) :
    phi a l 0 0 ≠ 0 := by
  have C := center_value ha hl
  have S := mt (reduced_iff ha hl).mp detuned
  unfold phi
  unfold correction shot at C
  intro H
  exact S (by linarith)

theorem simple_scale {a : ℝ} (ha : 0<a) (hsmall : a<1) :
    HasDerivAt load (8*(1-a)/(1+a)^3) a ∧ 0<8*(1-a)/(1+a)^3 := by
  have H := ((hasDerivAt_id a).const_mul 8).div (((hasDerivAt_id a).const_add 1).pow 2)
    (by positivity : (1+a)^2≠0)
  constructor
  · convert H using 1
    · rfl
    · simp [id]; field_simp;ring
  · positivity

end PDELibBubble.DirichletReduction
