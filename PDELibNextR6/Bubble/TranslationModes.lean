import PDELibBubble.Physical

/-!
# Physical translation modes for the planar Liouville bubble

Original Lean proofs for the user's private PDELib project. Classical Liouville
translation and dilation fields; analytic differentiation reuses mathlib.
The Cartesian equation holds at every point, including the bubble centre.
-/
noncomputable section
open Real
namespace PDELibNextR6.Bubble
open PDELibBubble.Disk

def potential (a x y : ℝ) := 8*a/(a+radiusSq x y)^2
def translationX (a x y : ℝ) := x/(a+radiusSq x y)
def translationY (a x y : ℝ) := y/(a+radiusSq x y)
def dilation (a x y : ℝ) := (radiusSq x y-a)/(a+radiusSq x y)

private theorem rational_first {A : ℝ} (hA : 0<A) (b c x : ℝ) :
    HasDerivAt (fun t => (b*t+c)/(A+t^2))
      ((b*(A+x^2)-(b*x+c)*(2*x))/(A+x^2)^2) x := by
  have H := (((hasDerivAt_id x).const_mul b).add_const c).div
    (((hasDerivAt_id x).pow 2).const_add A) (by positivity : A+x^2≠0)
  convert H using 1
  · rfl
  · simp [id]

private theorem rational_second {A : ℝ} (hA : 0<A) (b c x : ℝ) :
    deriv (deriv (fun t => (b*t+c)/(A+t^2))) x =
      (2*b*x^3+6*c*x^2-6*A*b*x-2*A*c)/(A+x^2)^3 := by
  rw [show deriv (fun t => (b*t+c)/(A+t^2)) =
      (fun t => (b*(A+t^2)-(b*t+c)*(2*t))/(A+t^2)^2) from
    funext fun t => (rational_first hA b c t).deriv]
  have Q := ((hasDerivAt_id x).pow 2).const_add A
  have N := (Q.const_mul b).sub ((((hasDerivAt_id x).const_mul b).add_const c).mul
      ((hasDerivAt_id x).const_mul 2))
  have H := N.div (Q.pow 2) (by positivity : (A+x^2)^2≠0)
  convert H.deriv using 1
  · rfl
  · simp [id];field_simp;ring

theorem translationX_equation {a : ℝ} (ha : 0<a) (x y : ℝ) :
    lap (translationX a) x y + potential a x y * translationX a x y = 0 := by
  unfold lap translationX radiusSq
  have X : (fun s : ℝ => s/(a+(s^2+y^2)))=(fun s => ((1:ℝ)*s+0)/((a+y^2)+s^2)) := by
    funext s;congr 1 <;> ring
  have Y : (fun s : ℝ => x/(a+(x^2+s^2)))=(fun s => ((0:ℝ)*s+x)/((a+x^2)+s^2)) := by
    funext s;congr 1 <;> ring
  rw [X,Y,rational_second (by positivity : 0<a+y^2),rational_second (by positivity : 0<a+x^2)]
  unfold potential radiusSq
  rw [show a+y^2+x^2=a+(x^2+y^2) by ring,show a+x^2+y^2=a+(x^2+y^2) by ring]
  field_simp;ring

theorem translationY_equation {a : ℝ} (ha : 0<a) (x y : ℝ) :
    lap (translationY a) x y + potential a x y * translationY a x y = 0 := by
  have H := translationX_equation ha y x
  have E (s t : ℝ) : translationY a s t=translationX a t s := by
    simp [translationY,translationX,radiusSq,add_comm]
  have P : potential a x y=potential a y x := by simp [potential,radiusSq,add_comm]
  simpa only [lap,E,P,add_comm] using H

/-- The fields correspond to physical derivatives of a translated full-space bubble. -/
theorem center_derivative {a : ℝ} (ha : 0<a) (x y : ℝ) :
    HasDerivAt (fun ξ : ℝ => whole a (x-ξ) y) (4*translationX a x y) 0 := by
  have D := (hasDerivAt_const (0:ℝ) x).sub (hasDerivAt_id 0)
  have Q := ((D.pow 2).add_const (y^2)).const_add a
  have H := (hasDerivAt_const (0:ℝ) (Real.log (8*a))).sub
    ((Q.log (by dsimp [radiusSq];positivity : a+((x-0)^2+y^2)≠0)).const_mul 2)
  convert H using 1
  · rfl
  · simp [translationX,radiusSq,id];ring

/-- Even before selecting an orthogonality pairing, the three modulation fields
are independent as physical functions on the plane. -/
theorem modulation_independent {a : ℝ} (ha : 0<a) (c₀ c₁ c₂ : ℝ)
    (h : ∀ x y, c₀*dilation a x y+c₁*translationX a x y+c₂*translationY a x y=0) :
    c₀=0 ∧ c₁=0 ∧ c₂=0 := by
  have A := h 0 0
  simp [dilation,translationX,translationY,radiusSq,ha.ne'] at A
  have B := h 1 0
  have C := h 0 1
  have ha1 : a+1≠0 := by positivity
  simp [A,dilation,translationX,translationY,radiusSq] at B C
  exact ⟨A,B.resolve_right ha1,
    C.resolve_right ha1⟩

end PDELibNextR6.Bubble
