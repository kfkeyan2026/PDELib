import PDELibBubble.Disk
import PDELibBubble.Jacobi

noncomputable section
open Real Filter Topology Set
namespace PDELibBubble.Physical
open Disk Jacobi

def logRadius (a s : ℝ) := Real.log (s/a)/2
def pull (a : ℝ) (v : ℝ → ℝ) (x y : ℝ) := v (logRadius a (radiusSq x y))
def outer (a : ℝ) := logRadius a 1

theorem exp_chart {a s : ℝ} (ha : 0<a) (hs : 0<s) :
    Real.exp (2*logRadius a s)=s/a := by
  unfold logRadius; rw [show 2*(Real.log (s/a)/2)=Real.log (s/a) by ring]
  exact Real.exp_log (div_pos hs ha)

theorem dilation {a s : ℝ} (ha : 0<a) (hs : 0<s) :
    z (logRadius a s) = (s-a)/(s+a) := by
  unfold z; rw [exp_chart ha hs]; field_simp

theorem dchart {a s : ℝ} (ha : 0<a) (hs : 0<s) :
    HasDerivAt (logRadius a) (1/(2*s)) s := by
  have hd := ((((hasDerivAt_id s).div_const a).log (div_pos hs ha).ne').div_const 2)
  convert hd using 1
  · rfl
  · simp [id]; field_simp

private theorem partial1 {a : ℝ} (ha : 0<a) {v v' : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (x y : ℝ) (hs : 0<radiusSq x y) :
    HasDerivAt (fun s => pull a v s y) (v' (logRadius a (radiusSq x y))*x/(radiusSq x y)) x := by
  have hd : HasDerivAt (fun w => radiusSq w y) (2*x) x := by
    simpa [radiusSq,id] using (((hasDerivAt_id x).pow 2).add_const (y^2))
  have H := (hv _).comp x ((dchart ha hs).comp x hd)
  convert H using 1
  · rfl
  · dsimp [Function.comp_def]; field_simp

private theorem partial2 {a : ℝ} (ha : 0<a) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (v'' t) t)
    (x y : ℝ) (hs : 0<radiusSq x y) :
    deriv (fun t => deriv (fun s => pull a v s y) t) x =
      (v'' (logRadius a (radiusSq x y))*x^2 +
       v' (logRadius a (radiusSq x y))*(radiusSq x y-2*x^2))/(radiusSq x y)^2 := by
  have hn : ∀ᶠ t in 𝓝 x, 0<radiusSq t y :=
    (isOpen_lt continuous_const (show Continuous (fun t => radiusSq t y) by unfold radiusSq; fun_prop)).mem_nhds hs
  have heq : (fun t => deriv (fun s => pull a v s y) t) =ᶠ[𝓝 x]
      (fun t => pull a v' t y*t/(radiusSq t y)) :=
    hn.mono fun t ht => (partial1 ha hv t y ht).deriv
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun w => radiusSq w y) (2*x) x := by
    simpa [radiusSq,id] using (((hasDerivAt_id x).pow 2).add_const (y^2))
  have h : HasDerivAt (fun t => pull a v' t y*t/radiusSq t y) _ x :=
    (((partial1 ha hv' x y hs).mul (hasDerivAt_id x)).div hd hs.ne')
  rw [h.deriv]; unfold pull; simp only [Pi.mul_apply,id_eq]; field_simp; ring

theorem cartesian_lap {a : ℝ} (ha : 0<a) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (v'' t) t)
    {x y : ℝ} (hs : 0<radiusSq x y) :
    lap (pull a v) x y = v'' (logRadius a (radiusSq x y))/radiusSq x y := by
  have symm (u t : ℝ) : pull a v u t=pull a v t u := by simp [pull,radiusSq,add_comm]
  have hr : radiusSq y x=radiusSq x y := add_comm _ _
  unfold lap
  simp_rw [show (fun s => pull a v x s)=(fun s => pull a v s x) from funext (symm x)]
  rw [partial2 ha hv hv' x y hs,partial2 ha hv hv' y x (hr ▸ hs),hr]
  have E : x^2+y^2=radiusSq x y := rfl
  field_simp; linear_combination (v'' (logRadius a (radiusSq x y))-2*v' (logRadius a (radiusSq x y))) * E

theorem jacobi_equation {a : ℝ} (ha : 0<a) (L : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {x y : ℝ} (hs : 0<radiusSq x y) :
    let T := outer a
    let t := logRadius a (radiusSq x y)
    let v := inverse L T g
    radiusSq x y*(lap (pull a v) x y +
      load a*Real.exp (profile a x y)*pull a v x y) = g t := by
  dsimp only
  let T := outer a
  let c := green L g T/z T
  let s := radiusSq x y
  let t := logRadius a s
  have d (u : ℝ) : HasDerivAt (inverse L T g) (slope L g u-c*p u) u :=
    (dgreen L u hg).sub ((dz u).const_mul c)
  have dd (u : ℝ) : HasDerivAt (fun v => slope L g v-c*p v) _ u :=
    (dslope L u hg).sub ((dp u).const_mul c)
  rw [cartesian_lap ha d dd hs,density ha]
  change s*((g t-2*p t*green L g t-c*(-2*p t*z t))/s+
    load a*((1+a)^2/(a+s)^2)*inverse L T g t)=g t
  have potential : s*(load a*((1+a)^2/(a+s)^2))=2*p t := by
    unfold p; rw [dilation ha hs]; unfold load
    have hp : a+s≠0 := by dsimp [s]; positivity
    rw [add_comm s a];field_simp;ring
  have sc : 0<s := hs
  calc
    _ = g t-2*p t*green L g t-c*(-2*p t*z t)+(s*(load a*((1+a)^2/(a+s)^2)))*inverse L T g t := by field_simp
    _ = g t := by rw [potential]; unfold inverse; dsimp [c];ring

theorem physical_bound {a : ℝ} (ha : 0<a) (hsmall : a≤1/3) {L x y : ℝ}
    (hs : 0<radiusSq x y) (hinner : L≤logRadius a (radiusSq x y)) (hb : radiusSq x y≤1)
    {g : ℝ → ℝ} (hg : Continuous g) (hm : prim L (z*g) (outer a)=0) :
    |pull a (inverse L (outer a) g) x y| ≤ 6*size L (outer a) g := by
  apply uniform_bound hinner _ _ hg hm
  · change Real.log (radiusSq x y/a)/2 ≤ Real.log (1/a)/2
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hs ha) (div_le_div_of_nonneg_right hb ha.le)) (by norm_num)
  · rw [outer,dilation ha (by norm_num)]
    apply (le_div_iff₀ (by positivity)).2; linarith

end PDELibBubble.Physical
