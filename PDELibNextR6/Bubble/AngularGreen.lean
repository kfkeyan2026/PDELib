import PDELibBubble.Jacobi

/-! The nonradial Fourier channels of the planar Liouville linearization.
Original Lean implementation, private PDELib research. For angular frequency
n>1 the two elementary solutions have nonzero Wronskian. -/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR6.AngularGreen
open PDELibBubble.Jacobi

def q (n t : ℝ) := Real.exp (n*t)*(n-z t)
def dq (n t : ℝ) := Real.exp (n*t)*(n*(n-z t)-p t)

theorem q_deriv (n t : ℝ) : HasDerivAt (q n) (dq n t) t := by
  have E := ((hasDerivAt_id t).const_mul n).exp
  convert E.mul ((hasDerivAt_const t n).sub (dz t)) using 1
  · rfl
  · simp [id,dq];ring

theorem dq_deriv (n t : ℝ) :
    HasDerivAt (dq n) ((n^2-2*p t)*q n t) t := by
  have E := ((hasDerivAt_id t).const_mul n).exp
  have D := (((hasDerivAt_const t n).sub (dz t)).const_mul n).sub (dp t)
  convert E.mul D using 1
  · rfl
  · simp [id,q];ring

theorem fundamental (n t : ℝ) :
    deriv (deriv (q n)) t+(2*p t-n^2)*q n t=0 := by
  rw [show deriv (q n)=dq n from funext fun s => (q_deriv n s).deriv,(dq_deriv n t).deriv]
  ring

theorem wronskian (n t : ℝ) : q n t*dq (-n) t-dq n t*q (-n) t=2*n*(n^2-1) := by
  have E : Real.exp (n*t)*Real.exp (-n*t)=1 := by rw [←Real.exp_add];ring_nf;simp
  unfold q dq p
  calc
    _ = (Real.exp (n*t)*Real.exp (-n*t))*(2*n*(n^2-1)) := by ring
    _ = _ := by rw [E,one_mul]

def W (n : ℝ) := 2*n*(n^2-1)
def source (L T n : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  (q (-n) t*prim L (q n*g) t+q n t*prim t (q (-n)*g) T)/W n

def sourceSlope (L T n : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  (dq (-n) t*prim L (q n*g) t+dq n t*prim t (q (-n)*g) T)/W n

private theorem cq (n : ℝ) : Continuous (q n) :=
  continuous_iff_continuousAt.mpr fun t => (q_deriv n t).continuousAt

private theorem tail_deriv (T t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    HasDerivAt (fun s => prim s f T) (-f t) t := by
  have E : (fun s => prim s f T) = fun s => -prim T f s := by
    funext s; exact intervalIntegral.integral_symm (μ:=volume) (f:=f) T s
  rw [E];exact (dprim T t hf).neg

theorem source_deriv (L T n t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (source L T n g) (sourceSlope L T n g t) t := by
  have H := (((q_deriv (-n) t).mul (dprim L t ((cq n).mul hg))).add
    ((q_deriv n t).mul (tail_deriv T t ((cq (-n)).mul hg)))).div_const (W n)
  convert H using 1
  · rfl
  · simp [sourceSlope];ring

theorem slope_deriv {n : ℝ} (hn : 1<n) (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (sourceSlope L T n g) ((n^2-2*p t)*source L T n g t+g t) t := by
  have HW : W n≠0 := by
    have N : 0<n := by linarith
    have P : 0<n^2-1 := by nlinarith
    exact (mul_pos (mul_pos (by norm_num) N) P).ne'
  have H := (((dq_deriv (-n) t).mul (dprim L t ((cq n).mul hg))).add
    ((dq_deriv n t).mul (tail_deriv T t ((cq (-n)).mul hg)))).div_const (W n)
  convert H using 1
  · rfl
  · simp only [source,Pi.mul_apply,neg_sq]
    field_simp
    unfold W
    linear_combination -g t * wronskian n t

/-- Zero outer trace; below the inner endpoint it has the regular homogeneous mode
when the load vanishes there. -/
def inverse (L T n : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  source L T n g t-(source L T n g T/q n T)*q n t

theorem q_positive {n : ℝ} (hn : 1<n) (t : ℝ) : 0<q n t := by
  have Z := (abs_le.mp (abs_z t)).2
  unfold q;exact mul_pos (Real.exp_pos _) (by linarith)

theorem trace {n : ℝ} (hn : 1<n) (L T : ℝ) (g : ℝ → ℝ) : inverse L T n g T=0 := by
  unfold inverse;field_simp [(q_positive hn T).ne'];ring

theorem right_inverse {n : ℝ} (hn : 1<n) (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (inverse L T n g)) t+(2*p t-n^2)*inverse L T n g t=g t := by
  let c := source L T n g T/q n T
  have D (s : ℝ) := (source_deriv L T n s hg).sub ((q_deriv n s).const_mul c)
  have DD : HasDerivAt (fun s => sourceSlope L T n g s-c*dq n s) _ t :=
    (slope_deriv hn L T t hg).sub ((dq_deriv n t).const_mul c)
  rw [show deriv (inverse L T n g)=(fun s => sourceSlope L T n g s-c*dq n s) from funext fun s => (D s).deriv,
    DD.deriv]
  unfold inverse; dsimp [c];ring

end PDELibNextR6.AngularGreen
