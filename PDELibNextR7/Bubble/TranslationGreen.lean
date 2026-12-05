import PDELibNextR6.Bubble.AngularGreen

/-!
# Resonant translation channel of the planar Liouville bubble

Original Lean proofs for private PDELib research, 2026. The elementary ODE
construction follows variation of parameters. We reuse the R5 Jacobi definitions
and R6 angular fundamental solutions, with their recorded authorship.

The missing frequency `n = 1` has zero R6 Wronskian. Here its second fundamental
solution is constructed separately. A zero translation moment gives a uniform
inverse bound in an explicitly stated exponential log-radius moment norm.
This is a channel result, not a general-domain or Fourier reconstruction theorem.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR7.TranslationGreen
open PDELibBubble.Jacobi

def w (t : ℝ) := Real.exp t * (1-z t)
def dw (t : ℝ) := -w t*z t
def s (t : ℝ) := (Real.exp t-Real.exp (-t))/4
def c (t : ℝ) := (Real.exp t+Real.exp (-t))/4
def h (t : ℝ) := s t+t*w t/2
def dh (t : ℝ) := c t+w t/2-t*w t*z t/2

private theorem exp_two (t : ℝ) : Real.exp (2*t) = (Real.exp t)^2 := by
  rw [show 2*t=t+t by ring,Real.exp_add,pow_two]

theorem w_deriv (t : ℝ) : HasDerivAt w (dw t) t := by
  have H := (Real.hasDerivAt_exp t).mul ((hasDerivAt_const t 1).sub (dz t))
  convert H using 1
  · rfl
  · simp [dw,w,p];ring

theorem dw_deriv (t : ℝ) : HasDerivAt dw ((1-2*p t)*w t) t := by
  convert ((w_deriv t).neg.mul (dz t)) using 1
  · rfl
  · simp [dw,p];ring

private theorem s_deriv (t : ℝ) : HasDerivAt s (c t) t := by
  convert ((Real.hasDerivAt_exp t).sub ((hasDerivAt_neg t).exp)).div_const 4 using 1
  · rfl
  · simp [c]

private theorem c_deriv (t : ℝ) : HasDerivAt c (s t) t := by
  convert ((Real.hasDerivAt_exp t).add ((hasDerivAt_neg t).exp)).div_const 4 using 1
  · rfl
  · simp [s];ring

private theorem sp (t : ℝ) : 2*p t*s t=w t*z t := by
  have E : Real.exp t≠0 := (Real.exp_pos t).ne'
  have P : (Real.exp t)^2+1≠0 := by positivity
  unfold p s w z
  rw [exp_two,Real.exp_neg]
  field_simp
  ring

theorem h_deriv (t : ℝ) : HasDerivAt h (dh t) t := by
  convert (s_deriv t).add (((hasDerivAt_id t).mul (w_deriv t)).div_const 2) using 1
  · rfl
  · simp [dh,dw];ring

theorem dh_deriv (t : ℝ) : HasDerivAt dh ((1-2*p t)*h t) t := by
  have H := ((c_deriv t).add ((w_deriv t).div_const 2)).sub
    ((((hasDerivAt_id t).mul (w_deriv t)).mul (dz t)).div_const 2)
  convert H using 1
  · rfl
  · simp only [dw,h]
    dsimp
    have Z : z t^2=1-p t := by unfold p;ring
    linear_combination -(sp t) - (t*w t/2)*Z

theorem wronskian (t : ℝ) : w t*dh t-dw t*h t=1 := by
  have E : Real.exp t≠0 := (Real.exp_pos t).ne'
  have P : (Real.exp t)^2+1≠0 := by positivity
  simp only [dw,dh,h,s,c,w,z]
  rw [exp_two,Real.exp_neg]
  field_simp
  ring

theorem w_pos (t : ℝ) : 0<w t := by
  have E := Real.exp_pos (2*t)
  unfold w z
  apply mul_pos (Real.exp_pos _)
  have H : (Real.exp (2*t)-1)/(Real.exp (2*t)+1)<1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  linarith

theorem w_le_one (t : ℝ) : w t≤1 := by
  have E := Real.exp_pos t
  have P : 0<(Real.exp t)^2+1 := by positivity
  unfold w z
  rw [exp_two]
  have H : Real.exp t*(1-((Real.exp t)^2-1)/((Real.exp t)^2+1))=
      2*Real.exp t/((Real.exp t)^2+1) := by field_simp;ring
  rw [H]
  apply (div_le_one P).mpr
  nlinarith [sq_nonneg (Real.exp t-1)]

theorem abs_w (t : ℝ) : |w t|≤1 := by rw [abs_of_pos (w_pos t)];exact w_le_one t

theorem fundamental_w (t : ℝ) : deriv (deriv w) t+(2*p t-1)*w t=0 := by
  rw [show deriv w=dw from funext fun x => (w_deriv x).deriv,(dw_deriv t).deriv]
  ring

theorem fundamental_h (t : ℝ) : deriv (deriv h) t+(2*p t-1)*h t=0 := by
  rw [show deriv h=dh from funext fun x => (h_deriv x).deriv,(dh_deriv t).deriv]
  ring

theorem cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (w_deriv t).continuousAt
theorem ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (h_deriv t).continuousAt

def green (L : ℝ) (g : ℝ → ℝ) (t : ℝ) := h t*prim L (w*g) t-w t*prim L (h*g) t
def slope (L : ℝ) (g : ℝ → ℝ) (t : ℝ) := dh t*prim L (w*g) t-dw t*prim L (h*g) t

theorem green_deriv (L t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (green L g) (slope L g t) t := by
  convert ((h_deriv t).mul (dprim L t (cw.mul hg))).sub
    ((w_deriv t).mul (dprim L t (ch.mul hg))) using 1
  · rfl
  · simp [slope];ring

theorem slope_deriv (L t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (slope L g) ((1-2*p t)*green L g t+g t) t := by
  convert ((dh_deriv t).mul (dprim L t (cw.mul hg))).sub
    ((dw_deriv t).mul (dprim L t (ch.mul hg))) using 1
  · rfl
  · simp only [green,Pi.mul_apply]
    linear_combination -g t*wronskian t

/-- The Dirichlet inverse for the resonant translation channel. -/
def inverse (L T : ℝ) (g : ℝ → ℝ) (t : ℝ) := green L g t-(green L g T/w T)*w t

theorem trace (L T : ℝ) (g : ℝ → ℝ) : inverse L T g T=0 := by
  unfold inverse
  field_simp [(w_pos T).ne']
  ring

theorem right_inverse (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (inverse L T g)) t+(2*p t-1)*inverse L T g t=g t := by
  let a := green L g T/w T
  have D (s : ℝ) := (green_deriv L s hg).sub ((w_deriv s).const_mul a)
  have DD : HasDerivAt (fun s => slope L g s-a*dw s) _ t :=
    (slope_deriv L t hg).sub ((dw_deriv t).const_mul a)
  rw [show deriv (inverse L T g)=(fun s => slope L g s-a*dw s) from funext fun s => (D s).deriv,DD.deriv]
  dsimp [inverse,a]
  ring

/-- Orthogonality cancels the potentially large trace quotient exactly. -/
theorem inverse_of_moment (L T t : ℝ) {g : ℝ → ℝ}
    (hm : prim L (w*g) T=0) :
    inverse L T g t=green L g t+w t*prim L (h*g) T := by
  unfold inverse
  rw [show green L g T= -w T*prim L (h*g) T by simp [green,hm]]
  field_simp [(w_pos T).ne']
  ring


/-- Vanishing inner forcing leaves exactly the regular homogeneous mode. -/
theorem inverse_inner {L t : ℝ} (T : ℝ) {g : ℝ → ℝ}
    (ht : t≤L) (hg : ∀ s≤L, g s=0) :
    inverse L T g t= -(green L g T/w T)*w t := by
  have Z (v : ℝ → ℝ) : prim L (v*g) t=0 := by
    unfold prim
    calc
      _ = ∫ _ in L..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_comm,uIcc_of_le ht] at hs
        simp [hg s hs.2]
      _ = 0 := by simp
  simp [inverse,green,Z]

/-- First derivative API for the actual Dirichlet inverse. -/
theorem inverse_deriv (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (inverse L T g)
      (slope L g t-(green L g T/w T)*dw t) t :=
  (green_deriv L t hg).sub ((w_deriv t).const_mul _)

/-- Second derivative API, in the same normalization as `right_inverse`. -/
theorem inverse_second_deriv (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun t => slope L g t-(green L g T/w T)*dw t)
      ((1-2*p t)*inverse L T g t+g t) t := by
  convert (slope_deriv L t hg).sub ((dw_deriv t).const_mul (green L g T/w T)) using 1
  unfold inverse;ring

/-- Explicit weighted forcing size; no endpoint-dependent constant is hidden. -/
def weight (s : ℝ) := Real.exp |s|+|s|
def size (L T : ℝ) (g : ℝ → ℝ) := ∫ s in L..T, weight s*|g s|

theorem abs_h (t : ℝ) : |h t|≤weight t := by
  have E : Real.exp t≤Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have N : Real.exp (-t)≤Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
  have S : |s t|≤Real.exp |t|/2 := by
    unfold s
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have A := abs_sub (Real.exp t) (Real.exp (-t))
    rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)] at A
    linarith
  have W : |t*w t/2|≤|t|/2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg t) (abs_w t)) (by norm_num)
  unfold h weight
  exact (abs_add_le _ _).trans (by linarith [Real.exp_pos |t|,abs_nonneg t])

theorem weight_mono {s t : ℝ} (H : |t|≤|s|) : weight t≤weight s := by
  exact add_le_add (Real.exp_le_exp.mpr H) H

private theorem control {L T l u : ℝ} (hl : L≤l) (hlu : l≤u) (hu : u≤T)
    {g v : ℝ → ℝ} (hg : Continuous g) (hv : Continuous v) (b : ℝ)
    (H : ∀ s ∈ Icc l u, |b*v s|≤weight s*|g s|) :
    |b*prim l v u|≤size L T g := by
  have hw : Continuous (fun s => weight s*|g s|) := by unfold weight;fun_prop
  unfold prim size
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hlu).trans ?_
  refine (intervalIntegral.integral_mono_on hlu ((continuous_const.mul hv).abs.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _) H).trans ?_
  apply intervalIntegral.integral_mono_interval hl hlu hu _ (hw.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun s => by unfold weight;positivity

/-- The growing-mode forcing moment is controlled by the explicit source norm. -/
theorem h_moment_bound {L T : ℝ} (hLT : L≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    |prim L (h*g) T|≤size L T g := by
  have H := control (L:=L) (T:=T) le_rfl hLT le_rfl hg (ch.mul hg) 1
    (fun s _ => by
      simpa [Pi.mul_apply,abs_mul] using
        mul_le_mul_of_nonneg_right (abs_h s) (abs_nonneg (g s)))
  simpa using H

/-- Orthogonality removes the small trace denominator before estimating. -/
theorem trace_coefficient_bound {L T : ℝ} (hLT : L≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hm : prim L (w*g) T=0) :
    |green L g T/w T|≤size L T g := by
  have E : green L g T/w T= -prim L (h*g) T := by
    unfold green
    rw [hm]
    field_simp [(w_pos T).ne']
    ring
  rw [E,abs_neg]
  exact h_moment_bound hLT hg

theorem green_bound {L T t : ℝ} (hl : L≤t) (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hm : prim L (w*g) T=0) : |green L g t|≤2*size L T g := by
  have aux (s : ℝ) (hs : |t|≤|s|) : |h t*(w*g) s|≤weight s*|g s| := by
    simp only [Pi.mul_apply,abs_mul]
    calc
      _ = (|h t| *|w s|)*|g s| := by ring
      _ ≤ weight s*|g s| := by
        gcongr
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_w s)).trans ((abs_h t).trans (weight_mono hs))
  have A : |h t*prim L (w*g) t|≤size L T g := by
    by_cases H : t≤0
    · apply control le_rfl hl ht hg (cw.mul hg)
      intro s hs
      exact aux s (by rw [abs_of_nonpos H,abs_of_nonpos (hs.2.trans H)];linarith [hs.2])
    · have I := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        ((cw.mul hg).intervalIntegrable L t) ((cw.mul hg).intervalIntegrable t T)
      change prim L (w*g) t+prim t (w*g) T=prim L (w*g) T at I
      rw [hm] at I
      rw [show prim L (w*g) t= -prim t (w*g) T by linarith,mul_neg,abs_neg]
      apply control hl ht le_rfl hg (cw.mul hg)
      intro s hs
      exact aux s (by rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [hs.1])];exact hs.1)
  have B : |w t*prim L (h*g) t|≤size L T g := by
    apply control le_rfl hl ht hg (ch.mul hg)
    intro s _
    simp only [Pi.mul_apply,abs_mul]
    calc
      _ = (|w t| *|h s|)*|g s| := by ring
      _ ≤ weight s*|g s| := by
        gcongr
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_w t)).trans (abs_h s)
  unfold green
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform in both endpoints and hence in the bubble scale, for moment-free data.
The norm is the explicit exponential log-radius moment `size`, not unweighted L¹. -/
theorem uniform_bound {L T t : ℝ} (hl : L≤t) (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hm : prim L (w*g) T=0) : |inverse L T g t|≤3*size L T g := by
  have A := green_bound hl ht hg hm
  have B : |w t*prim L (h*g) T|≤size L T g := by
    apply control le_rfl (hl.trans ht) le_rfl hg (ch.mul hg)
    intro s _
    simp only [Pi.mul_apply,abs_mul]
    calc
      _ = (|w t| *|h s|)*|g s| := by ring
      _ ≤ weight s*|g s| := by
        gcongr
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_w t)).trans (abs_h s)
  rw [inverse_of_moment L T t hm]
  exact (abs_add_le _ _).trans (by linarith)

end PDELibNextR7.TranslationGreen
