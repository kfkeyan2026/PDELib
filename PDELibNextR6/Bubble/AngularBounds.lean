import PDELibNextR6.Bubble.AngularGreen

/-! Uniform L¹-to-L∞ estimates in all angular frequencies n≥2.
The constants are independent of both log-radius endpoints and hence of the
bubble scale. Original private PDELib proofs based on elementary Green kernels. -/
noncomputable section
open Real MeasureTheory Set
namespace PDELibNextR6.AngularGreen
open PDELibBubble.Jacobi

def mass (L T : ℝ) (g : ℝ → ℝ) := ∫ s in L..T, |g s|

private theorem q_bound {n s t : ℝ} (hn : 0≤n) (hst : s≤t) :
    |q n s*q (-n) t|≤(n+1)^2 := by
  have A : |n-z s|≤n+1 := by
    calc
      _ ≤ |n| + |z s| := abs_sub _ _
      _ ≤ n+1 := by rw [abs_of_nonneg hn]; linarith [abs_z s]
  have B : |-n-z t|≤n+1 := by
    calc
      _ ≤ |-n|+|z t| := abs_sub _ _
      _ ≤ n+1 := by rw [abs_neg,abs_of_nonneg hn];linarith [abs_z t]
  have E : Real.exp (n*s+(-n)*t)≤1 := by rw [Real.exp_le_one_iff];nlinarith
  unfold q
  rw [show (Real.exp (n*s)*(n-z s))*(Real.exp (-n*t)*(-n-z t))=
    (Real.exp (n*s)*Real.exp (-n*t))*((n-z s)*(-n-z t)) by ring,
    ←Real.exp_add,abs_mul,abs_of_pos (Real.exp_pos _),abs_mul]
  calc
    _ ≤ |n-z s| * |-n-z t| := mul_le_of_le_one_left (by positivity) E
    _ ≤ (n+1)^2 := by nlinarith [mul_le_mul A B (abs_nonneg _) (by positivity : 0≤n+1)]

private theorem ratio_bound {n t T : ℝ} (hn : 2≤n) (ht : t≤T) :
    |q n t/q n T|≤3 := by
  have hn1 : 1<n := by linarith
  rw [abs_of_pos (div_pos (q_positive hn1 t) (q_positive hn1 T))]
  apply (div_le_iff₀ (q_positive hn1 T)).2
  have A := abs_le.mp (abs_z t)
  have B := abs_le.mp (abs_z T)
  have E : Real.exp (n*t)≤Real.exp (n*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith))
  unfold q
  calc
    _ ≤ Real.exp (n*T)*(n-z t) := mul_le_mul_of_nonneg_right E (by linarith)
    _ ≤ 3*(Real.exp (n*T)*(n-z T)) := by nlinarith [Real.exp_pos (n*T),
      (mul_nonneg (Real.exp_pos (n*T)).le (show 0≤3*(n-z T)-(n-z t) by linarith))]

private theorem integral_bound {l u : ℝ} (hlu : l≤u) {g v : ℝ → ℝ}
    (hg : Continuous g) (hv : Continuous v) (b C : ℝ)
    (H : ∀ s ∈ Icc l u, |b*v s|≤C) :
    |b*prim l (v*g) u|≤C*mass l u g := by
  unfold prim mass
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hlu).trans ?_
  apply intervalIntegral.integral_mono_on hlu
    ((continuous_const.mul (hv.mul hg)).abs.intervalIntegrable _ _)
    ((continuous_const.mul hg.abs).intervalIntegrable _ _)
  intro s hs
  simpa [abs_mul,←mul_assoc] using mul_le_mul_of_nonneg_right (H s hs) (abs_nonneg (g s))

private theorem cq' (n : ℝ) : Continuous (q n) :=
  continuous_iff_continuousAt.mpr fun t => (q_deriv n t).continuousAt

theorem source_bound {n L T t : ℝ} (hn : 1<n) (hl : L≤t) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    |source L T n g t| ≤ (n+1)^2/W n*mass L T g := by
  have P : 0<W n := by
    have N : 0<n := by linarith
    have H : 0<n^2-1 := by nlinarith
    exact mul_pos (mul_pos (by norm_num) N) H
  have A := integral_bound hl hg (cq' n) (q (-n) t) ((n+1)^2)
    (fun s hs => by simpa [mul_comm] using q_bound (by linarith : 0≤n) hs.2)
  have B := integral_bound ht hg (cq' (-n)) (q n t) ((n+1)^2)
    (fun s hs => q_bound (by linarith : 0≤n) hs.1)
  have M : mass L t g+mass t T g=mass L T g :=
    intervalIntegral.integral_add_adjacent_intervals (hg.abs.intervalIntegrable _ _) (hg.abs.intervalIntegrable _ _)
  unfold source
  rw [abs_div,abs_of_pos P]
  calc
    _ ≤ ((n+1)^2*mass L t g+(n+1)^2*mass t T g)/W n := by
      apply div_le_div_of_nonneg_right _ P.le
      exact (abs_add_le _ _).trans (add_le_add A B)
    _ = _ := by rw [←mul_add,M];ring

theorem uniform {n L T t : ℝ} (hn : 2≤n) (hl : L≤t) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    |inverse L T n g t|≤3*mass L T g := by
  have hn1 : 1<n := by linarith
  have A := source_bound hn1 hl ht hg
  have B := source_bound hn1 (hl.trans ht) le_rfl hg
  have R := ratio_bound hn ht
  have P : 0<W n := by
    have N : 0<n := by linarith
    have H : 0<n^2-1 := by nlinarith
    exact mul_pos (mul_pos (by norm_num) N) H
  have M : 0≤mass L T g := intervalIntegral.integral_nonneg_of_forall (hl.trans ht) (fun _ => abs_nonneg _)
  have C : 4*((n+1)^2/W n)≤3 := by
    have F : 0≤(n-2)*(n+1)*(3*n+1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (by linarith)) (by linarith)
    have N : 4*(n+1)^2 ≤3*W n := by unfold W;nlinarith [F]
    rw [←mul_div_assoc]
    exact (div_le_iff₀ P).mpr N
  unfold inverse
  rw [show (source L T n g T/q n T)*q n t=source L T n g T*(q n t/q n T) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have D : |source L T n g T| * |q n t/q n T|≤3*|source L T n g T| := by
    nlinarith [mul_le_mul_of_nonneg_left R (abs_nonneg (source L T n g T))]
  calc
    _ ≤ 4*((n+1)^2/W n)*mass L T g := by nlinarith
    _ ≤ 3*mass L T g := mul_le_mul_of_nonneg_right C M

end PDELibNextR6.AngularGreen
