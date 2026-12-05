import PDELibNextR6.Bubble.AngularBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Summable high-frequency bounds for the actual angular Green inverse

Original private PDELib proofs, 2026. The fundamental solutions and actual ODE
inverse are the attributed R6 construction. Keeping exponential decay in its
Green kernel improves the old L1 bound to an explicit O(n^-2) bound for bounded
sources. This proves convergence of actual high-mode series, not interchange of
second derivatives or a complete general-domain PDE inverse. Mathlib supplies
integration and uniformly convergent series infrastructure.
-/
noncomputable section
open Real Set MeasureTheory Filter
namespace PDELibNextR9.HighModeBounds
open PDELibBubble.Jacobi
open PDELibNextR6.AngularGreen

private theorem cq (n : ℝ) : Continuous (q n) :=
  continuous_iff_continuousAt.mpr fun t => (q_deriv n t).continuousAt

theorem kernel_bound {n s t : ℝ} (hn : 0≤n) :
    |q n s*q (-n) t|≤(n+1)^2*Real.exp (n*(s-t)) := by
  have A : |n-z s|≤n+1 := by
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hn]; linarith [abs_z s])
  have B : |-n-z t|≤n+1 := by
    exact (abs_sub _ _).trans (by rw [abs_neg,abs_of_nonneg hn]; linarith [abs_z t])
  unfold q
  rw [show (Real.exp (n*s)*(n-z s))*(Real.exp (-n*t)*(-n-z t))=
    (Real.exp (n*s)*Real.exp (-n*t))*((n-z s)*(-n-z t)) by ring,
    ←Real.exp_add,show n*s+-n*t=n*(s-t) by ring,abs_mul,
    abs_of_pos (Real.exp_pos _),abs_mul]
  have H := mul_le_mul A B (abs_nonneg _) (by positivity : 0≤n+1)
  nlinarith [mul_le_mul_of_nonneg_left H (Real.exp_pos (n*(s-t))).le]

/-- Integral of a decaying one-sided exponential, with no endpoint dependence. -/
theorem exp_left_bound {n : ℝ} (hn : 0<n) (L t : ℝ) :
    (∫ s in L..t, Real.exp (n*(s-t)))≤1/n := by
  have D (s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (n*(s-t))/n)
      (Real.exp (n*(s-t))) s := by
    convert ((((hasDerivAt_id s).sub_const t).const_mul n).exp).div_const n using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=L) (b:=t)
    (fun s _ => D s) ((by fun_prop : Continuous (fun s : ℝ => Real.exp (n*(s-t)))).intervalIntegrable _ _)
  rw [H]
  simp only [sub_self,mul_zero,Real.exp_zero]
  have hp : 0≤Real.exp (n*(L-t))/n := by positivity
  linarith

theorem exp_right_bound {n : ℝ} (hn : 0<n) (t T : ℝ) :
    (∫ s in t..T, Real.exp (n*(t-s)))≤1/n := by
  have D (s : ℝ) : HasDerivAt (fun s : ℝ => -Real.exp (n*(t-s))/n)
      (Real.exp (n*(t-s))) s := by
    convert ((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul n).exp).neg.div_const n using 1
    · rfl
    · simp only [Pi.sub_apply, id_eq, zero_sub, mul_neg, neg_neg]
      field_simp
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=T)
    (fun s _ => D s) ((by fun_prop : Continuous (fun s : ℝ => Real.exp (n*(t-s)))).intervalIntegrable _ _)
  rw [H]
  simp only [sub_self,mul_zero,Real.exp_zero,neg_div]
  have hp : 0≤Real.exp (n*(t-T))/n := by positivity
  linarith

private theorem left_term {n L t M : ℝ} (hn : 0<n) (hLt : L≤t) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ s∈Icc L t, |g s|≤M) :
    |q (-n) t*prim L (q n*g) t|≤(n+1)^2*M/n := by
  have H : |q (-n) t*prim L (q n*g) t|≤
      ∫ s in L..t, ((n+1)^2*M)*Real.exp (n*(s-t)) := by
    unfold prim
    rw [←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs hLt).trans
    apply intervalIntegral.integral_mono_on hLt
      ((continuous_const.mul ((cq n).mul hg)).abs.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ => ((n+1)^2*M)*Real.exp (n*(s-t)))).intervalIntegrable _ _)
    intro s hs
    simp only [Pi.mul_apply,abs_mul]
    have K : |q (-n) t| *|q n s|≤(n+1)^2*Real.exp (n*(s-t)) := by
      simpa only [abs_mul,mul_comm] using kernel_bound (s:=s) (t:=t) hn.le
    have B := mul_le_mul K (hb s hs) (abs_nonneg _) (by positivity : 0≤(n+1)^2*Real.exp (n*(s-t)))
    nlinarith
  rw [intervalIntegral.integral_const_mul] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (exp_left_bound hn L t) (by positivity)).trans_eq (by ring))

private theorem right_term {n t T M : ℝ} (hn : 0<n) (htT : t≤T) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ s∈Icc t T, |g s|≤M) :
    |q n t*prim t (q (-n)*g) T|≤(n+1)^2*M/n := by
  have H : |q n t*prim t (q (-n)*g) T|≤
      ∫ s in t..T, ((n+1)^2*M)*Real.exp (n*(t-s)) := by
    unfold prim
    rw [←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs htT).trans
    apply intervalIntegral.integral_mono_on htT
      ((continuous_const.mul ((cq (-n)).mul hg)).abs.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ => ((n+1)^2*M)*Real.exp (n*(t-s)))).intervalIntegrable _ _)
    intro s hs
    simp only [Pi.mul_apply,abs_mul]
    have K : |q n t| *|q (-n) s|≤(n+1)^2*Real.exp (n*(t-s)) := by
      simpa only [abs_mul] using kernel_bound (s:=t) (t:=s) hn.le
    have B := mul_le_mul K (hb s hs) (abs_nonneg _) (by positivity : 0≤(n+1)^2*Real.exp (n*(t-s)))
    nlinarith
  rw [intervalIntegral.integral_const_mul] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (exp_right_bound hn t T) (by positivity)).trans_eq (by ring))

theorem source_sup_bound {n L T t M : ℝ} (hn : 1<n) (hLt : L≤t) (htT : t≤T)
    (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ s∈Icc L T, |g s|≤M) :
    |source L T n g t|≤2*(n+1)^2*M/(n*W n) := by
  have hn0 : 0<n := by linarith
  have hw : 0<W n := by
    unfold W
    have H : 0<n^2-1 := by nlinarith
    positivity
  have A := left_term hn0 hLt hM hg (fun s hs => hb s ⟨hs.1,hs.2.trans htT⟩)
  have B := right_term hn0 htT hM hg (fun s hs => hb s ⟨hLt.trans hs.1,hs.2⟩)
  unfold source
  rw [abs_div,abs_of_pos hw]
  apply (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add A B)) hw.le).trans_eq
  ring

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

/-- The constructed inverse gains a summable inverse-square frequency factor.
The source is genuinely bounded, not required to decay in angular frequency. -/
theorem inverse_sup_bound {n L T t M : ℝ} (hn : 2≤n) (hLt : L≤t) (htT : t≤T)
    (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ s∈Icc L T, |g s|≤M) :
    |inverse L T n g t|≤12*M/n^2 := by
  have hn1 : 1<n := by linarith
  have hn0 : 0<n := by linarith
  have hw : 0<W n := by
    unfold W
    have H : 0<n^2-1 := by nlinarith
    positivity
  have A := source_sup_bound hn1 hLt htT hM hg hb
  have B := source_sup_bound hn1 (hLt.trans htT) le_rfl hM hg hb
  have R := ratio_bound hn htT
  have C : 8*(n+1)^2/(n*W n)≤12/n^2 := by
    apply (div_le_div_iff₀ (mul_pos hn0 hw) (sq_pos_of_pos hn0)).2
    unfold W
    have H : 0≤(n-2)*(n+1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg n) H]
  unfold PDELibNextR6.AngularGreen.inverse
  rw [show (source L T n g T/q n T)*q n t=source L T n g T*(q n t/q n T) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have D := mul_le_mul_of_nonneg_left R (abs_nonneg (source L T n g T))
  calc
    _ ≤ (8*(n+1)^2/(n*W n))*M := by
      calc
        _ ≤ |source L T n g t| + |source L T n g T| *3 := add_le_add le_rfl D
        _ ≤ 2*(n+1)^2*M/(n*W n) + (2*(n+1)^2*M/(n*W n))*3 :=
          add_le_add A (mul_le_mul_of_nonneg_right B (by norm_num))
        _ = _ := by ring
    _ ≤ (12/n^2)*M := mul_le_mul_of_nonneg_right C hM
    _ = _ := by ring

end PDELibNextR9.HighModeBounds
