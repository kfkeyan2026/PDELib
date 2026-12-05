import PDELibNextR12.Bubble.ScaleSource
import PDELibNextR8.Bubble.FourierHalfLine
import PDELibNextR8.Bubble.LocalFourierSource

/-!
# The radial scale channel in the original physical source norm

Original private PDELib R12 proofs, 2026. The logarithmic first absolute moment
is bounded uniformly for the actual physical source profile. The constructed
rank-one source projection therefore yields a T-independent radial-channel
bound for the actual mean of the domain source. This does not impose a moment
on the solution and is not a full general-domain complementary inverse.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.ScaleProfile
open PDELibBubble.Jacobi (z p prim)
open PDELibBubble.HalfLine (weight total)
open PDELibNextR7.PhysicalSourceNorm (profile profile_nonneg profile_le_exp_two profile_le_exp_neg)
open ScaleSource

theorem profile_integrable {T M : ℝ} (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀t≤T, |g t|≤M*profile t) : IntegrableOn (weight g) (Iic T) := by
  have I := PDELibNextR8.FourierHalfLine.profile_integrable hM hg hb
  have C : Continuous (weight g) := (continuous_const.add continuous_abs).mul hg.abs
  apply I.mono' C.aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold weight;positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg (g t))
  change 1+|t|≤Real.exp |t|+|t|
  linarith [Real.one_le_exp (abs_nonneg t)]

private theorem weighted_negative {M t : ℝ} (hM : 0≤M) (ht : t≤0) {g : ℝ → ℝ}
    (hb : |g t|≤M*profile t) : weight g t≤M*Real.exp t := by
  have G := hb.trans (mul_le_mul_of_nonneg_left (profile_le_exp_two t) hM)
  have W : 1+|t|≤Real.exp (-t) := by
    rw [abs_of_nonpos ht]
    linarith [Real.add_one_le_exp (-t)]
  calc
    _ ≤ Real.exp (-t)*(M*Real.exp (2*t)) :=
      mul_le_mul W G (abs_nonneg _) (Real.exp_pos _).le
    _ = M*Real.exp t := by
      rw [show Real.exp (-t)*(M*Real.exp (2*t))=M*(Real.exp (-t)*Real.exp (2*t)) by ring,
        ←Real.exp_add,show -t+2*t=t by ring]

private theorem weighted_positive {M t : ℝ} (hM : 0≤M) (ht : 0≤t) {g : ℝ → ℝ}
    (hb : |g t|≤M*profile t) : weight g t≤2*M*Real.exp (-t/2) := by
  have G := hb.trans (mul_le_mul_of_nonneg_left (profile_le_exp_neg t) hM)
  have W : 1+|t|≤2*Real.exp (t/2) := by
    rw [abs_of_nonneg ht]
    linarith [Real.add_one_le_exp (t/2)]
  calc
    _ ≤ (2*Real.exp (t/2))*(M*Real.exp (-t)) :=
      mul_le_mul W G (abs_nonneg _) (by positivity)
    _ = 2*M*Real.exp (-t/2) := by
      rw [show (2*Real.exp (t/2))*(M*Real.exp (-t))=2*M*(Real.exp (t/2)*Real.exp (-t)) by ring,
        ←Real.exp_add,show t/2+(-t)=-t/2 by ring]

/-- Unlike the exponential translation weight, the radial first-moment norm
is uniformly bounded by the original physical-profile norm. -/
theorem profile_total_bound {T M : ℝ} (hT : 0≤T) (hM : 0≤M) {g : ℝ → ℝ}
    (hg : Continuous g) (hb : ∀t≤T, |g t|≤M*profile t) : total T (weight g)≤5*M := by
  have C : Continuous (weight g) := (continuous_const.add continuous_abs).mul hg.abs
  apply le_of_tendsto_of_tendsto (from_left (profile_integrable hM hg hb)) tendsto_const_nhds
  filter_upwards [eventually_le_atBot (0:ℝ)] with L hL
  have A : prim L (weight g) 0≤M := by
    have H : (∫t in L..0, weight g t)≤∫t in L..0, M*Real.exp t := by
      apply intervalIntegral.integral_mono_on hL (C.intervalIntegrable _ _)
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)
      intro t ht
      exact weighted_negative hM ht.2 (hb t (ht.2.trans hT))
    rw [intervalIntegral.integral_const_mul,integral_exp,Real.exp_zero] at H
    dsimp [prim]
    nlinarith [mul_nonneg hM (Real.exp_pos L).le]
  have B : prim 0 (weight g) T≤4*M := by
    have H : (∫t in (0:ℝ)..T, weight g t)≤∫t in (0:ℝ)..T, 2*M*Real.exp (-t/2) := by
      apply intervalIntegral.integral_mono_on hT (C.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).intervalIntegrable _ _)
      intro t ht
      exact weighted_positive hM ht.1 (hb t ht.2)
    have E : (∫t in (0:ℝ)..T, Real.exp (-t/2))=2*(1-Real.exp (-T/2)) := by
      have H := intervalIntegral.integral_comp_div (a:=0) (b:=T) Real.exp (by norm_num : (-2:ℝ)≠0)
      simp only [integral_exp,zero_div,Real.exp_zero,smul_eq_mul] at H
      calc
        _ = ∫t in (0:ℝ)..T, Real.exp (t/(-2)) := by
          congr 1;funext t;congr 1;ring
        _ = -2*(Real.exp (T/(-2))-1) := H
        _ = _ := by rw [div_neg,neg_div];ring
    rw [intervalIntegral.integral_const_mul,E] at H
    dsimp [prim]
    nlinarith [mul_nonneg hM (Real.exp_pos (-T/2)).le]
  have E := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (C.intervalIntegrable L 0) (C.intervalIntegrable 0 T)
  change prim L (weight g) 0+prim 0 (weight g) T=prim L (weight g) T at E
  linarith

theorem z_half {T : ℝ} (hT : 1≤T) : 1/2≤z T := by
  have E : (3:ℝ)≤Real.exp (2*T) := by linarith [Real.add_one_le_exp (2*T)]
  unfold z
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

def inverseConstant : ℝ := 30*(1+sourceSize/gram)

theorem inverseConstant_pos : 0 < inverseConstant := by
  have A := sourceSize_nonneg
  have B := gram_pos
  unfold inverseConstant
  positivity

theorem solution_profile_bound {T t M : ℝ} (hT : 1≤T) (ht : t≤T) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀s≤T, |g s|≤M*profile s) :
    |solution T g t| ≤ inverseConstant*M := by
  have A := solution_bound hT (z_half hT) ht hg (profile_integrable hM hg hb)
  have B := profile_total_bound (by linarith) hM hg hb
  have C : 0≤6*(1+sourceSize/gram) := by
    have := sourceSize_nonneg;have := gram_pos;positivity
  exact A.trans ((mul_le_mul_of_nonneg_left B C).trans_eq (by unfold inverseConstant;ring))

theorem coefficient_profile_bound {T M : ℝ} (hT : 1≤T) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀s≤T, |g s|≤M*profile s) :
    |coefficient T g|≤(5/gram)*M := by
  have A := coefficient_bound hg (profile_integrable hM hg hb)
  have B := div_le_div_of_nonneg_right (profile_total_bound (by linarith) hM hg hb) gram_pos.le
  exact A.trans (B.trans_eq (by ring))

end PDELibNextR12.ScaleProfile
