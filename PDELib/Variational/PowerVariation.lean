module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! # First variation of real subcritical powers on Lᵖ 
计算实指数幂能量沿直线的变分并核验积分所需条件。
-/
@[expose] public section
noncomputable section

open MeasureTheory Filter Metric
open scoped Topology ENNReal

namespace PDELib.Variational
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For `q > 2`, real Lᵠ functions have integrable nonlinear first variation.
The power and the functions are arbitrary and the measure may be infinite. -/
theorem hasDerivAt_integral_abs_rpow_zero {q : ℝ} (hq : 2 < q) {u v : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) μ) (hv : MemLp v (ENNReal.ofReal q) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, |u x + t * v x| ^ q ∂μ)
      (q * ∫ x, |u x| ^ (q - 2) * u x * v x ∂μ) 0 := by
  let F := fun (t : ℝ) (x : X) ↦ |u x + t * v x| ^ q
  let D := fun (t : ℝ) (x : X) ↦ q * |u x + t * v x| ^ (q - 2) * (u x + t * v x) * v x
  let b := fun x ↦ |u x| + |v x|
  have hb x : 0 ≤ b x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hqp : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hqp).ne'
  have hq2 : 0 ≤ q - 2 := by linarith
  have hbi : MemLp b (ENNReal.ofReal q) μ := hu.norm.add hv.norm
  have hbound : Integrable (fun x ↦ q * b x ^ q) μ := by
    have h := hbi.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb _), ENNReal.toReal_ofReal hqp.le]
      using h.const_mul q
  have hau := hu.aestronglyMeasurable
  have hav := hv.aestronglyMeasurable
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have hf := (hau.add (hav.const_mul t)).norm
    exact (Real.continuous_rpow_const hqp.le).comp_aestronglyMeasurable hf
  have hfi : Integrable (F 0) μ := by
    simpa [F, ENNReal.toReal_ofReal hqp.le] using hu.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hDm : AEStronglyMeasurable (D 0) μ := by
    have hpow := (Real.continuous_rpow_const hq2).comp_aestronglyMeasurable hau.norm
    simpa [D, Pi.mul_def] using ((hpow.const_mul q).mul hau).mul hav
  have hderiv (t : ℝ) (x : X) : HasDerivAt (fun s ↦ F s x) (D t x) t := by
    let T := fun s : ℝ ↦ u x + s * v x
    have hT : HasDerivAt T (v x) t := by
      simpa [T] using ((hasDerivAt_id' t).mul_const (v x)).const_add (u x)
    exact (hasDerivAt_abs_rpow (T t) (by linarith : 1 < q)).comp (h := T) t hT
  have hDle (x) (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) : ‖D t x‖ ≤ q * b x ^ q := by
    have htv : |t| ≤ 1 := by simpa [mem_ball, dist_eq_norm] using (show dist t 0 ≤ 1 from ht.le)
    have hus : |u x + t * v x| ≤ b x := (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (le_refl _) ((mul_le_mul_of_nonneg_right htv (abs_nonneg _)).trans_eq (one_mul _)))
    have hvs : |v x| ≤ b x := by dsimp [b]; linarith [abs_nonneg (u x)]
    simp only [D, Real.norm_eq_abs, abs_mul, abs_of_pos hqp,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      _ ≤ q * b x ^ (q - 2) * b x * b x := by gcongr
      _ = q * b x ^ q := by
        rw [mul_assoc q, ← Real.rpow_add_one' (hb x) (show q - 2 + 1 ≠ 0 by linarith), mul_assoc q,
          ← Real.rpow_add_one' (hb x) (show q - 2 + 1 + 1 ≠ 0 by linarith)]
        congr 2
        ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := ball (0 : ℝ) 1) (ball_mem_nhds _ (by norm_num))
    (Eventually.of_forall hmeas) hfi hDm (Eventually.of_forall hDle) hbound
    (Eventually.of_forall fun x t _ ↦ hderiv t x)).2
  convert hd using 1
  simp only [D, zero_mul, add_zero, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ ↦ by ring

end PDELib.Variational
