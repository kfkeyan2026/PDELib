import PDELibNextR7.Coupled.MixedRemainder

/-! Original private PDELib R7 continuation. This extends the verified real-power
Taylor estimates to every positive exponent, including nonintegral superlinear
powers. The two endpoint values bound the actual second derivative on the
relative half-unit ball. R6's real-power derivative and mean-value proofs are
reused; mathlib and its contributors are gratefully acknowledged. -/
noncomputable section
open Real Set
namespace PDELibNextR7.Coupled
open PDELibNextR6.Nonlinear.Sublinear
variable {α : Type*} [TopologicalSpace α]

/-- A finite explicit second-derivative bound on `[-1/2,1/2]`.
It is allowed to vanish, for example at exponent 1. -/
def powerConstant (q : ℝ) : ℝ :=
  |q*(q-1)| *max ((1/2:ℝ)^(q-2)) ((3/2:ℝ)^(q-2))

theorem powerConstant_nonneg (q : ℝ) : 0≤powerConstant q := by
  unfold powerConstant
  apply mul_nonneg (abs_nonneg _)
  exact (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) _).trans (le_max_left _ _)

/-- The second derivative estimate is derived from base monotonicity of real powers,
with a separate branch for negative exponents. -/
theorem power_second_bound (q : ℝ) {v : ℝ} (hv : |v|≤1/2) :
    |q*(q-1)*(1+v)^(q-2)|≤powerConstant q := by
  have hbase : 0<1+v := by linarith [(abs_le.mp hv).1]
  have H : (1+v)^(q-2)≤max ((1/2:ℝ)^(q-2)) ((3/2:ℝ)^(q-2)) := by
    by_cases hq : 0≤q-2
    · exact (Real.rpow_le_rpow hbase.le (by linarith [(abs_le.mp hv).2]) hq).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2)
        (by linarith [(abs_le.mp hv).1]) (by linarith : q-2≤0)).trans (le_max_left _ _)
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hbase.le _)]
  exact mul_le_mul_of_nonneg_left H (abs_nonneg _)

theorem power_slope_bound (q : ℝ) {v : ℝ} (hv : |v|≤1/2) :
    |PDELibNextR6.Nonlinear.Sublinear.slope q v|≤powerConstant q*|v| := by
  have H := (convex_Icc (-(1/2:ℝ)) (1/2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=PDELibNextR6.Nonlinear.Sublinear.slope q) (f':=fun x => q*(q-1)*(1+x)^(q-2))
    (s:=Icc (-(1/2:ℝ)) (1/2:ℝ))
    (fun x hx => (slope_deriv q hx.1).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using power_second_bound q (abs_le.mpr hx))
    (x:=(0:ℝ)) (y:=v) (by norm_num) (abs_le.mp hv)
  simpa [PDELibNextR6.Nonlinear.Sublinear.slope,Real.norm_eq_abs] using H

theorem power_remainder_difference (q : ℝ) {θ v w : ℝ} (_hθ : 0≤θ) (hhalf : θ≤1/2)
    (hv : |v|≤θ) (hw : |w|≤θ) :
    |remainder q v-remainder q w|≤powerConstant q*θ*|v-w| := by
  have H := (convex_Icc (-θ) θ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=remainder q) (f':=PDELibNextR6.Nonlinear.Sublinear.slope q) (s:=Icc (-θ) θ)
    (fun x hx => (remainder_deriv q (by linarith [hx.1])).hasDerivWithinAt)
    (fun x hx => by
      have Q : |x|≤θ := abs_le.mpr hx
      have P := (power_slope_bound q (Q.trans hhalf)).trans
        (mul_le_mul_of_nonneg_left Q (powerConstant_nonneg q))
      simpa only [Real.norm_eq_abs] using P)
    (x:=w) (y:=v) (abs_le.mp hw) (abs_le.mp hv)
  simpa only [Real.norm_eq_abs] using H

theorem power_remainder_quadratic (q : ℝ) {v : ℝ} (hv : |v|≤1/2) :
    |remainder q v|≤powerConstant q*|v|^2 := by
  have H := power_remainder_difference q (v:=v) (w:=0) (θ:=|v|)
    (abs_nonneg v) hv (le_refl _) (by simp)
  simpa [remainder,pow_two,mul_assoc] using H

/-- The bounded-continuous remainder for every positive exponent. -/
def generalMap {q : ℝ} (hq : 0<q) (v : Functions α) (hv : ‖v‖≤1/2) : Functions α :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => remainder q (v x))
    (by unfold remainder; exact (((continuous_const.add v.continuous).rpow_const
      (fun _ => Or.inr hq.le)).sub continuous_const).sub (continuous_const.mul v.continuous))
    (powerConstant q*‖v‖^2) (fun x => by
      have A : |v x|≤‖v‖ := v.norm_coe_le_norm x
      have H := power_remainder_quadratic q (A.trans hv)
      simpa only [Real.norm_eq_abs] using H.trans (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 A) (powerConstant_nonneg q)))

@[simp] theorem generalMap_apply {q : ℝ} (hq : 0<q) (v : Functions α) (hv : ‖v‖≤1/2) (x : α) :
    generalMap hq v hv x=remainder q (v x) := rfl

theorem generalMap_bound {q : ℝ} (hq : 0<q) (v : Functions α) (hv : ‖v‖≤1/2) :
    ‖generalMap hq v hv‖≤powerConstant q*‖v‖^2 := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (powerConstant_nonneg q) (sq_nonneg _))).2
  intro x
  have A : |v x|≤‖v‖ := v.norm_coe_le_norm x
  exact (power_remainder_quadratic q (A.trans hv)).trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 A) (powerConstant_nonneg q))

theorem generalMap_difference {q θ : ℝ} (hq : 0<q) (hθ : 0≤θ) (hhalf : θ≤1/2)
    (v w : Functions α) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖generalMap hq v (hv.trans hhalf)-generalMap hq w (hw.trans hhalf)‖≤
      powerConstant q*θ*‖v-w‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (mul_nonneg (powerConstant_nonneg q) hθ) (norm_nonneg _))).2
  intro x
  have A : |v x|≤θ := (v.norm_coe_le_norm x).trans hv
  have B : |w x|≤θ := (w.norm_coe_le_norm x).trans hw
  exact (power_remainder_difference q hθ hhalf A B).trans
    (mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm x)
      (mul_nonneg (powerConstant_nonneg q) hθ))

def scaledGeneral {q b θ : ℝ} (hq : 0<q) (hb : 0<b)
    (hhalf : b*θ≤1/2) (v : Functions α) (hv : ‖v‖≤θ) : Functions α :=
  b⁻¹ • generalMap hq (b • v) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left hv hb.le).trans hhalf)

@[simp] theorem scaledGeneral_apply {q b θ : ℝ} (hq : 0<q) (hb : 0<b)
    (hhalf : b*θ≤1/2) (v : Functions α) (hv : ‖v‖≤θ) (x : α) :
    scaledGeneral hq hb hhalf v hv x=b⁻¹*remainder q (b*v x) := rfl

theorem scaledGeneral_bound {q b θ : ℝ} (hq : 0<q) (hb : 0<b)
    (hhalf : b*θ≤1/2) (v : Functions α) (hv : ‖v‖≤θ) :
    ‖scaledGeneral hq hb hhalf v hv‖≤b*powerConstant q*‖v‖^2 := by
  unfold scaledGeneral
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
  calc
    _ ≤ b⁻¹*(powerConstant q*‖b • v‖^2) :=
      mul_le_mul_of_nonneg_left (generalMap_bound hq _ _) (inv_nonneg.mpr hb.le)
    _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb];field_simp

theorem scaledGeneral_difference {q b θ : ℝ} (hq : 0<q) (hb : 0<b)
    (hθ : 0≤θ) (hhalf : b*θ≤1/2) (v w : Functions α) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖scaledGeneral hq hb hhalf v hv-scaledGeneral hq hb hhalf w hw‖≤
      b*powerConstant q*θ*‖v-w‖ := by
  have Av : ‖b • v‖≤b*θ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb];gcongr
  have Aw : ‖b • w‖≤b*θ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb];gcongr
  have H := generalMap_difference hq (mul_nonneg hb.le hθ) hhalf (b • v) (b • w) Av Aw
  unfold scaledGeneral
  rw [←smul_sub (b⁻¹) (generalMap hq (b • v) (Av.trans hhalf))
    (generalMap hq (b • w) (Aw.trans hhalf)),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
  calc
    _ ≤ b⁻¹*(powerConstant q*(b*θ)*‖b • v-b • w‖) :=
      mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hb.le)
    _ = _ := by rw [←smul_sub b v w,norm_smul,Real.norm_eq_abs,abs_of_pos hb];field_simp

end PDELibNextR7.Coupled
