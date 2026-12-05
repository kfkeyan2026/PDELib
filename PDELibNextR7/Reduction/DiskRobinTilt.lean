import PDELibNextR7.Reduction.QuantitativeZero
import PDELibBubble.Robin
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A real two-dimensional moving critical point of the disk Robin function.
Original PDELib Lean implementation, 2026; private research only.
The constant tilt is nonzero in the final example. This checks the actual
Robin reduced equation, not a PDE reduction whose error is still unproved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace PDELibNextR7.Reduction.DiskRobinTilt
open PDELib.Elliptic.DiskGreen

/-- The actual Robin gradient, represented in the real Euclidean plane `ℂ`. -/
def gradient (z : ℂ) : ℂ := (1/(Real.pi*(1-‖z‖^2)) : ℝ) • z

/-- Full real directional derivative, valid in every direction, at every disk point. -/
theorem robin_directional {z : ℂ} (hz : ‖z‖ < 1) (w : ℂ) :
    HasDerivAt (fun t : ℝ => robin (z+t • w)) ⟪gradient z,w⟫ 0 := by
  have hd : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have hden : 1-‖z‖^2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hn := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hd.norm_sq).log
    (by simpa using hden)
  have hf : HasDerivAt (fun t : ℝ => -Real.log (1-‖z+t • w‖^2)/(2*Real.pi))
      ⟪gradient z,w⟫ 0 := by
    convert hn.neg.div_const (2*Real.pi) using 1
    simp only [gradient, real_inner_smul_left, zero_smul, add_zero, Pi.sub_apply, zero_sub]
    field_simp
  apply hf.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => ‖z+t • w‖) := by fun_prop
  have he := (isOpen_lt hc continuous_const).mem_nhds (x:=(0:ℝ)) (by simpa using hz)
  filter_upwards [he] with t ht
  exact robin_eq ht

/-- Multiplying the tilted gradient equation by its positive denominator gives
this polynomial vector field without changing its zeros inside the disk. -/
def field (b z : ℂ) := z+(1-‖z‖^2 : ℝ) • b

def fieldDeriv (b z : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + (-(2 • innerSL ℝ z)).smulRight b

theorem field_hasFDerivAt (b z : ℂ) : HasFDerivAt (field b) (fieldDeriv b z) z := by
  convert! (hasFDerivAt_id z).add
    (((hasFDerivAt_const (1:ℝ) z).sub (hasStrictFDerivAt_norm_sq z).hasFDerivAt).smul_const b) using 1
  simp only [fieldDeriv,zero_sub]

theorem field_derivative_bound (b z : ℂ) :
    ‖fieldDeriv b z-ContinuousLinearMap.id ℝ ℂ‖ ≤ 2*‖z‖*‖b‖ := by
  simp only [fieldDeriv,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply,norm_neg,two_smul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by simp only [innerSL_apply_norm]; linarith)) (norm_nonneg b)

theorem field_zero_iff {z : ℂ} (hz : ‖z‖<1) (b : ℂ) :
    field b z=0 ↔ Real.pi • gradient z+b=0 := by
  have hn : 1-‖z‖^2 ≠ 0 := by nlinarith [norm_nonneg z]
  have he : (1-‖z‖^2) • (Real.pi • gradient z+b) = field b z := by
    rw [smul_add,smul_smul]
    simp only [gradient,smul_smul]
    have hs : (1-‖z‖^2)*Real.pi*(1/(Real.pi*(1-‖z‖^2)))=1 := by field_simp
    rw [hs,one_smul];rfl
  rw [←he]
  exact smul_eq_zero_iff_right hn

/-- For every small vector tilt there is one nearby critical point of the
actual Robin function plus a linear functional, with explicit displacement. -/
theorem exists_unique_tilted_center (b : ℂ) (hb : ‖b‖ ≤ 1/8) :
    ∃ z : ℂ, ‖z‖ ≤ 1/4 ∧ Real.pi • gradient z+b=0 ∧
      ‖z‖ ≤ 2*‖b‖ ∧
      (∀ y : ℂ, ‖y‖ ≤ 1/4 → Real.pi • gradient y+b=0 → y=z) ∧
      (b≠0 → z≠0) := by
  obtain ⟨z,hz,hzero,hsize,huniq⟩ := exists_unique_zero (field b) (fieldDeriv b)
    (ContinuousLinearEquiv.refl ℝ ℂ) (0:ℂ) (r:=1/4) (ε:=1/16)
    (by norm_num) (by norm_num)
    (fun x _ => (field_hasFDerivAt b x).hasFDerivWithinAt)
    (by
      intro x hx
      have hx' : ‖x‖ ≤ 1/4 := by simpa using hx
      change ‖fieldDeriv b x-ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
      exact (field_derivative_bound b x).trans (by nlinarith [norm_nonneg x,norm_nonneg b]))
    (by norm_num)
    (by simpa only [field,norm_zero,zero_pow (by norm_num : 2≠0),sub_zero,one_smul,zero_add,ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.refl_apply] using (show ‖b‖ ≤ (1/4:ℝ)/2 by linarith))
  have hz' : ‖z‖ ≤ 1/4 := by simpa using hz
  refine ⟨z,hz',(field_zero_iff (by linarith) b).mp hzero,?_,?_,?_⟩
  · simpa [field] using hsize
  · intro y hy hye
    exact huniq y (by simpa using hy) ((field_zero_iff (by linarith) b).mpr hye)
  · intro hb0 hz0
    apply hb0
    simpa [hz0,field] using hzero

/-- The reduced scalar energy is the actual Robin function with a linear tilt. -/
def energy (b z : ℂ) : ℝ := robin z+⟪b,z⟫/Real.pi

theorem energy_directional {z : ℂ} (hz : ‖z‖<1) (b w : ℂ) :
    HasDerivAt (fun t : ℝ => energy b (z+t • w))
      (⟪gradient z,w⟫+⟪b,w⟫/Real.pi) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  exact (robin_directional hz w).add (((hasDerivAt_const (0:ℝ) b).inner ℝ hd).div_const Real.pi) |>.congr_deriv (by simp)

/-- The center shift is `-b` to cubic order, proved from the actual equation. -/
theorem cubic_displacement {b z : ℂ} (hz : ‖z‖<1)
    (he : Real.pi • gradient z+b=0) (hsize : ‖z‖≤2*‖b‖) :
    ‖z+b‖ ≤ 4*‖b‖^3 := by
  have hf := (field_zero_iff hz b).mpr he
  have heq : z+b=(‖z‖^2 : ℝ) • b := by
    have hz' : z=-((1-‖z‖^2 : ℝ) • b) := eq_neg_of_add_eq_zero_left hf
    calc
      z+b = -((1-‖z‖^2 : ℝ) • b)+b := congrArg (fun x : ℂ => x+b) hz'
      _ = _ := by rw [sub_smul,one_smul]; abel
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hs : ‖z‖^2≤4*‖b‖^2 := by nlinarith [norm_nonneg z,norm_nonneg b]
  calc
    _ ≤ (4*‖b‖^2)*‖b‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg b)
    _ = _ := by ring

/-- A genuine critical point of the tilted Robin energy, in all real directions,
with cubic control of its motion away from the unperturbed center. -/
theorem critical_point_with_expansion (b : ℂ) (hb : ‖b‖≤1/8) :
    ∃ z : ℂ, ‖z‖≤1/4 ∧
      (∀ w : ℂ, HasDerivAt (fun t : ℝ => energy b (z+t • w)) 0 0) ∧
      ‖z+b‖≤4*‖b‖^3 ∧ (b≠0 → z≠0) := by
  obtain ⟨z,hz,he,hsize,_,hne⟩ := exists_unique_tilted_center b hb
  refine ⟨z,hz,?_,cubic_displacement (by linarith) he hsize,hne⟩
  intro w
  have hi := congrArg (fun v : ℂ => ⟪v,w⟫) he
  simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at hi
  convert energy_directional (by linarith : ‖z‖<1) b w using 1
  field_simp
  nlinarith [hi]

/-- A nonzero tilt in two real coordinates moves the critical point. -/
theorem explicit_nonzero_tilt :
    ∃ z : ℂ, ‖z‖ ≤ 1/4 ∧ Real.pi • gradient z+(1/32+Complex.I/32)=0 ∧ z≠0 := by
  have hb : ‖(1/32+Complex.I/32 : ℂ)‖ ≤ 1/8 := by
    calc
      _ ≤ ‖(1/32:ℂ)‖+‖Complex.I/32‖ := norm_add_le _ _
      _ ≤ _ := by norm_num [norm_div]
  obtain ⟨z,hz,he,_,_,hne⟩ := exists_unique_tilted_center (1/32+Complex.I/32) hb
  refine ⟨z,hz,he,hne ?_⟩
  intro h
  have := congrArg Complex.re h
  norm_num at this

end PDELibNextR7.Reduction.DiskRobinTilt
