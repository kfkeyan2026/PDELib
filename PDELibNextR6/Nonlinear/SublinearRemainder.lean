import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! Relative perturbations of a positive profile for sublinear powers.
New proofs written for the private PDELib project, using the derivative and mean-value
APIs of mathlib.  The normalized variable stays in [-1/2,1/2], while the physical
profile may approach zero.  No positive uniform lower bound on the profile is used. -/
noncomputable section
open Real Set
namespace PDELibNextR6.Nonlinear.Sublinear

def remainder (p v : ℝ) := (1+v)^p-1-p*v
def slope (p v : ℝ) := p*((1+v)^(p-1)-1)

theorem remainder_deriv (p : ℝ) {v : ℝ} (hv : -(1/2:ℝ)≤v) :
    HasDerivAt (remainder p) (slope p v) v := by
  have hn : 1+v≠0 := by linarith
  have D := ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hn)).comp v ((hasDerivAt_id v).const_add 1))
  convert ((D.sub_const 1).sub ((hasDerivAt_id v).const_mul p)) using 1
  · rfl
  · simp [slope];ring

theorem slope_deriv (p : ℝ) {v : ℝ} (hv : -(1/2:ℝ)≤v) :
    HasDerivAt (slope p) (p*(p-1)*(1+v)^(p-2)) v := by
  have hn : 1+v≠0 := by linarith
  have D := ((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hn)).comp v ((hasDerivAt_id v).const_add 1))
  convert (D.sub_const 1).const_mul p using 1
  · rfl
  · simp;rw [show p-1-1=p-2 by ring];ring

private theorem second_bound {p v : ℝ} (hp : 0<p) (hp1 : p<1) (hv : -(1/2:ℝ)≤v) :
    |p*(p-1)*(1+v)^(p-2)|≤1 := by
  have pos : 0<1+v := by linarith
  have A : (1+v)^(p-2)≤(1/2:ℝ)^(p-2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
  have B : (1/2:ℝ)^(p-2)≤(1/2:ℝ)^(-2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have E : (1/2:ℝ)^(-2:ℝ)=4 := by norm_num
  have P : 0≤(1+v)^(p-2) := Real.rpow_nonneg pos.le _
  have C : p*(1-p)≤1/4 := by nlinarith [sq_nonneg (p-1/2)]
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_neg (by linarith : p-1<0),abs_of_nonneg P]
  rw [E] at B
  nlinarith [mul_le_mul_of_nonneg_left (A.trans B) (show 0≤p*(1-p) by positivity)]

/-- The derivative of the normalized nonlinear remainder vanishes linearly at zero. -/
theorem slope_bound {p v : ℝ} (hp : 0<p) (hp1 : p<1) (hv : |v|≤1/2) :
    |slope p v|≤|v| := by
  have H := (convex_Icc (-(1/2:ℝ)) (1/2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=slope p) (f':=fun x => p*(p-1)*(1+x)^(p-2))
    (s:=Icc (-(1/2:ℝ)) (1/2:ℝ))
    (fun x hx => (slope_deriv p hx.1).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using second_bound hp hp1 hx.1)
    (x:=(0:ℝ)) (y:=v) (by norm_num) (abs_le.mp hv)
  simpa [slope,Real.norm_eq_abs] using H

/-- On a relative ball of radius θ≤1/2, the remainder is θ-Lipschitz. -/
theorem remainder_difference {p θ v w : ℝ} (hp : 0<p) (hp1 : p<1)
    (_hθ : 0≤θ) (hhalf : θ≤1/2) (hv : |v|≤θ) (hw : |w|≤θ) :
    |remainder p v-remainder p w|≤θ*|v-w| := by
  have H := (convex_Icc (-θ) θ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=remainder p) (f':=slope p) (s:=Icc (-θ) θ)
    (fun x hx => (remainder_deriv p (by linarith [hx.1])).hasDerivWithinAt)
    (fun x hx => by
      have Q : |x|≤θ := abs_le.mpr hx
      exact (show ‖slope p x‖≤|x| by simpa only [Real.norm_eq_abs] using slope_bound hp hp1 (Q.trans hhalf)).trans Q)
    (x:=w) (y:=v) (abs_le.mp hw) (abs_le.mp hv)
  simpa only [Real.norm_eq_abs] using H

/-- A quadratic Taylor estimate with a uniform constant over all 0<p<1. -/
theorem remainder_quadratic {p v : ℝ} (hp : 0<p) (hp1 : p<1) (hv : |v|≤1/2) :
    |remainder p v|≤|v|^2 := by
  have H := remainder_difference (v:=v) (w:=0) (θ:=|v|) hp hp1 (abs_nonneg v) hv (le_refl |v|) (by simp)
  simpa [remainder,pow_two] using H

/-- Physical Taylor remainder, using the real power of a nonnegative background. -/
def physicalRemainder (p U φ : ℝ) := (U+φ)^p-U^p-p*U^(p-1)*φ

theorem physical_normalization {p U v : ℝ} (hp : 0<p) (hU : 0≤U) (hv : |v|≤1/2) :
    physicalRemainder p U (U*v)=U^p*remainder p v := by
  obtain rfl | hpos := hU.eq_or_lt
  · simp [physicalRemainder,Real.zero_rpow hp.ne']
  · have Q : U^(p-1)*U=U^p := by
      calc
        U^(p-1)*U=U^(p-1)*U^(1:ℝ) := by rw [Real.rpow_one]
        _=U^p := by rw [←Real.rpow_add hpos];congr 1;ring
    have H : 0≤1+v := by linarith [(abs_le.mp hv).1]
    unfold physicalRemainder remainder
    rw [show U+U*v=U*(1+v) by ring,Real.mul_rpow hU H]
    linear_combination -p*v*Q

/-- Weighted estimate valid even where U=0, because relative perturbations vanish there. -/
theorem physical_weighted {p U v : ℝ} (hp : 0<p) (hp1 : p<1) (hU : 0≤U) (hv : |v|≤1/2) :
    |physicalRemainder p U (U*v)|≤U^p*|v|^2 := by
  rw [physical_normalization hp hU hv,abs_mul,abs_of_nonneg (Real.rpow_nonneg hU _)]
  exact mul_le_mul_of_nonneg_left (remainder_quadratic hp hp1 hv) (Real.rpow_nonneg hU _)

/-- The physical quadratic estimate has its natural singular weight U^(p-2). -/
theorem physical_quadratic {p U φ : ℝ} (hp : 0<p) (hp1 : p<1) (hU : 0<U)
    (hφ : |φ|≤U/2) : |physicalRemainder p U φ|≤U^(p-2)*|φ|^2 := by
  have rel : |φ/U|≤1/2 := by
    rw [abs_div,abs_of_pos hU]
    apply (div_le_iff₀ hU).2
    linarith
  have H := physical_weighted hp hp1 hU.le rel
  have E : U*(φ/U)=φ := by field_simp
  rw [E] at H
  have Q : U^(p-2)*U^2=U^p := by
    rw [←Real.rpow_two,←Real.rpow_add hU]
    congr 1;ring
  have R : U^p*|φ/U|^2=U^(p-2)*|φ|^2 := by
    rw [abs_div,abs_of_pos hU,div_pow,←Q]
    field_simp
  exact H.trans_eq R

/-- Weighted difference estimate, uniform as the background vanishes. -/
theorem physical_difference {p U θ v w : ℝ} (hp : 0<p) (hp1 : p<1) (hU : 0≤U)
    (hθ : 0≤θ) (hhalf : θ≤1/2) (hv : |v|≤θ) (hw : |w|≤θ) :
    |physicalRemainder p U (U*v)-physicalRemainder p U (U*w)|≤U^p*θ*|v-w| := by
  rw [physical_normalization hp hU (hv.trans hhalf),physical_normalization hp hU (hw.trans hhalf),
    ←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg hU _)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (remainder_difference hp hp1 hθ hhalf hv hw) (Real.rpow_nonneg hU _)

/-- The difference estimate in physical variables, with the singular first-order
weight. The two perturbations are independent and constrained only by the same relative
radius. No uniform positive lower bound on U occurs in the statement. -/
theorem physical_lipschitz {p U θ φ ψ : ℝ} (hp : 0<p) (hp1 : p<1) (hU : 0<U)
    (hθ : 0≤θ) (hhalf : θ≤1/2) (hφ : |φ|≤θ*U) (hψ : |ψ|≤θ*U) :
    |physicalRemainder p U φ-physicalRemainder p U ψ|≤U^(p-1)*θ*|φ-ψ| := by
  have A : |φ/U|≤θ := by
    rw [abs_div,abs_of_pos hU]
    exact (div_le_iff₀ hU).2 hφ
  have B : |ψ/U|≤θ := by
    rw [abs_div,abs_of_pos hU]
    exact (div_le_iff₀ hU).2 hψ
  have H := physical_difference hp hp1 hU.le hθ hhalf A B
  have Eφ : U*(φ/U)=φ := by field_simp
  have Eψ : U*(ψ/U)=ψ := by field_simp
  rw [Eφ,Eψ] at H
  have Q : U^(p-1)*U=U^p := by
    calc
      U^(p-1)*U=U^(p-1)*U^(1:ℝ) := by rw [Real.rpow_one]
      _=U^p := by rw [←Real.rpow_add hU];congr 1;ring
  have R : U^p*θ*|φ/U-ψ/U|=U^(p-1)*θ*|φ-ψ| := by
    rw [←sub_div,abs_div,abs_of_pos hU,←Q]
    field_simp
  exact H.trans_eq R

/-- Relative perturbations preserve positivity quantitatively. -/
theorem relative_profile_lower {U v : ℝ} (hU : 0≤U) (hv : |v|≤1/2) :
    U/2≤U+U*v := by
  have H := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hU
  nlinarith

/-- Extension of the physical quadratic inequality through a zero of the profile.
The relative constraint forces φ=0 at U=0; thus the statement does not assert
ordinary differentiability of the sublinear power at zero. -/
theorem physical_quadratic_nonneg {p U φ : ℝ} (hp : 0<p) (hp1 : p<1) (hU : 0≤U)
    (hφ : |φ|≤U/2) : |physicalRemainder p U φ|≤U^(p-2)*|φ|^2 := by
  obtain rfl | hpos := hU.eq_or_lt
  · have E : φ=0 := abs_eq_zero.mp (le_antisymm (by simpa using hφ) (abs_nonneg φ))
    simp [E,physicalRemainder,Real.zero_rpow hp.ne']
  · exact physical_quadratic hp hp1 hpos hφ

/-- The weighted difference inequality also holds at a zero of U when both
perturbations obey the relative constraint. -/
theorem physical_lipschitz_nonneg {p U θ φ ψ : ℝ} (hp : 0<p) (hp1 : p<1) (hU : 0≤U)
    (hθ : 0≤θ) (hhalf : θ≤1/2) (hφ : |φ|≤θ*U) (hψ : |ψ|≤θ*U) :
    |physicalRemainder p U φ-physicalRemainder p U ψ|≤U^(p-1)*θ*|φ-ψ| := by
  obtain rfl | hpos := hU.eq_or_lt
  · have Eφ : φ=0 := abs_eq_zero.mp (le_antisymm (by simpa using hφ) (abs_nonneg φ))
    have Eψ : ψ=0 := abs_eq_zero.mp (le_antisymm (by simpa using hψ) (abs_nonneg ψ))
    simp [Eφ,Eψ]
  · exact physical_lipschitz hp hp1 hpos hθ hhalf hφ hψ

end PDELibNextR6.Nonlinear.Sublinear
