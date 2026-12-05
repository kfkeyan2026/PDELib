import PDELibNextR11.Bubble.FourierReconstruction

/-!
# Actual angular high-source complement

Original private PDELib R11 proofs, 2026. The high-source operator removes
precisely the mean and the two first harmonics. Its coefficients, idempotence,
and orthogonality are derived from Mathlib's genuine Fourier Hilbert basis.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR11.FourierProjection
open FourierReconstruction

/-- Projection onto the three low complex Fourier modes, for arbitrary L² data. -/
def lowProject (f : AngularL2) : AngularL2 :=
  ∑ n ∈ lowIndices, fourierCoeff f n • fourierLp (T:=2*Real.pi) 2 n

/-- High angular complement of the mean and both first harmonics. -/
def highProject (f : AngularL2) : AngularL2 := f-lowProject f

theorem lowProject_coefficient (f : AngularL2) (n : ℤ) :
    fourierCoeff (lowProject f) n=if n∈lowIndices then fourierCoeff f n else 0 := by
  rw [←fourierBasis_repr,HilbertBasis.repr_apply_apply]
  simp only [lowProject,inner_sum,inner_smul_right]
  have H := orthonormal_iff_ite.mp (fourierBasis (T:=2*Real.pi)).orthonormal
  have E (i : ℤ) : inner ℂ (fourierBasis n) (fourierLp (T:=2*Real.pi) 2 i)=
      if n=i then 1 else 0 := by
    simpa only [coe_fourierBasis] using H n i
  simp_rw [E]
  simp


/-- Fourier coefficients are Hilbert-space scalar products with actual modes. -/
theorem coefficient_eq_inner (f : AngularL2) (n : ℤ) :
    fourierCoeff f n=inner ℂ (fourierLp (T:=2*Real.pi) 2 n) f := by
  rw [←fourierBasis_repr,HilbertBasis.repr_apply_apply]
  simp only [coe_fourierBasis]

/-- The projection vanishes precisely in the designated three low channels. -/
theorem highProject_coefficient (f : AngularL2) (n : ℤ) :
    fourierCoeff (highProject f) n=if n∈lowIndices then 0 else fourierCoeff f n := by
  rw [coefficient_eq_inner,highProject,inner_sub_right,←coefficient_eq_inner,
    ←coefficient_eq_inner,lowProject_coefficient]
  split_ifs <;> simp

theorem highProject_low_zero (f : AngularL2) (n : ℤ) (hn : n∈lowIndices) :
    fourierCoeff (highProject f) n=0 := by
  rw [highProject_coefficient,ite_eq_left hn]

theorem highProject_high_preserved (f : AngularL2) (n : ℤ) (hn : n∉lowIndices) :
    fourierCoeff (highProject f) n=fourierCoeff f n := by
  rw [highProject_coefficient,ite_eq_right hn]

theorem lowProject_highProject (f : AngularL2) : lowProject (highProject f)=0 := by
  unfold lowProject
  apply Finset.sum_eq_zero
  intro n hn
  rw [highProject_low_zero f n hn,zero_smul]

theorem highProject_idempotent (f : AngularL2) : highProject (highProject f)=highProject f := by
  rw [highProject,lowProject_highProject,sub_zero]

/-- The actual physical high source is this genuine Hilbert-space projection. -/
theorem highProject_source (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    highProject (sourceL2 δ ξ F t)=highSourceL2 δ ξ F t := by
  simp only [highProject,highSourceL2,lowProject,lowSourceL2,sourceL2_coefficient]

theorem highSource_low_zero (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ)
    (n : ℤ) (hn : n∈lowIndices) : fourierCoeff (highSourceL2 δ ξ F t) n=0 := by
  rw [←highProject_source]
  exact highProject_low_zero _ n hn

theorem highSource_high_preserved (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ)
    (n : ℤ) (hn : n∉lowIndices) :
    fourierCoeff (highSourceL2 δ ξ F t) n=coefficient δ ξ F t n := by
  rw [←highProject_source,highProject_high_preserved _ n hn,sourceL2_coefficient]

theorem low_high_orthogonal (f : AngularL2) : inner ℂ (lowProject f) (highProject f)=0 := by
  simp only [lowProject,sum_inner,inner_smul_left]
  apply Finset.sum_eq_zero
  intro n hn
  rw [←coefficient_eq_inner,highProject_low_zero f n hn,mul_zero]

/-- Removing the low modes cannot increase the genuine L² source norm. -/
theorem norm_highProject_le (f : AngularL2) : ‖highProject f‖≤‖f‖ := by
  have H := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (lowProject f) (highProject f) (low_high_orthogonal f)
  have E : lowProject f+highProject f=f := by rw [highProject]; abel
  rw [E] at H
  nlinarith [sq_nonneg ‖lowProject f‖,norm_nonneg (highProject f),norm_nonneg f]

/-- Exact complement membership: the projection fixes precisely data whose
mean and first angular harmonics already vanish. -/
theorem highProject_eq_self_iff (f : AngularL2) :
    highProject f=f ↔ ∀ n∈lowIndices, fourierCoeff f n=0 := by
  constructor
  · intro H n hn
    rw [←H]
    exact highProject_low_zero f n hn
  · intro H
    have Z : lowProject f=0 := by
      unfold lowProject
      apply Finset.sum_eq_zero
      intro n hn
      rw [H n hn,zero_smul]
    rw [highProject,Z,sub_zero]

theorem norm_highSource_le (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    ‖highSourceL2 δ ξ F t‖≤‖sourceL2 δ ξ F t‖ := by
  rw [←highProject_source]
  exact norm_highProject_le _

end PDELibNextR11.FourierProjection
