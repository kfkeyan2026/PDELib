module

public import PDELib.FunctionSpaces.Sobolev.Algebra

/-! Smooth Sobolev representatives and bounded smooth multiplication.
Adapted from DeGiorgi's witness constructions via LE1010, with the exponent
condition and volume convention made explicit in `W1pWitness`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

namespace W1pWitness

/-- A smooth compactly supported function has a canonical Sobolev witness on
each open domain. No boundary trace claim is made. -/
def ofContDiffHasCompactSupport {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    W1pWitness p f Ω where
  one_le := hp
  memLp := (hf.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  weakGrad := fun x => WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
  weakGrad_component_memLp := by
    intro i
    have hderiv : Continuous (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hderiv.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)).mono_measure
      Measure.restrict_le_self
  isWeakGrad := fun i => WeakPartialIdentity.of_contDiff hΩ (hf.of_le (by norm_cast))

/-- Multiplication by a globally bounded smooth factor with bounded first
derivative preserves `W¹ᵖ`. The returned gradient is the actual product rule. -/
def mulSmoothBounded {p : ℝ≥0∞} {f η : E → ℝ} {Ω : Set E}
    (w : W1pWitness p f Ω) (hΩ : IsOpen Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) {C₀ C₁ : ℝ}
    (hη_bound : ∀ x, |η x| ≤ C₀) (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    W1pWitness p (fun x => η x * f x) Ω where
  one_le := w.one_le
  memLp := by
    apply MemLp.of_le_mul (g := f) (c := C₀) w.memLp
    · exact hη.continuous.aestronglyMeasurable.mul w.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (η x)]
        exact mul_le_mul_of_nonneg_right (hη_bound x) (norm_nonneg _)
  weakGrad := fun x => η x • w.weakGrad x +
    WithLp.toLp 2 (fun i => (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
  weakGrad_component_memLp := by
    intro i
    have hfirst : MemLp (fun x => η x * w.weakGrad x i) p (volume.restrict Ω) := by
      apply MemLp.of_le_mul (g := fun x => w.weakGrad x i) (c := C₀)
        (w.weakGrad_component_memLp i)
      · exact hη.continuous.aestronglyMeasurable.mul
          (w.weakGrad_component_memLp i).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs (η x)]
          exact mul_le_mul_of_nonneg_right (hη_bound x) (norm_nonneg _)
    have hderiv_cont : Continuous (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsecond : MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
        p (volume.restrict Ω) := by
      apply MemLp.of_le_mul (g := f) (c := C₁) w.memLp
      · exact hderiv_cont.aestronglyMeasurable.mul w.memLp.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc
            ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ η x‖ := by
              simpa using (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            _ ≤ C₁ := hη_grad_bound x
    exact hfirst.add hsecond
  isWeakGrad := fun i => (w.isWeakGrad i).mul_smooth hΩ hη
    w.function_locallyIntegrable (w.partial_locallyIntegrable i)

end W1pWitness

theorem memW1p_of_contDiff_hasCompactSupport {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : MemW1p p f Ω :=
  (W1pWitness.ofContDiffHasCompactSupport hp hΩ hf hc).memW1p

end PDELib.FunctionSpaces.Sobolev
