module

public import PDELib.FunctionSpaces.Sobolev.CriticalEmbedding
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # First-order Gagliardo–Nirenberg inequality for zero boundary data
在任意欧氏开集上，把零迹函数的临界弱梯度估计与函数值的另一 Lᵃ 范数插值。
指数写为 1/r=(1−θ)/a+θ/p*，其中 p*=dp/(d−p)。 -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PDELib.FunctionSpaces.Sobolev

/-- Interpolated exponent, allowing an endpoint space to be L∞. -/
def interpolationExponent (a b : ℝ≥0∞) (θ : ℝ) : ℝ≥0∞ :=
  ((a / ENNReal.ofReal (1 - θ))⁻¹ + (b / ENNReal.ofReal θ)⁻¹)⁻¹

/-- Log-convexity of the scalar Lp norm on an arbitrary measure space. -/
theorem logConvex_eLpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (a b : ℝ≥0∞)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    eLpNorm f (interpolationExponent a b θ) μ ≤
      eLpNorm f a μ ^ (1 - θ) * eLpNorm f b μ ^ θ := by
  let A := a / ENNReal.ofReal (1 - θ)
  let B := b / ENNReal.ofReal θ
  let : ENNReal.HolderTriple A B (interpolationExponent a b θ) := ENNReal.HolderTriple.of A B
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ'
  let g := fun x => ‖f x‖ ^ (1 - θ)
  let k := fun x => ‖f x‖ ^ θ
  have hg : AEStronglyMeasurable g μ := (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hk : AEStronglyMeasurable k μ := (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have product : g • k = (fun x => ‖f x‖) := by
    funext x
    change ‖f x‖ ^ (1 - θ) * ‖f x‖ ^ θ = _
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) h1.le hθ.le, sub_add_cancel, Real.rpow_one]
  have h := eLpNorm_smul_le_mul_eLpNorm (p := A) (q := B) (r := interpolationExponent a b θ) hg hk
  rw [product, eLpNorm_norm f hf] at h
  simpa only [g,k,A,B,eLpNorm_norm_rpow f hf h1,eLpNorm_norm_rpow f hf hθ,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr h1).ne' ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top] using h

/-- Interpolate the function-value norm with the actual weak-gradient norm.
The right-hand side is finite whenever f has finite Lᵃ norm. -/
theorem MemW01p.gagliardoNirenberg {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {p θ : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    (hθ : 0 < θ) (h1 : θ < 1) (a : ℝ≥0∞) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW01p (ENNReal.ofReal p) f Ω) (w : W1pWitness (ENNReal.ofReal p) f Ω) :
    eLpNorm f (interpolationExponent a (ENNReal.ofReal ((d : ℝ) * p / (d - p))) θ)
        (volume.restrict Ω) ≤
      eLpNorm f a (volume.restrict Ω) ^ (1-θ) *
        (ENNReal.ofReal (Embedding.CGns d p) *
        eLpNorm (fun x => ‖w.weakGrad x‖) (ENNReal.ofReal p) (volume.restrict Ω)) ^ θ :=
  (logConvex_eLpNorm w.memLp.aestronglyMeasurable _ _ hθ h1).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hf.critical_estimate hΩ hp hpd w) hθ.le) _)
end PDELib.FunctionSpaces.Sobolev
