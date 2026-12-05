import PDELibNextR25.Bubble.GeneralDomainPoissonAlgebra
import PDELibNextR24.Bubble.GeneralDomainContinuousBounds

/-!
# Actual linearity of the continuous-source whole-domain Poisson solver

Original private PDELib R25 proofs by OpenAI Codex /poisson_algebra_r25.
The precise R22 normalized convolutions are linear by integrability and
actual Bochner integral identities. Classical uniqueness gives linearity of
the corresponding actual R24 solutions. These identities pass through the
proved Banach limits, including the actual original-boundary zero extensions.
No uniqueness among arbitrary weak candidates is assumed. Mathlib, inherited
PDELib and qinz1yang/differential-geometry authorship and notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology BoundedContinuousFunction Convolution
namespace PDELibNextR25.GeneralDomainContinuousAlgebra
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakApproximation
open PDELibNextR24.GeneralDomainContinuousPoisson
open GeneralDomainPoissonAlgebra (compact_smul)

/-- Exact additivity of the actual normalized compact smoothing kernels. -/
theorem smooth_add {f q : ℂ → ℝ} (hf : Continuous f) (hq : Continuous q) (n : ℕ) :
    smooth (f+q) n=smooth f n+smooth q n := by
  exact ((mollifier n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier n).continuous_normed.locallyIntegrable hf).distrib_add
    ((mollifier n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier n).continuous_normed.locallyIntegrable hq)

/-- Exact scalar linearity of the actual normalized convolution. -/
theorem smooth_smul (f : ℂ → ℝ) (c : ℝ) (n : ℕ) :
    smooth (c • f) n=c • smooth f n := convolution_smul

/-- Compact source addition commutes with the genuine zero-extended classical approximants. -/
theorem approximant_add (D : Domain) {f q : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hqc : HasCompactSupport q) (hq : Continuous q) (n : ℕ) :
    approximant D (hfc.add hqc) (hf.add hq) n=
      approximant D hfc hf n+approximant D hqc hq n := by
  apply BoundedContinuousFunction.ext
  intro x
  change approximant D (hfc.add hqc) (hf.add hq) n x=
    approximant D hfc hf n x+approximant D hqc hq n x
  by_cases hx : x∈closure D.region
  · rw [approximant_on D (hfc.add hqc) (hf.add hq) n hx,
      approximant_on D hfc hf n hx,approximant_on D hqc hq n hx,smooth_add hf hq]
    have hz : (fun _ : ℂ => (0:ℝ))+(fun _=>0)=(fun _=>0) := by funext z; simp
    simpa only [hz,Pi.add_apply] using
      GeneralDomainPoissonAlgebra.solution_add D
        (smooth_compact hfc n) ((smooth_contDiff hf n).of_le (by simp))
        (smooth_compact hqc n) ((smooth_contDiff hq n).of_le (by simp))
        (g:=fun _=>0) (h:=fun _=>0) continuousOn_const continuousOn_const hx
  · rw [approximant_off D (hfc.add hqc) (hf.add hq) n hx,
      approximant_off D hfc hf n hx,approximant_off D hqc hq n hx,add_zero]

/-- Constant scaling commutes with the actual zero-extended approximants. -/
theorem approximant_smul (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (c : ℝ) (n : ℕ) :
    approximant D (compact_smul hc c) (hf.const_smul c) n=
      c • approximant D hc hf n := by
  apply BoundedContinuousFunction.ext
  intro x
  change approximant D (compact_smul hc c) (hf.const_smul c) n x=
    c*approximant D hc hf n x
  by_cases hx : x∈closure D.region
  · rw [approximant_on D (compact_smul hc c) (hf.const_smul c) n hx,
      approximant_on D hc hf n hx,smooth_smul]
    have hz : c • (fun _ : ℂ => (0:ℝ))=(fun _=>0) := by funext z; simp
    simpa only [hz,Pi.smul_apply,smul_eq_mul] using
      GeneralDomainPoissonAlgebra.solution_smul D (smooth_compact hc n)
        ((smooth_contDiff hf n).of_le (by simp)) (g:=fun _=>0) continuousOn_const c hx
  · rw [approximant_off D (compact_smul hc c) (hf.const_smul c) n hx,
      approximant_off D hc hf n hx,mul_zero]

/-- Genuine Banach-limit source additivity on the entire zero-extended plane. -/
theorem solution_add (D : Domain) {f q : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hqc : HasCompactSupport q) (hq : Continuous q) :
    solution D (hfc.add hqc) (hf.add hq)=solution D hfc hf+solution D hqc hq := by
  apply BoundedContinuousFunction.ext
  intro x
  have H : Tendsto (fun n=>approximant D (hfc.add hqc) (hf.add hq) n x)
      atTop (𝓝 (solution D hfc hf x+solution D hqc hq x)) := by
    convert ((solution_uniform D hfc hf).tendsto_at x).add
      ((solution_uniform D hqc hq).tendsto_at x) using 1
    ext n
    exact congrArg (fun u : ℂ →ᵇ ℝ => u x) (approximant_add D hfc hf hqc hq n)
  exact tendsto_nhds_unique ((solution_uniform D (hfc.add hqc) (hf.add hq)).tendsto_at x) H

/-- Genuine scalar linearity of the canonical continuous-source solution. -/
theorem solution_smul (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (c : ℝ) :
    solution D (compact_smul hc c) (hf.const_smul c)=c • solution D hc hf := by
  apply BoundedContinuousFunction.ext
  intro x
  have H : Tendsto (fun n=>approximant D (compact_smul hc c) (hf.const_smul c) n x)
      atTop (𝓝 (c*solution D hc hf x)) := by
    convert tendsto_const_nhds.mul ((solution_uniform D hc hf).tendsto_at x) using 1
    ext n
    exact congrArg (fun u : ℂ →ᵇ ℝ => u x) (approximant_smul D hc hf c n)
  exact tendsto_nhds_unique ((solution_uniform D (compact_smul hc c)
    (hf.const_smul c)).tendsto_at x) H

/-- The actual canonical continuous zero-source solution is zero everywhere. -/
theorem solution_zero (D : Domain) (hc : HasCompactSupport (fun _ : ℂ => (0:ℝ))) :
    solution D hc continuous_const=0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  simpa only [zero_mul,zero_div] using norm_le D hc continuous_const hR.le (le_refl 0)
    hgeometry (fun _ _ => by simp : ∀z∈D.region,|(0:ℝ)|≤0)

end PDELibNextR25.GeneralDomainContinuousAlgebra
