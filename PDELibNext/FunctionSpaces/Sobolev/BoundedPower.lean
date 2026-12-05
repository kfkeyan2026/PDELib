module

public import PDELibNext.FunctionSpaces.Sobolev.MoserTameProduct

/-! A polynomial application of the bounded weak Leibniz rule.
The power is strictly positive so the domain can have infinite volume. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Every positive integral power of a bounded Sobolev representative is
bounded Sobolev; the pointwise specified gradient is a distributional one. -/
theorem W1pWitness.positivePower (wf : W1pWitness p f Ω) (hΩ : IsOpen Ω)
    (hf : MemLp f ∞ (volume.restrict Ω)) (n : ℕ) :
    ∃ w : W1pWitness p (fun x => f x ^ (n+1)) Ω,
      w.weakGrad = (fun x => ((n+1 : ℕ) : ℝ) * (f x)^n) • wf.weakGrad ∧
      MemLp (fun x => f x ^ (n+1)) ∞ (volume.restrict Ω) := by
  induction n with
  | zero =>
    have hv : (fun x => f x ^ (0+1:ℕ)) = f := by funext x; simp
    rw [hv]
    exact ⟨wf,by ext x i; simp [Pi.smul_apply'],hf⟩
  | succ n ih =>
    obtain ⟨w,hw,hwb⟩ := ih
    let u := w.boundedProduct wf hΩ hwb hf
    have hv : (fun x => f x ^ (n+2)) = fun x => f x ^ (n+1) * f x := by
      funext x; exact pow_succ _ _
    rw [show n.succ + 1 = n+2 from rfl, hv]
    refine ⟨u,?_,hwb.mul hf⟩
    change f • w.weakGrad + (fun x => f x ^ (n+1)) • wf.weakGrad = _
    rw [hw]
    ext x i
    simp [Pi.smul_apply',PiLp.add_apply,PiLp.smul_apply,pow_succ]
    ring


/-- The quantitative power estimate with its degree factor, for any choice of
weak gradient of the positive integral power. -/
theorem W1pWitness.positivePower_gradient_le (wf : W1pWitness p f Ω) (hΩ : IsOpen Ω)
    (hf : MemLp f ∞ (volume.restrict Ω)) (n : ℕ)
    (w : W1pWitness p (fun x => f x ^ (n+1)) Ω) :
    eLpNorm w.weakGrad p (volume.restrict Ω) ≤
      ((n+1 : ℕ) : ℝ≥0∞) * (eLpNorm f ∞ (volume.restrict Ω))^n *
        eLpNorm wf.weakGrad p (volume.restrict Ω) := by
  obtain ⟨w',hgrad,_⟩ := wf.positivePower hΩ hf n
  rw [eLpNorm_congr_ae (w.weakGrad_ae_eq w' hΩ), hgrad]
  let a (x : E) := ((n+1 : ℕ) : ℝ) * (f x)^n
  have hm : AEStronglyMeasurable a (volume.restrict Ω) :=
    aestronglyMeasurable_const.mul (hf.aestronglyMeasurable.pow _)
  apply (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hm).trans
  apply mul_le_mul_of_nonneg_right _ zero_le
  rw [eLpNorm_exponent_top hm, eLpNorm_exponent_top hf.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Ω)] with x hx
  simp only [a,eNorm_mul,eNorm_pow,Real.eNorm_natCast]
  gcongr

end PDELib.FunctionSpaces.Sobolev
