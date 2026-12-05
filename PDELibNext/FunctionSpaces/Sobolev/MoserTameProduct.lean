module

public import PDELibNext.FunctionSpaces.Sobolev.BoundedWeakPairing
public import PDELibNext.FunctionSpaces.Sobolev.WeakProductLocalization
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! First-order tame products of two bounded weak Sobolev functions.
Both factors may be nonsmooth. The proof tests a pair of locally cut-off
representatives by a common even approximate identity. It applies to every
Euclidean open set and every Sobolev exponent from one through infinity. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem exists_ae_abs_bound {μ : Measure E} (hf : MemLp f ∞ μ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᵐ x ∂μ, |f x| ≤ A := by
  obtain ⟨A,hA⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (show eLpNormEssSup f μ < ∞ by
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact hf)
  refine ⟨A,A.coe_nonneg,?_⟩
  filter_upwards [hA] with x hx
  exact (NNReal.coe_le_coe.mpr hx : ‖f x‖ ≤ (A : ℝ))

/-- Distributional Leibniz identity on any open set for two bounded Sobolev
representatives. The displayed terms use their original weak gradients. -/
theorem W1pWitness.weakLeibniz (wf : W1pWitness p f Ω) (wg : W1pWitness p g Ω)
    (hΩ : IsOpen Ω) (hf : MemLp f ∞ (volume.restrict Ω)) (hg : MemLp g ∞ (volume.restrict Ω))
    (i : Fin d) : WeakPartialIdentity i
      (fun x => g x * wf.weakGrad x i + f x * wg.weakGrad x i) (fun x => f x * g x) Ω := by
  intro φ hφ hc hs
  let v := EuclideanSpace.single i (1 : ℝ)
  let D (x : E) := fderiv ℝ φ x v
  have hDsub : tsupport D ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
  have hDc : HasCompactSupport D := hc.of_isClosed_subset (isClosed_tsupport _) hDsub
  have hDcont : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨χ,hχ,hχc,h1,hχΩ,_⟩ :=
    PDELib.External.DifferentialGeometry.Analysis.exists_bump_compact hc hΩ hs
  obtain ⟨Af,hAf,hfb⟩ := exists_ae_abs_bound hf
  obtain ⟨Ag,hAg,hgb⟩ := exists_ae_abs_bound hg
  obtain ⟨hA,hAp,⟨Af',hAbs⟩,hAw⟩ := WeakProductLocalization.compact_pair (i := i)
    hΩ wf hχ hχc hχΩ hAf hfb
  obtain ⟨hB,hBp,⟨Ag',hBbs⟩,hBw⟩ := WeakProductLocalization.compact_pair (i := i)
    hΩ wg hφ hc hs hAg hgb
  have pr := BoundedWeakPairing.integral_by_parts hA hB hAp hBp hAbs hBbs hAw hBw
  let a (x : E) := φ x * (g x * wf.weakGrad x i)
  let b (x : E) := φ x * (f x * wg.weakGrad x i)
  let c (x : E) := D x * (f x * g x)
  have loc {u : E → ℝ} (hu : MemLp u p (volume.restrict Ω)) : LocallyIntegrableOn u Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable wf.one_le)
  have ha : Integrable a := WeakProductLocalization.integrable_test
    (loc (hg.mul (wf.weakGrad_component_memLp i))) hφ.continuous hc hs
  have hb : Integrable b := WeakProductLocalization.integrable_test
    (loc (hf.mul (wg.weakGrad_component_memLp i))) hφ.continuous hc hs
  have hci : Integrable c := WeakProductLocalization.integrable_test
    (loc (hf.mul wg.memLp)) hDcont hDc (hDsub.trans hs)
  have chrom (x : E) (hx : x ∈ tsupport φ) : χ x = 1 ∧ fderiv ℝ χ x = 0 := by
    have h₁ : χ =ᶠ[𝓝 x] 1 := h1.filter_mono (nhds_le_nhdsSet hx)
    refine ⟨h₁.eq_of_nhds,?_⟩
    simpa using (h₁.fderiv_eq (𝕜 := ℝ))
  have leq : (fun x => (χ x * wf.weakGrad x i + fderiv ℝ χ x v * f x) * (φ x * g x)) = a := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨hχx,hχd⟩ := chrom x hx
      simp [a,hχx,hχd]; ring
    · simp [a,image_eq_zero_of_notMem_tsupport hx]
  have req : (fun x => (φ x * wg.weakGrad x i + D x * g x) * (χ x * f x)) = b + c := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp [b,c,(chrom x hx).1]; ring
    · simp [b,c,D,image_eq_zero_of_notMem_tsupport hx,fderiv_of_notMem_tsupport ℝ hx]
  change (∫ x, (χ x * wf.weakGrad x i + fderiv ℝ χ x v * f x) * (φ x * g x)) =
    -(∫ x, (φ x * wg.weakGrad x i + D x * g x) * (χ x * f x)) at pr
  rw [leq, req, integral_add' hb hci] at pr
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
      simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero])]
  have left : (fun x => f x * g x * fderiv ℝ φ x v) = c := by funext x; dsimp [c,D]; ring
  have right : (fun x => (g x * wf.weakGrad x i + f x * wg.weakGrad x i) * φ x) = a + b := by
    funext x; dsimp [a,b]; ring
  change (∫ x, f x * g x * fderiv ℝ φ x v) = _
  rw [left,right,integral_add' ha hb]
  linarith

/-- Witness for the product with the pointwise representative
`g ∇f + f ∇g` as its weak gradient. -/
def W1pWitness.boundedProduct (wf : W1pWitness p f Ω) (wg : W1pWitness p g Ω)
    (hΩ : IsOpen Ω) (hf : MemLp f ∞ (volume.restrict Ω)) (hg : MemLp g ∞ (volume.restrict Ω)) :
    W1pWitness p (fun x => f x * g x) Ω where
  one_le := wf.one_le
  memLp := hf.mul wg.memLp
  weakGrad := g • wf.weakGrad + f • wg.weakGrad
  weakGrad_component_memLp := fun i => by
    simp only [Pi.add_apply,Pi.smul_apply',PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact (hg.fun_mul (wf.weakGrad_component_memLp i)).add (hf.fun_mul (wg.weakGrad_component_memLp i))
  isWeakGrad := fun i => by
    simpa only [Pi.add_apply,Pi.smul_apply',PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      wf.weakLeibniz wg hΩ hf hg i

/-- Sharp first-order tame gradient bound. Both endpoint exponents are included. -/
theorem W1pWitness.boundedProduct_gradient_le (wf : W1pWitness p f Ω) (wg : W1pWitness p g Ω)
    (hΩ : IsOpen Ω) (hf : MemLp f ∞ (volume.restrict Ω)) (hg : MemLp g ∞ (volume.restrict Ω)) :
    eLpNorm (wf.boundedProduct wg hΩ hf hg).weakGrad p (volume.restrict Ω) ≤
      eLpNorm g ∞ (volume.restrict Ω) * eLpNorm wf.weakGrad p (volume.restrict Ω) +
      eLpNorm f ∞ (volume.restrict Ω) * eLpNorm wg.weakGrad p (volume.restrict Ω) :=
  (eLpNorm_add_le (f := g • wf.weakGrad) (g := f • wg.weakGrad) wf.one_le).trans
    (add_le_add (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hg.aestronglyMeasurable)
      (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hf.aestronglyMeasurable))

/-- Zeroth-order product estimate on the same (possibly unbounded) domain. -/
theorem boundedProduct_value_le (hf : MemLp f ∞ (volume.restrict Ω)) :
    eLpNorm (fun x => f x * g x) p (volume.restrict Ω) ≤
      eLpNorm f ∞ (volume.restrict Ω) * eLpNorm g p (volume.restrict Ω) :=
  eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hf.aestronglyMeasurable

/-- The product remains in the bounded Sobolev class on the given open set. -/
theorem MemW1p.bounded_mul (wf : MemW1p p f Ω) (wg : MemW1p p g Ω) (hΩ : IsOpen Ω)
    (hf : MemLp f ∞ (volume.restrict Ω)) (hg : MemLp g ∞ (volume.restrict Ω)) :
    MemW1p p (fun x => f x * g x) Ω ∧ MemLp (fun x => f x * g x) ∞ (volume.restrict Ω) :=
  ⟨(wf.someWitness.boundedProduct wg.someWitness hΩ hf hg).memW1p,hf.mul hg⟩

end PDELib.FunctionSpaces.Sobolev
