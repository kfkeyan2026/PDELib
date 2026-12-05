module

/-
Copyright (c) 2026 PDELib contributors. SPDX-License-Identifier: Apache-2.0
New assembly using the OpenAI math weak flux and smooth-test density interfaces.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.Pullback
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.Scalar

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace PDELib.FunctionSpaces.WeakDerivative

open PDELib.External.OpenAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [BorelSpace X] in
/-- Weak flux identities are unchanged by almost-everywhere changes on the
open test domain. No boundary trace condition is involved. -/
theorem weakFluxEquation_congr_on (μ : Measure X)
    {Ω : Set X} {H H' : X → X} {f f' : X → ℝ}
    (he : WeakFluxEquation μ Ω H f)
    (hH : ∀ᵐ x ∂μ, x ∈ Ω → H x = H' x)
    (hf : ∀ᵐ x ∂μ, x ∈ Ω → f x = f' x) :
    WeakFluxEquation μ Ω H' f' := by
  intro φ hφ hs hsub
  have hl : (∫ x, fderiv ℝ φ x (H' x) ∂μ) = ∫ x, fderiv ℝ φ x (H x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hH] with x hx
    by_cases ht : x ∈ tsupport φ
    · rw [hx (hsub ht)]
    · rw [fderiv_of_notMem_tsupport ℝ ht]
      rfl
  have hr : (∫ x, f' x * φ x ∂μ) = ∫ x, f x * φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    by_cases ht : x ∈ tsupport φ
    · rw [hx (hsub ht)]
    · rw [image_eq_zero_of_notMem_tsupport ht]
      ring
  rw [hl, hr]
  exact he φ hφ hs hsub

/-- A smooth divergence-free frame recovers actual weak directional derivatives
from its flux equations. The hypotheses concern the frame and fluxes, not
regularity or boundary values of the unknown scalar function. -/
theorem weak_derivative_of_flux_frame
    (μ : Measure X) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] {Ω : Set X} (hΩ : IsOpen Ω)
    (a : ι → X → ℝ) (B : ι → X → X)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hB : ∀ i, ContDiff ℝ 1 (B i))
    (v : X) (hframe : ∀ x ∈ Ω, ∑ i, a i x • B i x = v)
    (hcancel : ∀ x ∈ Ω, ∑ i, fderiv ℝ (a i) x (B i x) = 0)
    (u : X → ℝ) (g : ι → X → ℝ)
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hresult : MemLp (fun x => ∑ i, a i x * g i x) 2 μ)
    (he : ∀ i, WeakFluxEquation μ Ω (fun x => u x • B i x) (fun x => -g i x)) :
    HasWeakDirectionalDerivativeOn μ Ω v u (fun x => ∑ i, a i x * g i x) := by
  classical
  apply hasWeakDirectionalDerivativeOn_of_smooth μ hΩ _ _ hu hresult v
  intro φ hφ hs hsub
  let ψ (i : ι) : X → ℝ := fun x => a i x * φ x
  have hψ (i) : ContDiff ℝ ∞ (ψ i) := (ha i).mul hφ
  have hψs (i) : HasCompactSupport (ψ i) := hs.mul_left
  have hψsub (i) : tsupport (ψ i) ⊆ Ω := tsupport_mul_subset_right.trans hsub
  have hD (i) (x : X) : fderiv ℝ (ψ i) x (B i x) =
      a i x * fderiv ℝ φ x (B i x) + fderiv ℝ (a i) x (B i x) * φ x := by
    have hh := congrArg (fun L => L (B i x))
      (((ha i).differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => a i y * φ y) x (B i x) = _ at hh
    simp only [add_apply, smul_apply, smul_eq_mul] at hh
    dsimp only [ψ]
    rw [hh]
    ring
  have hcompact (i) : HasCompactSupport (fun x => fderiv ℝ (ψ i) x (B i x)) := by
    apply (hψs i).fderiv ℝ |>.mono
    intro x hx hz
    exact hx (by dsimp only; rw [hz]; rfl)
  have hcont (i) : Continuous (fun x => fderiv ℝ (ψ i) x (B i x)) :=
    ((hψ i).continuous_fderiv (by simp)).clm_apply (hB i).continuous
  have hli (i) : Integrable (fun x => u x * fderiv ℝ (ψ i) x (B i x)) μ :=
    hu.integrable_mul ((hcont i).memLp_of_hasCompactSupport (p := 2) (hcompact i))
  have hri (i) : Integrable (fun x => g i x * ψ i x) μ :=
    (hg i).integrable_mul ((hψ i).continuous.memLp_of_hasCompactSupport (p := 2) (hψs i))
  have hi (i) : (∫ x, g i x * ψ i x ∂μ) =
      -(∫ x, u x * fderiv ℝ (ψ i) x (B i x) ∂μ) := by
    have hh := he i (ψ i) (hψ i) (hψs i) (hψsub i)
    simp only [map_smul, smul_eq_mul, neg_mul, integral_neg] at hh
    linarith
  have hsum (x : X) : (∑ i, fderiv ℝ (ψ i) x (B i x)) = fderiv ℝ φ x v := by
    by_cases hx : x ∈ tsupport φ
    · simp_rw [hD, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hlinear : (∑ i, a i x * fderiv ℝ φ x (B i x)) = fderiv ℝ φ x v := by
        rw [← hframe x (hsub hx), map_sum]
        simp only [map_smul, smul_eq_mul]
      rw [hlinear, hcancel x (hsub hx), zero_mul, add_zero]
    · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp only [hD, hd, zero_apply, hzero, mul_zero, add_zero,
        Finset.sum_const_zero]
  calc
    (∫ x, (∑ i, a i x * g i x) * φ x ∂μ) = ∑ i, ∫ x, g i x * ψ i x ∂μ := by
      simp_rw [Finset.sum_mul]
      have hx (i) (x) : a i x * g i x * φ x = g i x * ψ i x := by dsimp [ψ]; ring
      simp_rw [hx]
      exact integral_finsetSum _ (fun i _ => hri i)
    _ = -(∑ i, ∫ x, u x * fderiv ℝ (ψ i) x (B i x) ∂μ) := by
      simp_rw [hi, Finset.sum_neg_distrib]
    _ = -(∫ x, u x * fderiv ℝ φ x v ∂μ) := by
      rw [← integral_finsetSum _ (fun i _ => hli i)]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        dsimp only
        rw [← Finset.mul_sum, hsum])

end PDELib.FunctionSpaces.WeakDerivative
