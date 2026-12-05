module

public import PDELib.External.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.Reflection
public import PDELib.External.DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakLaplacianRegularity

/-!
# Classical regularity at the flat boundary of the upper half-plane

The odd-reflection result gives C¹,α regularity from interior C² regularity,
bounded Laplacian and linear growth towards the zero boundary trace.
The even-reflection result gives C²,α regularity from interior C² regularity,
C¹ regularity up to the boundary, zero normal derivative, and a Hölder source.
Compact support is required. These are planar classical boundary results;
they do not assert H² regularity for arbitrary L² weak solutions or curved domains.

The first two regularity proofs and the private support helper are extracted from
qinz1yang/differential-geometry, BoundaryRegularity.lean, commit
fd2f07fba4c6c102ba626c59153ad98da8f0d442, under Apache-2.0.
The explicit closed-half-plane agreement corollaries below are new wrappers.
-/

@[expose] public noncomputable section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
open PDELib.External.DifferentialGeometry.Analysis

namespace PDELib.Elliptic.Boundary

export PDELib.External.DifferentialGeometry.Analysis (oddReflection evenReflection)

theorem exists_holder_fderiv_oddReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {K B : ℝ} (hc : HasCompactSupport f)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hg : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hB : ∀ z : ℂ, 0 < z.im → ‖Laplacian.laplacian f z‖ ≤ B)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ContDiff ℝ 1 (oddReflection f) ∧
      HolderWith C α (fderiv ℝ (oddReflection f)) := by
  have hfc : ContinuousOn f {z : ℂ | 0 < z.im} :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hΔ : ContinuousOn (Laplacian.laplacian f) {z : ℂ | 0 < z.im} :=
    fun z hz => (hf z hz).continuousAt_laplacian.continuousWithinAt
  apply exists_holder_fderiv_of_bounded_weak_laplacian
    (continuous_oddReflection_of_norm_le_mul_im hfc hg)
    (hasCompactSupport_oddReflection hc) (aestronglyMeasurable_oddReflection hΔ)
    (oddReflection_norm_le_of_bound hB) ?_ hα hα1
  intro φ hφ hcφ
  exact integral_laplacian_smul_oddReflection hφ hcφ hf hg hB

private theorem hasCompactSupport_evenReflection_of_laplacian_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hg : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z) :
    HasCompactSupport (evenReflection g) := by
  have hcΔ : HasCompactSupport (Laplacian.laplacian f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f)
  have hcR := hasCompactSupport_evenReflection hcΔ
  have hzero : EqOn (evenReflection g) (fun _ => 0) (tsupport (evenReflection (Laplacian.laplacian f)))ᶜ := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) (hU := hcR.isClosed.isOpen_compl)
      (hf := (continuous_evenReflection hg).continuousOn) (hg := continuousOn_const)
    filter_upwards [ae_restrict_of_ae (evenReflection_congr_ae hfg),
      ae_restrict_mem hcR.isClosed.measurableSet.compl] with z hz hzK
    rw [← hz, image_eq_zero_of_notMem_tsupport hzK]
  exact HasCompactSupport.intro hcR (fun z hz => hzero hz)

theorem exists_holder_iteratedFDeriv_two_evenReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    (hN : ∀ x : ℝ, fderivWithin ℝ f {z : ℂ | 0 ≤ z.im} x Complex.I = 0)
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z)
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (hg : HolderOnWith K α g {z : ℂ | 0 ≤ z.im}) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 (evenReflection f) ∧
      HolderWith C α (iteratedFDeriv ℝ 2 (evenReflection f)) := by
  have hgc := hg.continuousOn hα
  have hgext := continuous_evenReflection hgc
  have hcg := hasCompactSupport_evenReflection_of_laplacian_eq hc hgc hfg
  obtain ⟨B, hB⟩ := hcg.exists_bound_of_continuous hgext
  have hL : LocallyIntegrable (Laplacian.laplacian f) (volume.restrict {z : ℂ | 0 < z.im}) := by
    apply (hgext.locallyIntegrable.mono_measure (Measure.restrict_le_self)).congr
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const Complex.continuous_im).measurableSet] with z hz
    rw [evenReflection_of_im_nonneg g (show 0 < z.im from hz).le, hfg z hz]
  apply exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian
    (continuous_evenReflection hf.continuousOn) (hasCompactSupport_evenReflection hc)
    hB ?_ hα hα1 (holderWith_evenReflection hg)
  intro φ hφ hcφ
  rw [integral_laplacian_smul_evenReflection hφ hcφ hf hf2 hN hL]
  apply integral_congr_ae
  filter_upwards [evenReflection_congr_ae hfg] with z hz
  rw [hz]

/-- The odd reflection is a C¹,α extension of a zero-Dirichlet function through
the flat boundary. Linear boundary growth is an explicit hypothesis. -/
theorem dirichlet_oddReflection_regularity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {K B : ℝ} (hc : HasCompactSupport f)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hzero : ∀ x : ℝ, f (x : ℂ) = 0)
    (hgrowth : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hDelta : ∀ z : ℂ, 0 < z.im → ‖Laplacian.laplacian f z‖ ≤ B)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ContDiff ℝ 1 (oddReflection f) ∧
      HolderWith C α (fderiv ℝ (oddReflection f)) ∧
      EqOn (oddReflection f) f {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨C, hC, hHolder⟩ := exists_holder_fderiv_oddReflection hc hf hgrowth hDelta hα hα1
  refine ⟨C, hC, hHolder, ?_⟩
  intro z hz
  apply oddReflection_eq_of_im_nonneg f ?_ hz
  intro w hw
  have hwreal : w = (w.re : ℂ) := by
    apply Complex.ext <;> simp [hw]
  rw [hwreal]
  exact hzero w.re

/-- Zero normal derivative and a Hölder Laplacian give a C²,α even extension
agreeing with the original C¹ function on the closed upper half-plane.
Only interior C² regularity is assumed before applying the theorem. -/
theorem neumann_evenReflection_regularity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    (hN : ∀ x : ℝ, fderivWithin ℝ f {z : ℂ | 0 ≤ z.im} x Complex.I = 0)
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z)
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hg : HolderOnWith K α g {z : ℂ | 0 ≤ z.im}) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 (evenReflection f) ∧
      HolderWith C α (iteratedFDeriv ℝ 2 (evenReflection f)) ∧
      EqOn (evenReflection f) f {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨C, hC, hHolder⟩ :=
    exists_holder_iteratedFDeriv_two_evenReflection hc hf hf2 hN hfg hα hα1 hg
  exact ⟨C, hC, hHolder, fun z hz => evenReflection_of_im_nonneg f hz⟩

end PDELib.Elliptic.Boundary
