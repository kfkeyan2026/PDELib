import PDELibNextR22.Bubble.SmoothWeakEquation
import PDELibNextR29.Bubble.SmoothBubbleScaling
import PDELibNextR30.Bubble.EnergyScaling
import PDELibNextR30.Bubble.JacobiDefectModes

/-!
# Actual affine blow-up of the planar weak Jacobi equation

Original private PDELib R34 proofs by OpenAI Codex (contributor rescale_r34).
The test functions, their supports, their Laplacians, and the planar Lebesgue
Jacobian are transported explicitly. The resulting source is δ² F(ξ + δ y).
This file does not assume a weak-equation transport theorem. Mathlib,
DifferentialGeometry, and inherited PDELib authors and notices are acknowledged.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory
open PDELib.External.DifferentialGeometry.Analysis
open PDELibNextR15.WeakRemovableBasic (adjoint)
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)
open PDELibNextR29.SmoothBubbleScaling (rescale rescale_contDiff laplacian_rescale)
namespace PDELibNextR34.WeakRescaling

/-- Physical point corresponding to a blow-up coordinate. -/
def affine (δ : ℝ) (ξ y : ℂ) : ℂ := ξ + δ • y

/-- A physical function observed at the concentrating scale and centre. -/
def blowup (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (y : ℂ) : ℝ := u (affine δ ξ y)

theorem affine_continuous (δ : ℝ) (ξ : ℂ) : Continuous (affine δ ξ) :=
  continuous_const.add (continuous_id.const_smul δ)

theorem affine_inverse {δ : ℝ} (hδ : 0 < δ) (ξ x : ℂ) :
    affine δ ξ (δ⁻¹ • (x-ξ)) = x := by
  simp [affine,hδ.ne']

theorem inverse_affine {δ : ℝ} (hδ : 0 < δ) (ξ y : ℂ) :
    δ⁻¹ • (affine δ ξ y-ξ) = y := by
  simp [affine,hδ.ne']

theorem blowup_continuous {u : ℂ → ℝ} (hu : Continuous u) (δ : ℝ) (ξ : ℂ) :
    Continuous (blowup δ ξ u) := hu.comp (affine_continuous δ ξ)

theorem blowup_continuousOn {Ω : Set ℂ} {u : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (δ : ℝ) (ξ : ℂ) :
    ContinuousOn (blowup δ ξ u) ((affine δ ξ) ⁻¹' Ω) :=
  hu.comp (affine_continuous δ ξ).continuousOn (fun _ hx => hx)

/-- The rescaled test has support inside the actual affine image of its old
compact support, so it is admissible on the original physical domain. -/
theorem tsupport_rescale_subset {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {φ : ℂ → ℝ} (hc : HasCompactSupport φ) :
    tsupport (rescale δ ξ φ) ⊆ affine δ ξ '' tsupport φ := by
  apply closure_minimal _ (hc.image (affine_continuous δ ξ)).isClosed
  intro x hx
  refine ⟨δ⁻¹ • (x-ξ),subset_tsupport φ ?_,affine_inverse hδ ξ x⟩
  exact hx

theorem rescale_compact {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {φ : ℂ → ℝ} (hc : HasCompactSupport φ) : HasCompactSupport (rescale δ ξ φ) :=
  (hc.image (affine_continuous δ ξ)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_rescale_subset hδ ξ hc)

/-- Exact change of variables for any physical density. In dimension two the
pulled-back density acquires δ². This is an identity of actual area integrals. -/
theorem integral_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (f : ℂ → ℝ) :
    (∫ x, f x) = ∫ y, δ^2 * blowup δ ξ f y := by
  calc
    _ = ∫ x, δ⁻¹^2 * (δ^2 * blowup δ ξ f (δ⁻¹ • (x-ξ))) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [blowup,affine_inverse hδ]
      field_simp
    _ = _ := PDELibNextR30.EnergyScaling.integral_rescaled_density hδ ξ
      (fun y => δ^2 * blowup δ ξ f y)

/-- Actual compact-test transport of Δu + V u = F. The transformed potential
and source both carry δ², with no regularity assumption beyond the test class. -/
theorem c2WeakOn_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {Ω : Set ℂ} {u V F : ℂ → ℝ} (hw : C2WeakOn Ω u V F) :
    C2WeakOn ((affine δ ξ) ⁻¹' Ω) (blowup δ ξ u)
      (fun y => δ^2 * blowup δ ξ V y) (fun y => δ^2 * blowup δ ξ F y) := by
  intro φ hφ hc hs
  have hs' : tsupport (rescale δ ξ φ) ⊆ Ω := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := tsupport_rescale_subset hδ ξ hc hx
    exact hs hy
  have he := hw (rescale δ ξ φ) (rescale_contDiff hφ δ ξ)
    (rescale_compact hδ ξ hc) hs'
  have hL : (∫ x, u x * adjoint V (rescale δ ξ φ) x) =
      ∫ y, blowup δ ξ u y * adjoint (fun z => δ^2 * blowup δ ξ V z) φ y := by
    calc
      _ = ∫ x, δ⁻¹^2 * (blowup δ ξ u (δ⁻¹ • (x-ξ)) *
          adjoint (fun z => δ^2 * blowup δ ξ V z) φ (δ⁻¹ • (x-ξ))) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [adjoint,laplacian_rescale hφ,blowup,affine_inverse hδ,rescale]
        field_simp
      _ = _ := PDELibNextR30.EnergyScaling.integral_rescaled_density hδ ξ
        (fun y => blowup δ ξ u y * adjoint (fun z => δ^2 * blowup δ ξ V z) φ y)
  have hR : (∫ x, F x * rescale δ ξ φ x) =
      ∫ y, (δ^2 * blowup δ ξ F y) * φ y := by
    rw [integral_blowup hδ ξ]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [blowup,rescale,inverse_affine hδ]
    ring
  exact hL.symm.trans (he.trans hR)

/-- The actual concentrating Jacobi potential becomes exactly the unit-centred
potential. No remainder potential is introduced. -/
theorem coefficient_blowup {δ : ℝ} (hδ : 0 < δ) (ξ y : ℂ) :
    δ^2 * blowup δ ξ (PDELibNextR28.EnergyJacobi.coefficient δ ξ) y =
      PDELibNextR28.EnergyJacobi.coefficient 1 0 y := by
  unfold blowup
  rw [PDELibNextR30.JacobiDefectModes.coefficient_scaling hδ,inverse_affine hδ]
  field_simp

/-- Exact rescaling of an actual weak physical Jacobi equation on any domain. -/
theorem jacobi_c2WeakOn_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {Ω : Set ℂ} {u F : ℂ → ℝ}
    (hw : C2WeakOn Ω u (PDELibNextR28.EnergyJacobi.coefficient δ ξ) F) :
    C2WeakOn ((affine δ ξ) ⁻¹' Ω) (blowup δ ξ u)
      (PDELibNextR28.EnergyJacobi.coefficient 1 0) (fun y => δ^2 * blowup δ ξ F y) := by
  simpa only [coefficient_blowup hδ] using c2WeakOn_blowup hδ ξ hw

end PDELibNextR34.WeakRescaling
