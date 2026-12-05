import PDELibNextR33.Bubble.WholePlaneWeak
import PDELibNextR33.Bubble.JacobiMoments
import PDELibNextR30.Bubble.JacobiDefectModes

/-!
# The actual rational Jacobi span lies in the whole-plane weak kernel

Original private PDELib R33 proofs by OpenAI Codex /root, 2026.
The converse membership is derived from the accepted differentiated rational
equations and genuine integration by parts. All weak pairings are integrable.
The three physical modes and their original normalization are unchanged.
Inherited PDELib, Mathlib and DifferentialGeometry author/license notices
apply. Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR33.WholePlaneMembership
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubbleMomentModes
open PDELibNextR15.WeakRemovableBasic
open PDELibNextR14.PhysicalWeakGeometry (laplacian_support laplacian_continuous)

/-- Classical homogeneous solutions satisfy the actual compact-test identity. -/
theorem of_classical {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (he : ∀ x, Laplacian.laplacian u x + Real.exp (wholeBubble (δ^2) ξ x)*u x = 0) :
    WholePlaneWeak.Equation δ ξ u := by
  intro φ hφ hc
  let V := fun x => Real.exp (wholeBubble (δ^2) ξ x)
  have hV : Continuous V := Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  have hl : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support
  have il : Integrable (fun x => u x * Laplacian.laplacian φ x) :=
    (hu.continuous.mul (laplacian_continuous hφ)).integrable_of_hasCompactSupport hl.mul_left
  have ip : Integrable (fun x => u x * (V x * φ x)) :=
    (hu.continuous.mul (hV.mul hφ.continuous)).integrable_of_hasCompactSupport hc.mul_left.mul_left
  have iq : Integrable (fun x => φ x * Laplacian.laplacian u x) :=
    (hφ.continuous.mul (laplacian_continuous hu)).integrable_of_hasCompactSupport hc.mul_right
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    hφ hc (fun x _ => hu.contDiffAt (x:=x))
  have hr : (∫ x, u x * Laplacian.laplacian φ x) = ∫ x, φ x * Laplacian.laplacian u x := by
    simpa only [smul_eq_mul,mul_comm] using hp.symm
  change (∫ x, u x * (Laplacian.laplacian φ x + V x * φ x))=0
  simp_rw [mul_add]
  rw [integral_add il ip, hr, ← integral_add iq ip]
  have hz : (fun x => φ x * Laplacian.laplacian u x + u x * (V x * φ x)) = fun _ => 0 := by
    funext x
    have h := he x
    change Laplacian.laplacian u x + V x * u x=0 at h
    linear_combination φ x * h
  rw [hz,integral_zero]

theorem jacobi_mem {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (i : Fin 3) :
    WholePlaneWeak.Equation δ ξ (jacobi δ ξ i) := by
  apply of_classical hδ ξ (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 2)
  intro x
  rw [wholeBubble_density (sq_pos_of_pos hδ)]
  have h := PDELibNextR30.JacobiDefectModes.jacobi_equation hδ ξ i x
  change -Laplacian.laplacian (jacobi δ ξ i) x =
    8*δ^2/(δ^2+‖x-ξ‖^2)^2 * jacobi δ ξ i x at h
  dsimp only [sqDist]
  linarith

/-- No representation assumption is used to prove that each finite combination is a weak kernel. -/
theorem combination_mem {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    WholePlaneWeak.Equation δ ξ (JacobiMoments.combination δ ξ a) := by
  intro φ hφ hc
  let V := fun x => Real.exp (wholeBubble (δ^2) ξ x)
  have hV : Continuous V := Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  have ha : Continuous (adjoint V φ) :=
    adjoint_continuous isOpen_univ hV.continuousOn hφ (subset_univ _)
  have hca : HasCompactSupport (adjoint V φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (adjoint_support V φ)
  have hi (i : Fin 3) : Integrable (fun x => a i * (jacobi δ ξ i x * adjoint V φ x)) :=
    ((jacobi_continuous hδ ξ i).mul ha).integrable_of_hasCompactSupport hca.mul_left |>.const_mul (a i)
  have he : (fun x => JacobiMoments.combination δ ξ a x * adjoint V φ x) =
      fun x => ∑ i : Fin 3, a i * (jacobi δ ξ i x * adjoint V φ x) := by
    funext x
    simp only [JacobiMoments.combination,Finset.sum_mul,mul_assoc]
  change (∫ x, JacobiMoments.combination δ ξ a x * adjoint V φ x)=0
  rw [he,integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]
  apply Finset.sum_eq_zero
  intro i _
  have hz : (∫ x, jacobi δ ξ i x * adjoint V φ x)=0 := jacobi_mem hδ ξ i φ hφ hc
  rw [hz,mul_zero]

end PDELibNextR33.WholePlaneMembership
