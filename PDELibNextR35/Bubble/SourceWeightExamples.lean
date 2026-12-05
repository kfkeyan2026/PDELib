import PDELibNextR35.Bubble.SourceWeightBlowup
import PDELibNextR35.Bubble.ExteriorBarrierPhysical

/-!
# Nonzero physical source and moving-centre barrier instances

Original private PDELib R35 proofs by OpenAI Codex (contributor barrier_r35).
These are genuine explicitly defined functions in the inherited physical norm,
not abstract records populated by assumptions. The positive source saturates
its cubic weighted bound at every physical point, and a translated example
checks the exact nonzero barrier Laplacian at scale 1/4. This does not assert a
Dirichlet PDE solution or a concentration-uniform inverse. Retain inherited
PDELib, Mathlib and DifferentialGeometry notices. Private research use only.
-/
noncomputable section
namespace PDELibNextR35.SourceWeightExamples
open PDELibNextR7.MovingProjection (sourceWeight sqDist)
open PDELibNextR34.WeakRescaling (affine blowup)
open SourceWeightBlowup ExteriorBarrierPhysical

/-- A nonzero cubic-tail source saturating the original physical weighted norm. -/
def modelSource (δ : ℝ) (ξ : ℂ) (M : ℝ) (x : ℂ) : ℝ := M/sourceWeight (δ^2) ξ x

private theorem weight_pos {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    0<sourceWeight (δ^2) ξ x := by
  unfold sourceWeight sqDist
  positivity

theorem modelSource_pos {δ M : ℝ} (hδ : 0<δ) (hM : 0<M) (ξ x : ℂ) :
    0<modelSource δ ξ M x := div_pos hM (weight_pos hδ ξ x)

theorem modelSource_weighted {δ M : ℝ} (hδ : 0<δ) (hM : 0≤M) (ξ x : ℂ) :
    sourceWeight (δ^2) ξ x*|modelSource δ ξ M x|=M := by
  unfold modelSource
  rw [abs_of_nonneg (div_nonneg hM (weight_pos hδ ξ x).le)]
  field_simp [(weight_pos hδ ξ x).ne']

theorem modelSource_blowup {δ : ℝ} (hδ : 0<δ) (M : ℝ) (ξ y : ℂ) :
    δ^2*blowup δ ξ (modelSource δ ξ M) y=M/(Real.sqrt (1+‖y‖^2))^3 := by
  unfold blowup modelSource
  rw [weight_affine hδ]
  field_simp

/-- Every centre admits an explicit positive, nontrivial source whose actual
rescaled source satisfies both the global and the cubic exterior bounds. -/
theorem modelSource_bounds {δ M : ℝ} (hδ : 0<δ) (hM : 0≤M) (ξ : ℂ) {y : ℂ}
    (hy : y≠0) :
    |δ^2*blowup δ ξ (modelSource δ ξ M) y|≤M ∧
    |δ^2*blowup δ ξ (modelSource δ ξ M) y|≤M/‖y‖^3 := by
  have hF := (modelSource_weighted hδ hM ξ (affine δ ξ y)).le
  exact ⟨source_bound hδ ξ (modelSource δ ξ M) y hF,
    source_tail hδ ξ (modelSource δ ξ M) hy hF⟩

/-- A translated physical example has a nonzero exact Laplacian and a strictly
positive Jacobi supersolution margin, at a genuinely nonunit scale. -/
theorem barrier_scale_quarter (ξ : ℂ) :
    physical (1/4) 8 ξ (ξ+4)=3/2 ∧
    Laplacian.laplacian (physical (1/4) 8 ξ) (ξ+4)= -1/32 ∧
    (1/64:ℝ)≤-(Laplacian.laplacian (physical (1/4) 8 ξ) (ξ+4)+
      PDELibNextR28.EnergyJacobi.coefficient (1/4) ξ (ξ+4)*physical (1/4) 8 ξ (ξ+4)) := by
  have hd : ‖ξ+(4:ℂ)-ξ‖=(4:ℝ) := by simp
  have hz : ξ+(4:ℂ)≠ξ := by
    intro H
    have : ‖ξ+(4:ℂ)-ξ‖=0 := by rw [H,sub_self,norm_zero]
    linarith
  refine ⟨?_,?_,?_⟩
  · norm_num [physical,ExteriorBarrier.barrier,hd]
  · rw [physical_laplacian hz,hd]
    norm_num
  · have H := physical_strict_supersolution (δ:=(1/4:ℝ)) (R:=8)
      (ξ:=ξ) (z:=ξ+4) (by norm_num) (by norm_num) (by rw [hd]; norm_num)
    norm_num only [hd] at H
    exact H

end PDELibNextR35.SourceWeightExamples
