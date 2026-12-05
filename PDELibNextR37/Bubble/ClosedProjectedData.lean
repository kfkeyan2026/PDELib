import PDELibNextR23.Bubble.ProjectedCoefficient
import PDELibNextR28.Bubble.BubblePotentialParameters
import PDELibNextR36.Bubble.SourceNorm

/-!
# Actual projected bubble and coefficient on the original domain closure

Original private PDELib R37 proofs by OpenAI Codex (contributor closure_r37).
The continuous fields are restrictions of the existing Perron projected bubble,
its physical matching load times exponential, and its difference from the
actual whole-bubble coefficient. Closure estimates use density of the actual
open domain, not a replacement boundary residual. Existing PDELib, Mathlib and
DifferentialGeometry author/license notices are retained. Personal research use.
-/
noncomputable section
open Set Metric
namespace PDELibNextR37.ClosedProjectedData
open PDELibNextR7.MovingProjection
open PDELibNextR36.SourceNorm
open PDELibNextR25.DomainContinuousExtension

/-- The actual Perron-projected bubble is continuous on the entire closure. -/
theorem projected_continuousOn (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    ContinuousOn (projected D (δ^2) ξ) (closure D.region) := by
  have hc : Continuous (core (δ^2) ξ) := continuous_iff_continuousAt.mpr
    (fun z => (core_smooth (sq_pos_of_pos hδ) ξ z).continuousAt)
  exact (hc.continuousOn.add (regularLift_harmonic hd hsep).2).add
    (error_harmonic_bounds (sq_nonneg δ) hd hsep).1.2

/-- The actual projected field in the continuous closed-domain source space. -/
def projectedMap (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) : C(closure D.region,ℝ) :=
  ⟨fun x => projected D (δ^2) ξ x,
    (projected_continuousOn D hδ hd hsep).domRestrict⟩

@[simp] theorem projectedMap_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (x : closure D.region) :
    projectedMap D hδ hd hsep x=projected D (δ^2) ξ x := rfl

/-- The physical matched projected coefficient, including its actual load. -/
def coefficientMap (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) : C(closure D.region,ℝ) :=
  ⟨fun x => PDELibNextR23.ProjectedCoefficient.potential D δ ξ x,
    continuous_const.mul (Real.continuous_exp.comp (projectedMap D hδ hd hsep).continuous)⟩

@[simp] theorem coefficientMap_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (x : closure D.region) :
    coefficientMap D hδ hd hsep x=PDELibNextR23.ProjectedCoefficient.potential D δ ξ x := rfl

/-- Actual continuous coefficient difference; no boundary Laplacian is used. -/
def defectMap (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) : C(closure D.region,ℝ) :=
  PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)-coefficientMap D hδ hd hsep

theorem defectMap_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (x : closure D.region) :
    defectMap D hδ hd hsep x=
      PDELibNextR18.NonlinearCoefficient.potential δ ξ x-
        PDELibNextR23.ProjectedCoefficient.potential D δ ξ x := by
  rw [defectMap,ContinuousMap.sub_apply,PDELibNextR28.BubblePotentialParameters.potential_apply D hδ]
  rw [PDELibNextR18.NonlinearCoefficient.potential,wholeBubble_density (sq_pos_of_pos hδ)]
  rfl

theorem defectMap_eq_residual (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (x : D.region) :
    defectMap D hδ hd hsep ⟨x,subset_closure x.property⟩=gelfandResidual D (δ^2) ξ x := by
  rw [defectMap_apply]
  exact PDELibNextR23.ProjectedCoefficient.potential_difference hδ hd hsep x.property

theorem projectedMap_boundary (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (x : closure D.region) (hx : (x:ℂ)∈frontier D.region) : projectedMap D hδ hd hsep x=0 :=
  projected_boundary (sq_nonneg δ) hd hsep x hx

theorem projectedMap_mem_zeroTrace (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    projectedMap D hδ hd hsep∈PDELibNextR25.DomainPoissonOperator.zeroTrace D := by
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D (projectedMap D hδ hd hsep)=0
  ext x
  exact projected_boundary (sq_nonneg δ) hd hsep x x.property

/-- The background Poisson equation, including the moving centre. -/
theorem projectedMap_equation (D : Domain) {δ d : ℝ} {ξ x : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hx : x∈D.region) :
    -Laplacian.laplacian (projected D (δ^2) ξ) x=
      PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) ⟨x,subset_closure hx⟩ := by
  rw [PDELibNextR28.BubblePotentialParameters.potential_apply D hδ]
  exact projected_equation (sq_pos_of_pos hδ) hd hsep hx

/-- Interior weighted inequalities extend to the actual continuous closure
field. This uses only density and the original positive continuous weight. -/
theorem sourceNorm_le_of_interior (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) (hC : 0≤C)
    (hb : ∀x : D.region,sourceWeight (δ^2) ξ x*|f ⟨x,subset_closure x.property⟩|≤C) :
    sourceNorm D hδ ξ f≤C := by
  apply sourceNorm_le D hδ ξ f hC
  intro x
  have hi (y : ℂ) (hy : y∈D.region) : sourceWeight (δ^2) ξ y*|extend D f y|≤C := by
    rw [extend_apply D f ⟨y,subset_closure hy⟩]
    exact hb ⟨y,hy⟩
  have H := le_on_closure hi
    ((weight_continuous δ ξ).continuousOn.mul (extend D f).continuous.abs.continuousOn)
    continuousOn_const x.property
  simpa only [extend_apply] using H

end PDELibNextR37.ClosedProjectedData
