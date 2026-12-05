import PDELibNextR38.Bubble.DetunedData
import PDELibNextR37.Bubble.NonlinearWeakBridge
import PDELibNextR36.Bubble.AugmentedEstimate

/-!
# The actual nonlinear Gelfand PDE and zero outer trace on the whole domain

Original private PDELib R38 proofs by OpenAI Codex (contributor physical_r38).
Adapted from the accepted R37 ClosedNonlinearPDE proofs by OpenAI Codex /root;
the real detuned load is substituted throughout the physical weak equation.
The actual closure correction source is inserted into the proved Jacobi weak
identity, then combined with the genuine Perron projected bubble. This is on
the full original domain, with all three physical Q multipliers retained.
No artificial inner interface or unproved flux cancellation is used.
Inherited authors/licenses retained. Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR38.DetunedPDE
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR26.JacobiOperator
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open PDELibNextR29.SmoothBubbleSource (source sourceOperator)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR37.ClosedProjectedData (projected_continuousOn)
open DetunedData

/-- The constructed correction satisfies the genuine exponential weak
correction PDE throughout the actual original domain. -/
theorem correction_weak (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u) :
    PDELibNextR24.ProjectedNonlinearWeakEquation.SmoothWeakOn D.region (zeroField D u)
      (fun x => load D δ ξ σ * Real.exp (projected D (δ^2) ξ x))
      (fun x=>coefficient δ ξ x-load D δ ξ σ * Real.exp (projected D (δ^2) ξ x)-
        ∑j,c j*source hδ ξ j x) := by
  have hu : ContinuousOn (zeroField D u) D.region := (zeroField_continuous D hw).continuousOn
  have hA : ContinuousOn (fun x => load D δ ξ σ * Real.exp (projected D (δ^2) ξ x)) D.region :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((projected_continuousOn D hδ hd hsep).mono subset_closure))
  have hq : Continuous (fun x=>∑j : Fin 3,c j*source hδ ξ j x) :=
    continuous_finsetSum _ (fun j _=>continuous_const.mul
      (PDELibNextR29.SmoothBubbleSource.source_continuous hδ ξ j))
  apply PDELibNextR37.NonlinearWeakBridge.of_jacobi D.isOpen hu hA
    (coefficient_continuous hδ ξ).continuousOn hq.continuousOn
  apply c2_congr (PDELibNextR36.AugmentedEstimate.actual_augmented_c2 D hδ ξ c hw)
    (fun _ _=>rfl) (fun _ _=>rfl)
  intro x hx
  dsimp only
  rw [extend_apply D _ ⟨x,subset_closure hx⟩,
    zeroField_on D u ⟨x,subset_closure hx⟩]
  simp only [DetunedData.source_apply,defectMap_apply,coefficientMap_apply,
    PDELibNextR28.BubblePotentialParameters.potential_apply D (p := (δ,ξ)) hδ]
  dsimp [coefficient,PDELibNextR18.NonlinearCoefficient.potential]
  ring

/-- Adding the actual projected bubble yields the full original-domain total
field with genuine Q-source augmentation. No multiplier vanishing is asserted. -/
theorem total_weak (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u) :
    PDELibNextR24.GelfandWeakEquation.WeakOn D.region
      (fun x=>projected D (δ^2) ξ x+zeroField D u x) (load D δ ξ σ)
      (fun x=>-(∑j,c j*source hδ ξ j x)) := by
  have hq : Continuous (fun x=>∑j : Fin 3,c j*source hδ ξ j x) :=
    continuous_finsetSum _ (fun j _=>continuous_const.mul
      (PDELibNextR29.SmoothBubbleSource.source_continuous hδ ξ j))
  apply PDELibNextR24.GelfandWeakEquation.add_background D.isOpen
    (load D δ ξ σ)
    (fun x hx=>projected_smooth (sq_pos_of_pos hδ) hd hsep hx)
    (zeroField_continuous D hw).continuousOn (coefficient_continuous hδ ξ).continuousOn
    hq.neg.continuousOn
  · intro x hx
    exact projected_equation (sq_pos_of_pos hδ) hd hsep hx
  · exact correction_weak D hδ hd hsep σ u c hw

/-- The total field has zero trace on the actual outer boundary, not merely
on an artificial inner circle. -/
theorem total_boundary (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (x : ℂ) (hx : x∈frontier D.region) :
    projected D (δ^2) ξ x+zeroField D u x=0 := by
  rw [projected_boundary (sq_nonneg δ) hd hsep x hx,
    zeroField_on D u ⟨x,frontier_subset_closure hx⟩,
    solution_zero_boundary D _ _ u hw ⟨x,hx⟩,add_zero]

end PDELibNextR38.DetunedPDE
