import PDELibNextR30.Bubble.JacobiDefect
import PDELibNextR30.Bubble.JacobiSourceTransfer

/-!
# Original-domain response to the actual annular Jacobi cutoff sources

Original private PDELib R30 proofs by OpenAI Codex /root. This specializes the
proved source-transfer identity to the genuine Liouville bubble coefficient.
Every source equals a finite sum of the actual annular cutoff errors whose
support and scale bound were derived from the three classical mode equations.
It supplies no concentrating inverse or automatic multiplier cancellation.
All inherited PDELib, Mathlib and DifferentialGeometry credits remain in force.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR30.PhysicalJacobiSources
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR29

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The actual linear source map for the actual moving Liouville potential. -/
def sourceOperator (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (Fin 3→ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  JacobiSourceTransfer.defect D hδ ξ
    (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))

theorem sourceOperator_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3→ℝ) (x : closure D.region) :
    sourceOperator D hδ ξ a x=∑ i : Fin 3,a i*JacobiDefect.defect hδ ξ i x := by
  change (SmoothBubbleSource.sourceOperator D hδ ξ a-
    PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)*
      SmoothBubbleDomain.sectionOperator D hδ ξ a) x=_
  rw [ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    SmoothBubbleSource.sourceOperator_apply,SmoothBubbleDomain.section_apply,
    ←PDELibNextR28.EnergyJacobi.coefficient_eq_field D hδ ξ]
  simp only [JacobiDefect.defect,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The synthesized physical source vanishes away from the actual transition annulus. -/
theorem source_zero_off_annulus (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3→ℝ) (x : closure D.region)
    (hx : ‖(x:ℂ)-ξ‖<δ*Real.exp 1 ∨ 2*(δ*Real.exp 1)<‖(x:ℂ)-ξ‖) :
    sourceOperator D hδ ξ a x=0 := by
  rw [sourceOperator_apply]
  apply Finset.sum_eq_zero
  intro i _
  rcases hx with hx|hx
  · rw [JacobiDefect.defect_zero_inner hδ ξ i hx,mul_zero]
  · rw [JacobiDefect.defect_zero_outer hδ ξ i hx,mul_zero]

/-- Uniform weighted synthesis bound derived from the actual fixed compact profile. -/
theorem exists_uniform_source_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),
      ‖sourceOperator D hδ ξ‖≤C/δ^2 := by
  obtain ⟨C,hC,hbound⟩ := JacobiDefect.exists_uniform_defect_bound
  refine ⟨3*C,mul_nonneg (by norm_num) hC,?_⟩
  intro D δ hδ ξ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [sourceOperator_apply]
  calc
    _ ≤ ∑ i : Fin 3,‖a i*JacobiDefect.defect hδ ξ i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3,‖a‖*(C/δ^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm a i) (hbound δ hδ ξ x i)
        (norm_nonneg _) (norm_nonneg _)
    _ = (3*C/δ^2)*‖a‖ := by simp; ring

/-- Genuine original-domain Poisson response to the annular error source. -/
theorem poisson_source (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3→ℝ) :
    poisson D (sourceOperator D hδ ξ a)=
      jacobi D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (SmoothBubbleDomain.sectionOperator D hδ ξ a) :=
  JacobiSourceTransfer.poisson_defect D hδ ξ hball _ a

/-- The true cutoff section solves the actual weak Jacobi PDE with the annular source. -/
theorem section_isJacobiSolution (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3→ℝ) :
    IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (sourceOperator D hδ ξ a) (SmoothBubbleDomain.sectionOperator D hδ ξ a) :=
  JacobiSourceTransfer.section_isJacobiSolution D hδ ξ hball _ a

end PDELibNextR30.PhysicalJacobiSources
