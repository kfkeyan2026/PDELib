import PDELibNextR17.Bubble.DirichletNormed
import PDELibNextR16.Bubble.FullMoments

/-!
# The same actual R16 solver takes values in the closed Dirichlet complement

Original private PDELib R17 implementation by OpenAI Codex /root.
No projection is used to change the existing PDE solution: its actual three
moments and true outer trace prove that it already belongs to the constructed
Banach complement. The full weak equation and source bound are preserved.
This is a local whole-bubble augmented solver, not a general-domain inverse or
a proof of uniqueness. Inherited authors and private-use notices are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.ComplementSolver
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8
open PDELibNextR13.ScaleResolvent (threshold threshold_ge_eight)

theorem outer_ge_two {T : ℝ} (hT : threshold≤T) : 2≤T := by
  linarith [threshold_ge_eight]

/-- The actual integrals of the original solver are precisely the new moment coordinates. -/
theorem full_moments_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (h₁ : 1≤T) (S : WeightedSource.Space D) :
    FullComplement.moments hδ ξ h₁
      (PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT S)=0 := by
  funext i
  change MomentFunctional.moment i hδ ξ h₁
    (PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT S)=0
  rw [(MomentFunctional.moment_eq_integral i hδ ξ h₁ _
    (v:=PDELibNextR16.FullLinear.fullField D hδ ξ T S hball) (fun _ _ => rfl)).1]
  fin_cases i
  · simpa [JacobiGram.weight,JacobiGram.mode] using
      PDELibNextR16.FullMoments.scale_zero D hδ hT ξ S hball hr
  · simpa [JacobiGram.weight,JacobiGram.mode,PDELibNextR16.TranslationWeakProfile.corrector] using
      PDELibNextR16.FullMoments.translation_zero true D hδ hT ξ S hball hr
  · simpa [JacobiGram.weight,JacobiGram.mode,PDELibNextR16.TranslationWeakProfile.corrector] using
      PDELibNextR16.FullMoments.translation_zero false D hδ hT ξ S hball hr

def dirichletOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    WeightedSource.Space D →L[ℝ] DirichletSpace.Space δ T ξ :=
  (PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT).codRestrict
    (DirichletSpace.zeroTrace δ T ξ)
    (fun S x hx => PDELibNextR16.FullLinear.solutionOperator_trace D hδ ξ hball hr hT S x hx)

theorem dirichlet_mem (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : WeightedSource.Space D) :
    dirichletOperator D hδ ξ hball hr hT S∈DirichletComplement.kernel hδ ξ (outer_ge_two hT) :=
  full_moments_zero D hδ ξ hball hr hT (by linarith [outer_ge_two hT]) S

/-- The original weighted source maps into the actual closed codimension-three space. -/
def solutionOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    WeightedSource.Space D →L[ℝ] DirichletComplement.kernel hδ ξ (outer_ge_two hT) :=
  (dirichletOperator D hδ ξ hball hr hT).codRestrict _ (dirichlet_mem D hδ ξ hball hr hT)

@[simp] theorem solution_coe (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : WeightedSource.Space D) :
    ((solutionOperator D hδ ξ hball hr hT S : DirichletSpace.Space δ T ξ) :
      JacobiSection.Space δ T ξ)=PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT S := rfl

@[simp] theorem solution_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : WeightedSource.Space D) (x : closedBall ξ (δ*Real.exp T)) :
    ((solutionOperator D hδ ξ hball hr hT S : DirichletSpace.Space δ T ξ) :
      JacobiSection.Space δ T ξ) x=PDELibNextR16.FullLinear.fullField D hδ ξ T S hball x := rfl

theorem solution_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    ‖solutionOperator D hδ ξ hball hr hT‖≤PDELibNextR16.FullLinear.inverseConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ PDELibNextR16.FullLinear.inverseConstant_nonneg
  intro S
  change ‖PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT S‖≤_
  exact (PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT).le_of_opNorm_le
    (PDELibNextR16.FullLinear.solutionOperator_norm D hδ ξ hball hr hT) S

theorem solution_stability (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S Q : WeightedSource.Space D) :
    ‖solutionOperator D hδ ξ hball hr hT S-solutionOperator D hδ ξ hball hr hT Q‖≤
      PDELibNextR16.FullLinear.inverseConstant*‖S-Q‖ := by
  rw [←map_sub]
  exact (solutionOperator D hδ ξ hball hr hT).le_of_opNorm_le
    (solution_norm D hδ ξ hball hr hT) (S-Q)

theorem ambient_projection_fixed (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (h₁ : 1≤T) (S : WeightedSource.Space D) :
    FullComplement.projection hδ ξ h₁
      (PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT S)=
        PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT S :=
  (FullComplement.projection_fixed_iff hδ ξ h₁ _).mpr
    (full_moments_zero D hδ ξ hball hr hT h₁ S)

theorem dirichlet_projection_fixed (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : WeightedSource.Space D) :
    DirichletComplement.projection hδ ξ (outer_ge_two hT)
      (dirichletOperator D hδ ξ hball hr hT S)=dirichletOperator D hδ ξ hball hr hT S :=
  (DirichletComplement.projection_fixed_iff hδ ξ (outer_ge_two hT) _).mpr
    (dirichlet_mem D hδ ξ hball hr hT S)

end PDELibNextR17.ComplementSolver
