import PDELibNextR52.Bubble.SameFamilyForcingBound
import PDELibNextR52.Bubble.AdjustedSourceBound
import PDELibNextR41.Bubble.UniformTangentSolver

/-!
# Uniform bounds for the actual moving-parameter response

Original private PDELib R52 proofs by OpenAI Codex (contributor background_r52).
The actual selected derivative is identified, from its original spatial weak
PDE and nonzero moving moments, with the accepted prescribed-moment solver.
The geometric all-source inverse and the actual weighted forcing estimates
then give a full response bound. The same nonlinear family is retained on a
smaller positive scale interval. Neither a solution nor inverse nor target
estimate is an input to the final existence result. Multipliers are not
eliminated; no unaugmented concentration theorem is claimed. Retain inherited
PDELib, Mathlib and DifferentialGeometry author/source/license notices.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR52.FullResponseBound
open PDELibNextR7.MovingProjection (Domain Separated matchingLoad)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.SameFamilyResponse (response)
open PDELibNextR49.ResidualDerivative (coefficientMap momentMap)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR36.SourceNorm (sourceNorm sourceNorm_nonneg)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR42.TangentComparison (SolverAt)
open PDELibNextR44.PrescribedMoments (solver)
open PDELibNextR40R.PhysicalLoadCalculus (logLoad)
open PDELibNextR50.SameFamilyWeakResponse
  (physicalSelection physicalResponse IsResponse)
open PDELibNextR51.MovingGeometryForcing (momentTerm)
open CoefficientDerivativeBound (directionSize)
open SameFamilyForcingBound (correctionSource correctionForcingSize)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The exact original linearized coefficient at a state. -/
def potential (D : Domain) (q : Coordinates) (x : State D) : C(closure D.region,ℝ) :=
  coefficientMap D q*expMap D (x.1:C(closure D.region,ℝ))

/-- Identify the actual selected derivative using its proved original weak PDE
and moving moments, rather than assuming a solver representation. -/
theorem response_eq_prescribed_solver (D : Domain) {ρ M K δ₀ C : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region)
    (T : C(closure D.region,ℝ) →L[ℝ]
      Complement D p.1.val.property p.1.val.val.2 p.1.property × (Fin 3 → ℝ))
    (hT : SolverAt D p.1.val.property p.1.val.val.2 p.1.property
      (potential D (coordinates D p) (s p)) C T) (h : Coordinates) :
    response D s p h = solver D p.1.val.property p.1.val.val.2 p.1.property
      (potential D (coordinates D p) (s p)) T
      (correctionSource D (coordinates D p) (s p) h,
        momentTerm D (coordinates D p) (s p) h) := by
  have hj := PDELibNextR50.ResponseWeakPDE.correction_jacobi_of_balance D
    p.1.val.property (s p) (response D s p h) h
    (PDELibNextR49.SameFamilyResponse.selected_response_balance D hρ hf hc p hp hm h)
  have hQ := PDELibNextR50.SourceDerivative.sourceOperator_eq_original D
    (q:=coordinates D p) p.1.val.property
  rw [←SameFamilyForcingBound.correctionSource_add_multiplier, hQ] at hj
  have hmoment := PDELibNextR49.SameFamilyResponse.selected_response_moment
    D hρ hf hc p hp hm h
  change PDELibNextR48.MomentC1.momentsZeroTrace D p.1.val.val
    (response D s p h).1 = momentTerm D (coordinates D p) (s p) h at hmoment
  rw [PDELibNextR48.MomentC1.momentsZeroTrace_eq_original D p.1.val.property p.1.property]
    at hmoment
  exact PDELibNextR44.PrescribedMoments.solver_unique D p.1.val.property p.1.val.val.2
    p.1.property _ T hT _ _ _ _ hj hmoment

/-- Fixed universal constant from the proved original source-mode estimate. -/
def modeConstant : ℝ := Classical.choose AdjustedSourceBound.exists_prescribed_solver_bound

/-- Combine the proved prescribed-moment estimate with an aggregate forcing
bound. The inverse and source-size hypotheses are supplied by geometric
results in the final same-family theorem. -/
theorem prescribed_solver_combined_bound (D : Domain) {δ CI B F : ℝ}
    (hδ : 0<δ) (hCI : 0≤CI) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V CI T) (f : C(closure D.region,ℝ)) (m : Fin 3 → ℝ)
    (hV : sourceNorm D hδ ξ V≤B) (hF : sourceNorm D hδ ξ f+‖m‖≤F) :
    ‖(solver D hδ ξ hball V T (f,m)).1‖+‖(solver D hδ ξ hball V T (f,m)).2‖≤
      max CI (CI*(modeConstant+3*B)+3)*F := by
  have H := (Classical.choose_spec AdjustedSourceBound.exists_prescribed_solver_bound).2
    D δ CI hδ hCI ξ hball V T hT f m
  let A := max CI (CI*(modeConstant+3*B)+3)
  have hA : 0≤A := hCI.trans (le_max_left _ _)
  calc
    _≤CI*sourceNorm D hδ ξ f+(CI*(modeConstant+3*sourceNorm D hδ ξ V)+3)*‖m‖ := H
    _≤A*sourceNorm D hδ ξ f+A*‖m‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sourceNorm_nonneg _ _ _ _)
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply le_trans _ (le_max_right _ _)
        gcongr
    _=A*(sourceNorm D hδ ξ f+‖m‖) := by ring
    _≤A*F := mul_le_mul_of_nonneg_left hF hA

/-- The actual total derivative adds exactly the already bounded background. -/
theorem physicalResponse_bound (D : Domain) {ρ : ℝ} (hρ : 0<ρ)
    (s : Parameter D → State D) (p : Parameter D) (hℓ : 0<p.2)
    (hsep : Separated D ρ p.1.val.val.2) (h : Coordinates) {C : ℝ}
    (hv : ‖(response D s p h).1‖+‖(response D s p h).2‖≤C*directionSize (coordinates D p) h) :
    ‖(physicalResponse D s p h).1‖+‖(physicalResponse D s p h).2‖≤
      (C+12)*directionSize (coordinates D p) h := by
  have H := BackgroundDerivativeBound.backgroundDerivative_bound D (q:=coordinates D p) p.1.val.property hρ hsep h
  have hbg : ‖PDELibNextR50.PhysicalDerivative.backgroundDerivative D (coordinates D p) h‖≤
      12*directionSize (coordinates D p) h := by
    apply H.trans
    unfold directionSize
    have hl : 0≤|h.2|/p.2 := div_nonneg (abs_nonneg _) hℓ.le
    change (12/p.1.val.val.1)*‖h.1‖≤12*(‖h.1‖/p.1.val.val.1+|h.2|/p.2)
    nlinarith [show (12/p.1.val.val.1)*‖h.1‖=12*(‖h.1‖/p.1.val.val.1) by ring]
  change ‖PDELibNextR50.PhysicalDerivative.backgroundDerivative D (coordinates D p) h+
    (response D s p h).1‖+‖(response D s p h).2‖≤_
  have hn := norm_add_le
    (PDELibNextR50.PhysicalDerivative.backgroundDerivative D (coordinates D p) h)
    (response D s p h).1
  nlinarith

/-- The same actual nonlinear family has a parameter-uniform full correction
and physical-field response bound. All inverse and forcing inputs are proved. -/
theorem exists_same_family_bounded_response (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C K δ₀ : ℝ, 0<C ∧ 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        PDELibNextR45.PhysicalBranch.IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) ∧
        ∀ h : Coordinates,
          ‖(response D s p h).1‖+‖(response D s p h).2‖≤C*directionSize (coordinates D p) h ∧
          ‖(physicalResponse D s p h).1‖+‖(physicalResponse D s p h).2‖≤
            C*directionSize (coordinates D p) h ∧
          IsResponse D p (s p) h (physicalResponse D s p h) ∧
          ∀ y : State D, IsResponse D p (s p) h y → y=physicalResponse D s p h := by
  obtain ⟨CF,K,δF,hCF,hK,hδF,s,hf,hc,hu,hforcing,hr⟩ :=
    SameFamilyForcingBound.exists_same_family_bounded_forcing D hρ hM
  obtain ⟨CI,δI,hCI,hδI,hinverse⟩ :=
    PDELibNextR41.UniformTangentSolver.exists_uniform_solver D hρ hK hM.le
  obtain ⟨B,hB,hpotential⟩ :=
    CoefficientDerivativeBound.exists_uniform_physicalField_bound D hρ hM.le
  let A := max CI (CI*(modeConstant+3*B)+3)
  have hA : 0<A := hCI.trans_le (le_max_left _ _)
  let δ₀ := min δF (min δI (min 1 (min (1/M) (1/K))))
  have hδ₀ : 0<δ₀ := by dsimp [δ₀]; positivity
  have hle : δ₀≤δF := min_le_left _ _
  have hsub := PDELibNextR46.SelectedFamily.AdmissibleSet_mono D ρ M hle
  refine ⟨A*CF+12,K,δ₀,by positivity,hK,hδ₀,s,hf.mono D hle,hc.mono hsub,
    fun p hp => hu p (hsub hp),?_⟩
  intro p hp hm
  have hpF := hsub hp
  refine ⟨(hr p hpF hm).1,?_⟩
  intro h
  have hδI' : p.1.val.val.1<δI :=
    hp.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrest : p.1.val.val.1<min 1 (min (1/M) (1/K)) :=
    hp.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : p.1.val.val.1≤1 := (hrest.trans_le (min_le_left _ _)).le
  have hδM : p.1.val.val.1≤1/M :=
    (hrest.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hδK : p.1.val.val.1≤1/K :=
    (hrest.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hMδ : M*p.1.val.val.1≤1 := by
    have H := (le_div_iff₀ hM).mp hδM
    nlinarith
  have hKδ : K*p.1.val.val.1≤1 := by
    have H := (le_div_iff₀ hK).mp hδK
    nlinarith
  have hs := hf p hpF
  have hsmall : ‖(s p).1‖≤K*p.1.val.val.1 := by
    linarith [hs.2.1,norm_nonneg (s p).2]
  have hu1 : ‖(s p).1‖≤1 := hsmall.trans hKδ
  let hsep := PDELibNextR37.InteriorGeometry.separated D hp.2.1
  let σ := logLoad (matchingLoad D (p.1.val.val.1^2) p.1.val.val.2) p.2
  have hσ : |σ|≤M*p.1.val.val.1 :=
    (PDELibNextR46.PhysicalUniqueness.logLoad_bound D hp).le
  let w : Complement D p.1.val.property p.1.val.val.2 p.1.property :=
    ⟨(s p).1,hs.2.2.1.2⟩
  obtain ⟨T,hT⟩ := hinverse p.1.val.val.1 p.1.val.property p.1.val.val.2 hδI'
    hp.2.1 hsep p.1.property σ hσ w hsmall
  have hV : potential D (coordinates D p) (s p) =
      PDELibNextR39.DetunedSourceCalculus.parameterField D p.1.val.property hρ hsep σ
        (PDELibNextR37.ActualComplementCorrection.field D p.1.val.property
          p.1.val.val.2 p.1.property w) := by
    unfold potential
    rw [CoefficientDerivativeBound.coefficient_eq_detuned D (coordinates D p)
      p.1.val.property hρ hsep hs.1]
    rfl
  have hT' : SolverAt D p.1.val.property p.1.val.val.2 p.1.property
      (potential D (coordinates D p) (s p)) CI T := by
    rw [hV]
    exact hT
  have hB' : sourceNorm D p.1.val.property p.1.val.val.2
      (potential D (coordinates D p) (s p))≤B :=
    hpotential (coordinates D p) p.1.val.property hδ1 hMδ hp.2.1 hs.1 hσ (s p).1 hu1
  let f := correctionSource D (coordinates D p) (s p) h
  let m := momentTerm D (coordinates D p) (s p) h
  have hy := response_eq_prescribed_solver D hρ hf hc p hpF hm T hT' h
  have hresponse : ‖(response D s p h).1‖+‖(response D s p h).2‖≤
      A*CF*directionSize (coordinates D p) h := by
    have H := prescribed_solver_combined_bound D p.1.val.property hCI.le p.1.val.val.2
      p.1.property (potential D (coordinates D p) (s p)) T hT' f m hB'
      (hforcing p hpF h)
    rw [←hy] at H
    simpa only [mul_assoc] using H

  have hdir : 0≤directionSize (coordinates D p) h := by
    unfold directionSize
    exact add_nonneg (div_nonneg (norm_nonneg _) p.1.val.property.le)
      (div_nonneg (abs_nonneg _) hs.1.le)
  refine ⟨hresponse.trans (by nlinarith),?_,(hr p hpF hm).2 h |>.1,
    (hr p hpF hm).2 h |>.2⟩
  exact physicalResponse_bound D hρ s p hs.1 hsep h hresponse

end PDELibNextR52.FullResponseBound
