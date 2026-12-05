import PDELibNextR57.Bubble.LinearResponse

/-!
# Uniform Lipschitz gain and second response for the actual physical source

Original private PDELib R57 proofs by OpenAI Codex (contributor picard_r57).
The source is the unchanged projected Gelfand correction source, on the actual
closed domain and in the original cubic weighted norm. Constants are obtained
from the actual compact-domain projection estimates. In particular the gain
is the physical bubble scale, uniformly on a common scale-sized state ball.
No Robin identification, first nonzero scale row or multiplier zero is claimed.
Preserve inherited PDELib, Mathlib and DifferentialGeometry notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR57.SecondResponse
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource (residualConstant_nonneg)
open PDELibNextR36.SourceNorm
open PDELibNextR38.DetunedEstimates
open PDELibNextR37.InteriorGeometry
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR46.SelectedFamily
open PDELibNextR54.ReducedRemainder
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open LinearResponse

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
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- Explicit Lipschitz coefficient after factoring out the physical scale. -/
def lipschitzConstant (q K : ℝ) : ℝ := q+(8+q)*Real.exp 1*K

theorem lipschitzConstant_nonneg {q K : ℝ} (hq : 0≤q) (hK : 0≤K) :
    0≤lipschitzConstant q K := by unfold lipschitzConstant; positivity

/-- Two arbitrary actual corrections in the same scale-sized ball. -/
theorem detuned_source_lipschitz (D : Domain) {δ d R r M K σ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hM : 0≤M) (hK : 0≤K)
    (hδ1 : δ≤1) (hMδ : M*δ≤1) (hKδ : K*δ≤1) (hσ : |σ|≤M*δ)
    (u v : C(closure D.region,ℝ)) (hu : ‖u‖≤K*δ) (hv : ‖v‖≤K*δ) :
    sourceNorm D hδ ξ
      (PDELibNextR38.DetunedData.source D hδ hd hsep σ u-
        PDELibNextR38.DetunedData.source D hδ hd hsep σ v) ≤
      lipschitzConstant (detunedConstant (residualConstant d R r) M) K*δ*‖u-v‖ := by
  let q := detunedConstant (residualConstant d R r) M
  have hq : 0≤q := detunedConstant_nonneg (residualConstant_nonneg d R r hd hr) hM
  have hs : δ^2≤1 := by nlinarith
  have hE := defect_sourceNorm_small D hδ hs hd hr hsep houter hball hM hδ1 hMδ hσ
  have hA := coefficient_sourceNorm_small D hδ hs hd hr hsep houter hball hM hδ1 hMδ hσ
  have hA' : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ)≤8+q := by
    apply hA.trans
    change 8+q*δ≤8+q
    nlinarith
  have H := PDELibNextR37.ClosedExponential.source_difference_of_bounds D hδ ξ
    (PDELibNextR38.DetunedData.defectMap D hδ hd hsep σ)
    (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ)
    hE hA' (mul_nonneg hK hδ.le) hKδ u v hu hv
  change sourceNorm D hδ ξ
      (PDELibNextR38.DetunedData.source D hδ hd hsep σ u-
        PDELibNextR38.DetunedData.source D hδ hd hsep σ v) ≤
      (q*δ+(8+q)*Real.exp 1*(K*δ))*‖u-v‖ at H
  convert H using 1
  unfold lipschitzConstant
  ring

/-- One coefficient controls all actual moving centres, detunings and fields
in the same scale-sized ball. Domain geometry supplies every source bound. -/
theorem exists_uniform_detuned_source_lipschitz (D : Domain) {ρ M K : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) :
    ∃ L : ℝ, 0≤L ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),
      δ≤1 → M*δ≤1 → K*δ≤1 → ∀ (hinside : ball ξ ρ⊆D.region) (σ : ℝ),
      |σ|≤M*δ → ∀ u v : C(closure D.region,ℝ), ‖u‖≤K*δ → ‖v‖≤K*δ →
      sourceNorm D hδ ξ
        (PDELibNextR38.DetunedData.source D hδ hρ (separated D hinside) σ u-
          PDELibNextR38.DetunedData.source D hδ hρ (separated D hinside) σ v)≤
        L*δ*‖u-v‖ := by
  obtain ⟨R,_hR,hgeom⟩ := uniform_projection_geometry D hρ
  let q := detunedConstant (residualConstant ρ R (ρ/2)) M
  refine ⟨lipschitzConstant q K,lipschitzConstant_nonneg
    (detunedConstant_nonneg (residualConstant_nonneg ρ R (ρ/2) hρ (by positivity)) hM) hK,?_⟩
  intro δ hδ ξ hδ1 hMδ hKδ hinside σ hσ u v hu hv
  obtain ⟨_hs,hball,houter⟩ := hgeom ξ hinside
  exact detuned_source_lipschitz D hδ hρ (by positivity) (separated D hinside)
    houter hball hM hK hδ1 hMδ hKδ hσ u v hu hv

/-- The original physical load band, not an assumed logarithm or source bound,
gives the uniform Lipschitz gain for the actual proof-independent source. -/
theorem exists_uniform_physical_source_lipschitz (D : Domain) {ρ M K : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) :
    ∃ L : ℝ, 0≤L ∧ ∀ (δ₀ : ℝ) (p : Parameter D)
      (_hp : p∈AdmissibleSet D ρ M δ₀),
      p.1.val.val.1≤1 → M*p.1.val.val.1≤1 → K*p.1.val.val.1≤1 →
      ∀ x y : State D, ‖x.1‖≤K*p.1.val.val.1 → ‖y.1‖≤K*p.1.val.val.1 →
      sourceNorm D p.1.val.property p.1.val.val.2 (source D p x-source D p y)≤
        L*p.1.val.val.1*‖x.1-y.1‖ := by
  obtain ⟨L,hL,H⟩ := exists_uniform_detuned_source_lipschitz D hρ hM hK
  refine ⟨L,hL,?_⟩
  intro δ₀ p hp hδ1 hMδ hKδ x y hx hy
  have hℓ := PDELibNextR46.PhysicalUniqueness.load_pos D hp
  rw [source_eq D p hρ (separated D hp.2.1) x hℓ,
    source_eq D p hρ (separated D hp.2.1) y hℓ]
  exact H p.1.val.val.1 p.1.val.property p.1.val.val.2 hδ1 hMδ hKδ hp.2.1 _
    (PDELibNextR46.PhysicalUniqueness.logLoad_bound D hp).le _ _ hx hy

/-- The source and correction increment have the same difference; cancellation
is on the closed-domain continuous fields, without a Tietze linearity premise. -/
theorem increment_difference (D : Domain) (p : Parameter D) (x y : State D) :
    increment D p x-increment D p y=source D p x-source D p y := by
  unfold increment
  abel

/-- The second actual domain solve uses the full source evaluated at the first
response, including the physical boundary and original zero-moment gauge. -/
def secondState (D : Domain) (p : Parameter D)
    (S : C(closure D.region,ℝ) →L[ℝ] Pair D p) : State D :=
  liftPair D p (S (source D p (linearState D p S)))

/-- A genuine quadratic first-response error places the first response in an
explicit enlarged scale ball. It is not presumed to lie in the nonlinear
fixed-point ball. -/
theorem linearState_field_bound (D : Domain) (p : Parameter D) {K Q : ℝ}
    (hQ : 0≤Q) (hδ1 : p.1.val.val.1≤1)
    (S : C(closure D.region,ℝ) →L[ℝ] Pair D p) (x : State D)
    (hx : ‖x.1‖≤K*p.1.val.val.1)
    (hfirst : ‖x.1-(linearState D p S).1‖+
      ‖x.2-(linearState D p S).2‖≤Q*p.1.val.val.1^2) :
    ‖(linearState D p S).1‖≤(K+Q)*p.1.val.val.1 := by
  have hδ := p.1.val.property
  have he : ‖(linearState D p S).1-x.1‖≤Q*p.1.val.val.1^2 := by
    rw [norm_sub_rev]
    linarith [norm_nonneg (x.2-(linearState D p S).2)]
  have hb : ‖(linearState D p S).1‖≤‖(linearState D p S).1-x.1‖+‖x.1‖ :=
    norm_le_norm_sub_add _ _
  have hsq : p.1.val.val.1^2≤p.1.val.val.1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hQ]

/-- The nonlinear state minus the second response is the original solver
applied to the exact difference of the two physical nonlinear sources. -/
theorem second_difference_eq (D : Domain) (p : Parameter D) {C d : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    x-secondState D p S =
      liftPair D p (S (source D p x-source D p (linearState D p S))) := by
  have H : statePair D p x hx-S (source D p (linearState D p S))=
      S (source D p x-source D p (linearState D p S)) := by
    rw [identify D p hS hd hsep x hℓ hx,map_sub]
  exact congrArg (liftPair D p) H

/-- One joint physical estimate controls the field and every multiplier of the
second response. This is a full-domain solver estimate, without cutoff width. -/
theorem second_joint_difference_bound (D : Domain) (p : Parameter D) {C d : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    ‖x.1-(secondState D p S).1‖+‖x.2-(secondState D p S).2‖≤
      C*sourceNorm D p.1.val.property p.1.val.val.2
        (source D p x-source D p (linearState D p S)) := by
  have H := (hS (source D p x-source D p (linearState D p S))).2.1
  have Heq : statePair D p x hx-S (source D p (linearState D p S))=
      S (source D p x-source D p (linearState D p S)) := by
    rw [identify D p hS hd hsep x hℓ hx,map_sub]
  rw [← Heq] at H
  exact H

/-- Combining a proved first-response error with the scale Lipschitz gain gives
an actual cubic second-response error. The closed geometric theorem obtains
both hypotheses from the actual nonlinear family and projection estimates. -/
theorem second_cubic_bound (D : Domain) (p : Parameter D) {C d L Q : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hC : 0≤C) (hL : 0≤L)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x)
    (hfirst : ‖x.1-(linearState D p S).1‖+
      ‖x.2-(linearState D p S).2‖≤Q*p.1.val.val.1^2)
    (hLip : sourceNorm D p.1.val.property p.1.val.val.2
      (source D p x-source D p (linearState D p S))≤
      L*p.1.val.val.1*‖x.1-(linearState D p S).1‖) :
    ‖x.1-(secondState D p S).1‖+‖x.2-(secondState D p S).2‖≤
      (C*L*Q)*p.1.val.val.1^3 := by
  have hδ := p.1.val.property
  have he : ‖x.1-(linearState D p S).1‖≤Q*p.1.val.val.1^2 := by
    linarith [norm_nonneg (x.2-(linearState D p S).2)]
  calc
    _ ≤ C*sourceNorm D p.1.val.property p.1.val.val.2
        (source D p x-source D p (linearState D p S)) :=
      second_joint_difference_bound D p hS hd hsep x hℓ hx
    _ ≤ C*(L*p.1.val.val.1*‖x.1-(linearState D p S).1‖) :=
      mul_le_mul_of_nonneg_left hLip hC
    _ ≤ C*(L*p.1.val.val.1*(Q*p.1.val.val.1^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he (mul_nonneg hL hδ.le)) hC
    _ = _ := by ring

/-- The second response solves the actual original Jacobi PDE, with the full
source evaluated at the actual first response. -/
theorem secondState_isSolution (D : Domain) (p : Parameter D) {C : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S) :
    PDELibNextR26.JacobiOperator.IsJacobiSolution D
      (PDELibNextR28.BubblePotentialParameters.potential D p.1.val.val)
      (source D p (linearState D p S)+
        PDELibNextR29.SmoothBubbleSource.sourceOperator D p.1.val.property
          p.1.val.val.2 (secondState D p S).2)
      ((secondState D p S).1:C(closure D.region,ℝ)) :=
  (hS (source D p (linearState D p S))).1

end PDELibNextR57.SecondResponse
