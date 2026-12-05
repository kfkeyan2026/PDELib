import PDELibNextR36.Bubble.UnaugmentedEstimate
import PDELibNextR36.Bubble.SourceNormSynthesis
import PDELibNextR36.Bubble.MultiplierEstimate
import PDELibNextR29.Bubble.SmoothAugmentedJacobi

/-!
# Actual augmented three-moment Jacobi a priori estimate

Original private PDELib R36 proofs by OpenAI Codex (contributor unaugmented_r36).
A fixed sufficiently wide genuine logarithmic test absorbs the actual multiplier
forcing. Every constant comes from the proved original-domain unaugmented
estimate, actual source synthesis and actual weak-PDE multiplier estimate.
No assumed uniform inverse, multiplier smallness, or projected coercivity occurs.
Inherited author/license notices retained. Personal research use only.
-/
noncomputable section
open Set MeasureTheory Metric
namespace PDELibNextR36.AugmentedEstimate
open PDELibNextR7.MovingProjection (Domain sourceWeight)
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain
open PDELibNextR29.SmoothBubbleSource
open DomainJacobiBridge SourceNorm

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (PDELibNextR29.SmoothAugmentedJacobi.Complement D hδ ξ hball) :=
  inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (PDELibNextR29.SmoothAugmentedJacobi.Complement D hδ ξ hball) :=
  inferInstance

/-- The full physical forcing, including the actual three multiplier sources,
is recovered locally from the actual closure-data Jacobi equation. -/
theorem actual_augmented_c2 (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f u : C(closure D.region,ℝ)} (a : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (f+sourceOperator D hδ ξ a) u) :
    PDELibNextR22.SmoothWeakEquation.C2WeakOn D.region (zeroField D u)
      (PDELibNextR28.EnergyJacobi.coefficient δ ξ)
      (fun x=> -(extend D f x+∑j : Fin 3,a j*source hδ ξ j x)) := by
  apply c2_congr (actual_c2 D hδ ξ hw) (fun _ _=>rfl) (fun _ _=>rfl)
  intro x hx
  dsimp only
  rw [extend_apply D (f+sourceOperator D hδ ξ a) ⟨x,subset_closure hx⟩,
    extend_apply D f ⟨x,subset_closure hx⟩,ContinuousMap.add_apply,sourceOperator_apply]

/-- One constant and one positive scale threshold control both the genuine
three-moment-zero state and all physical multiplier coefficients. -/
theorem uniform_apriori (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃ C δ₀ : ℝ,0<C ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ r⊆D.region →
      ∀ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (f u : C(closure D.region,ℝ)) (a : Fin 3 → ℝ),
      moments D hδ ξ hball u=0 →
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (f+sourceOperator D hδ ξ a) u →
      ‖u‖+‖a‖≤C*sourceNorm D hδ ξ f := by
  obtain ⟨CU,δU,hCU,hδU,hU⟩ := UnaugmentedEstimate.uniform_apriori D hr
  obtain ⟨CQ,hCQ,hQ⟩ := SourceNormSynthesis.exists_uniform_sourceOperator_bound
  obtain ⟨CM,hCM,hM⟩ := MultiplierEstimate.exists_uniform_bound
  let T := 2*CU*CQ*CM+1
  have hT : 0<T := by dsimp [T]; positivity
  let P := CU*(1+CQ*CM)
  let K := 2*P
  have hP : 0<P := by dsimp [P]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  let δ₀ := min δU (r/(2*Real.exp 1*Real.exp T))
  have hδ₀ : 0<δ₀ := lt_min hδU (by positivity)
  refine ⟨K+CM*(K/T+1),δ₀,by positivity,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hball f u a hm hw
  have hsmallU : δ<δU := hsmall.trans_le (min_le_left _ _)
  have hsmallR : δ<r/(2*Real.exp 1*Real.exp T) := hsmall.trans_le (min_le_right _ _)
  have hrad : (2*(δ*Real.exp 1))*Real.exp T<r := by
    have H := (lt_div_iff₀ (by positivity : 0<(2*Real.exp 1*Real.exp T))).mp hsmallR
    nlinarith
  have hsupp : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region :=
    (closedBall_subset_ball hrad).trans hinside
  let S := sourceNorm D hδ ξ f
  have hS : 0≤S := sourceNorm_nonneg D hδ ξ f
  have Hm : ‖a‖≤CM*(‖u‖/T+S) :=
    hM D.region δ T hδ hT ξ (zeroField D u) (extend D f) a ‖u‖ S
      (norm_nonneg _) hS (zeroField_continuous D hw) (extend D f).continuous
      (zeroField_bound D u) (fun x hx=>by
        rw [extend_apply D f ⟨x,subset_closure hx⟩]
        exact weighted_pointwise D hδ ξ f ⟨x,subset_closure hx⟩)
      (actual_augmented_c2 D hδ ξ a hw) hsupp
  have Hu : ‖u‖≤CU*(S+CQ*‖a‖) :=
    (hU δ hδ ξ hsmallU hinside hball (f+sourceOperator D hδ ξ a) u hm hw).trans
      (mul_le_mul_of_nonneg_left
        ((sourceNorm_add_le D hδ ξ f _).trans (add_le_add (le_refl S) (hQ D δ hδ ξ a))) hCU.le)
  have Hup : ‖u‖≤P*S+(CU*CQ*CM/T)*‖u‖ := by
    have H := (mul_le_mul_of_nonneg_left Hm (mul_nonneg hCU.le hCQ))
    calc
      ‖u‖ ≤ CU*S+(CU*CQ)*‖a‖ := by nlinarith [Hu]
      _ ≤ CU*S+(CU*CQ)*(CM*(‖u‖/T+S)) := add_le_add (le_refl _) H
      _ = P*S+(CU*CQ*CM/T)*‖u‖ := by dsimp [P]; ring
  have hq : CU*CQ*CM/T≤1/2 := by
    apply (div_le_iff₀ hT).mpr
    dsimp [T]
    nlinarith
  have hqU := mul_le_mul_of_nonneg_right hq (norm_nonneg u)
  have hUb : ‖u‖≤K*S := by dsimp [K]; linarith
  have hab : ‖a‖≤CM*(K/T+1)*S := by
    calc
      ‖a‖ ≤ CM*(‖u‖/T+S) := Hm
      _ ≤ CM*((K*S)/T+S) := mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right hUb hT.le) (le_refl S)) hCM.le
      _ = CM*(K/T+1)*S := by ring
  calc
    ‖u‖+‖a‖ ≤ K*S+CM*(K/T+1)*S := add_le_add hUb hab
    _ = (K+CM*(K/T+1))*S := by ring

/-- Both the physical zero-moment state and all three actual multiplier
coefficients vanish for a homogeneous augmented equation at small scales. -/
theorem homogeneous_unique (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃δ₀ : ℝ,0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ r⊆D.region →
      ∀ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (u : C(closure D.region,ℝ)) (a : Fin 3 → ℝ),
      moments D hδ ξ hball u=0 →
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (0+sourceOperator D hδ ξ a) u → u=0 ∧ a=0 := by
  obtain ⟨C,δ₀,_,hδ₀,H⟩ := uniform_apriori D hr
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hball u a hm hw
  have hn := H δ hδ ξ hsmall hinside hball 0 u a hm hw
  simp only [sourceNorm_zero,mul_zero] at hn
  constructor
  · exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg a]) (norm_nonneg u))
  · exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg u]) (norm_nonneg a))

/-- Injectivity of the actual R29 projected operator on its original complete
three-moment zero-trace space, derived from the physical augmented estimate. -/
theorem projected_injective (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃δ₀ : ℝ,0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ r⊆D.region →
      ∀ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region),
      Function.Injective (PDELibNextR29.SmoothAugmentedJacobi.operator D hδ ξ hball
        (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))) := by
  obtain ⟨δ₀,hδ₀,H⟩ := homogeneous_unique D hr
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hball
  let V := PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)
  let A := PDELibNextR29.SmoothAugmentedJacobi.operator D hδ ξ hball V
  have hzero (w : PDELibNextR29.SmoothAugmentedJacobi.Complement D hδ ξ hball)
      (hw : A w=0) : w=0 := by
    have he : A w=PDELibNextR29.SmoothAugmentedJacobi.project D hδ ξ hball
        (PDELibNextR25.DomainPoissonOperator.poissonZeroTrace D 0) := by simpa using hw
    obtain ⟨a,ha⟩ := (PDELibNextR29.SmoothAugmentedJacobi.projected_iff_augmented
      D hδ ξ hball V 0 w).mp he
    have hz := (H δ hδ ξ hsmall hinside hball _ a w.property ha).1
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  intro u v huv
  have hsub : A (u-v)=0 := by rw [A.map_sub u v]; exact sub_eq_zero.mpr huv
  exact sub_eq_zero.mp (hzero (u-v) hsub)

end PDELibNextR36.AugmentedEstimate
