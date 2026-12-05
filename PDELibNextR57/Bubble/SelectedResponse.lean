import PDELibNextR57.Bubble.SecondResponse
import PDELibNextR56.Bubble.MovingSelected

/-!
# The same actual nonlinear family with quadratic and cubic PDE approximations

Original private PDELib R57 proofs by OpenAI Codex /root.
This construction uses the actual R36 complement solver, R54 nonlinear source
bound and R57 physical source Lipschitz gain. It restricts the scale interval
of the accepted family without replacing its values. All field and multiplier
errors refer to actual domain linear solves, including the original boundary
and moment constraints. No bare-integral surrogate is substituted for a solve.
The first nonzero scale row, normalized C1 expansion, Robin identification,
common multiplier zeros and coupled concentration branches remain unproved.
Retain all inherited author/source/license notices. Personal research only;
no publication or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR57.SelectedResponse
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily
open PDELibNextR54.ReducedRemainder
open PDELibNextR56.MovingSelected
open LinearResponse
open SecondResponse

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- The actual same-family state is approximated by two original domain solves.
The solver and both error estimates are conclusions of the theorem below. -/
def HasPDEApproximations (D : Domain) (ρ M δ₀ C Q R : ℝ)
    (s : Parameter D→State D) : Prop :=
  ∀ p∈AdmissibleSet D ρ M δ₀,
    ∃ S : C(closure D.region,ℝ) →L[ℝ] Pair D p,
      IsSolver D p C S ∧
      s p-linearState D p S=liftPair D p (S (increment D p (s p))) ∧
      ‖(s p).1-(linearState D p S).1‖+‖(s p).2-(linearState D p S).2‖≤
        Q*p.1.val.val.1^2 ∧
      ‖(s p).1-(secondState D p S).1‖+‖(s p).2-(secondState D p S).2‖≤
        R*p.1.val.val.1^3

/-- Domain geometry and the original positive load-band width alone construct
the same actual family and both quantitative PDE approximations. All constants
are uniform over the admitted centres and loads. No target inverse, source
estimate, first-approximation estimate or solution family is supplied as input. -/
theorem exists_same_family_approximations (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C₀ K δ₀ C Q R : ℝ, 0<C₀ ∧ 0<K ∧ 0<δ₀ ∧ 0<C ∧ 0≤Q ∧ 0≤R ∧
      ∃ s : Parameter D→State D,
        HasFamily D ρ M K δ₀ s ∧ ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
        (∀ p∈AdmissibleSet D ρ M δ₀,∀ x : State D,
          IsState D p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p) ∧
        HasFirstResponse D ρ M δ₀ C₀ s ∧ HasMovingCentreLeading D ρ M δ₀ s ∧
        HasPDEApproximations D ρ M δ₀ C Q R s := by
  obtain ⟨C₀,K,δF,hC₀,hK,hδF,s,hf,hc,hu,hr,_hleading⟩ :=
    exists_same_family_leading D hρ hM
  obtain ⟨C,δS,hC,hδS,HS⟩ := LinearResponse.exists_uniform_solver D hρ
  obtain ⟨N,hN,HN⟩ := exists_selected_increment_bound D hρ hM.le hK.le hf
  let Q := C*N
  have hQ : 0≤Q := mul_nonneg hC.le hN
  obtain ⟨L,hL,HL⟩ := exists_uniform_physical_source_lipschitz D hρ hM.le
    (add_nonneg hK.le hQ)
  let δ₁ := min δF (min δS (min 1 (min (1/(M+1)) (1/(K+Q+1)))))
  have hδ₁ : 0<δ₁ := by dsimp [δ₁]; positivity
  have hle : δ₁≤δF := min_le_left _ _
  have hmono := AdmissibleSet_mono D ρ M hle
  have hf' := hf.mono D hle
  refine ⟨C₀,K,δ₁,C,Q,C*L*Q,hC₀,hK,hδ₁,hC,hQ,by positivity,
    s,hf',hc.mono hmono,?_,?_,?_,?_⟩
  · intro p hp x hx hb
    exact hu p (hmono hp) x hx hb
  · intro p hp hm
    exact hr p (hmono hp) hm
  · intro ξ hξ p hp hs hctr
    exact ⟨selected_rows_tendsto D hρ hM.le hK.le hf' ξ hξ p hp hs hctr,
      selected_multipliers_tendsto D hρ hM.le hK.le hf' ξ hξ p hp hs hctr⟩
  · intro p hp
    have hsc : p.1.val.val.1<δF ∧ p.1.val.val.1<δS ∧ p.1.val.val.1<1 ∧
        p.1.val.val.1<1/(M+1) ∧ p.1.val.val.1<1/(K+Q+1) := by
      simpa only [δ₁,lt_min_iff] using hp.1
    have hδ := p.1.val.property
    have hMδ : M*p.1.val.val.1≤1 := by
      have H := (lt_div_iff₀ (by positivity : 0<M+1)).mp hsc.2.2.2.1
      nlinarith
    have hKQδ : (K+Q)*p.1.val.val.1≤1 := by
      have H := (lt_div_iff₀ (by positivity : 0<K+Q+1)).mp hsc.2.2.2.2
      nlinarith
    have hKδ : K*p.1.val.val.1≤1 := by
      nlinarith [mul_nonneg hQ hδ.le]
    obtain ⟨S,hS⟩ := HS p hsc.2.1 hp.2.1
    have hsep := PDELibNextR37.InteriorGeometry.separated D hp.2.1
    have hx := hf' p hp
    have hfirst : ‖(s p).1-(linearState D p S).1‖+
        ‖(s p).2-(linearState D p S).2‖≤Q*p.1.val.val.1^2 := by
      calc
        _ ≤ C*PDELibNextR36.SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2
            (increment D p (s p)) :=
          joint_difference_bound D p hS hρ hsep (s p) hx.1 hx.2.2.1
        _ ≤ C*(N*p.1.val.val.1^2) := mul_le_mul_of_nonneg_left
          (HN p (hmono hp) hsc.2.2.1.le hMδ hKδ) hC.le
        _ = _ := by dsimp [Q]; ring
    have hfield : ‖(s p).1‖≤K*p.1.val.val.1 := by
      linarith [hx.2.1,norm_nonneg (s p).2]
    have hfirstfield := linearState_field_bound D p hQ hsc.2.2.1.le S (s p)
      hfield hfirst
    have hfield' : ‖(s p).1‖≤(K+Q)*p.1.val.val.1 := by
      nlinarith [mul_nonneg hQ hδ.le]
    have hLip := HL δ₁ p hp hsc.2.2.1.le hMδ hKQδ (s p)
      (linearState D p S) hfield' hfirstfield
    exact ⟨S,hS,difference_eq D p hS hρ hsep (s p) hx.1 hx.2.2.1,hfirst,
      second_cubic_bound D p hS hC.le hL hρ hsep (s p) hx.1 hx.2.2.1
        hfirst hLip⟩

end PDELibNextR57.SelectedResponse
