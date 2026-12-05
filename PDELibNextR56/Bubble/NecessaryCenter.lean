import PDELibNextR56.Bubble.MovingSelected

/-!
# A necessary spatial condition and exclusion for actual zero multipliers

Original private PDELib R56 proofs by OpenAI Codex /root. These statements
use the actual moving-centre limit and the original source/test matrix inverse.
They identify vanishing of the genuine spatial derivative of regularLift,
not the derivative of a Robin function. The nonstationary exclusion applies
to the same constructed augmented family, and does not construct a common
zero or an unaugmented concentrating solution. Inherited PDELib, Mathlib and
DifferentialGeometry authors and license notices are retained. Personal
research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR56.NecessaryCenter
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR46.SelectedFamily
open PDELibNextR55.BareLimit (leadingVector)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- The two actual real axes determine a real-linear functional on the plane. -/
theorem linearMap_eq_zero_of_axes (g : ℂ →L[ℝ] ℝ)
    (h₁ : g 1=0) (hI : g Complex.I=0) : g=0 := by
  ext z
  have hz : z=z.re • (1:ℂ)+z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hz,map_add,map_smul,map_smul,h₁,hI]
  simp

/-- Zero leading vector is equivalent to the vanishing actual spatial derivative. -/
theorem leading_eq_zero_iff (D : Domain) (ξ : ℂ) :
    leadingVector D ξ=0 ↔ fderiv ℝ (regularLift D ξ) ξ=0 := by
  constructor
  · intro h
    have h₁ : (4*Real.pi)*(fderiv ℝ (regularLift D ξ) ξ) 1=0 := by
      simpa [leadingVector] using congrFun h (1:Fin 3)
    have hI : (4*Real.pi)*(fderiv ℝ (regularLift D ξ) ξ) Complex.I=0 := by
      simpa [leadingVector] using congrFun h (2:Fin 3)
    have hp : 4*Real.pi≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    exact linearMap_eq_zero_of_axes _
      ((mul_eq_zero.mp h₁).resolve_left hp) ((mul_eq_zero.mp hI).resolve_left hp)
  · intro h
    ext i
    fin_cases i <;> simp [leadingVector,h]

/-- The real positive Gram inverse preserves the zero test for the leading vector. -/
theorem inverse_leading_eq_zero_iff (D : Domain) (ξ : ℂ) :
    MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0 (leadingVector D ξ)=0 ↔
      fderiv ℝ (regularLift D ξ) ξ=0 := by
  constructor
  · intro h
    apply (leading_eq_zero_iff D ξ).mp
    have H:=congrArg (MixedInverse.operator (by norm_num : (0:ℝ)<1) 1 0) h
    simpa only [MixedInverse.operator_inverse (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<1),map_zero] using H
  · intro h
    rw [(leading_eq_zero_iff D ξ).mpr h,map_zero]

/-- Along any admissible moving-centre path, actual vanishing multipliers force
the actual spatial derivative to vanish at its interior limiting centre. -/
theorem spatial_derivative_eq_zero_of_zero_multipliers (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (ξ : ℂ) (hξ : ξ∈D.region) (p : ℝ→Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀)
    (hscale : ∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1=t)
    (hcenter : Tendsto (fun t=>(p t).1.val.val.2) (𝓝[>] (0:ℝ)) (𝓝 ξ))
    (hzero : ∀ᶠ t in 𝓝[>] (0:ℝ),(s (p t)).2=0) :
    fderiv ℝ (regularLift D ξ) ξ=0 := by
  have H:=MovingSelected.selected_multipliers_tendsto D hρ hM hK hf ξ hξ
    p hp hscale hcenter
  have H₀ : Tendsto (fun t=>(p t).1.val.val.1⁻¹ • (s (p t)).2)
      (𝓝[>] (0:ℝ)) (𝓝 (0:Fin 3→ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hzero] with t ht
    simp [ht]
  exact (inverse_leading_eq_zero_iff D ξ).mp (tendsto_nhds_unique H H₀)

/-- A nonstationary interior centre is excluded: the actual multiplier vector
is nonzero at all sufficiently small scales along every such admissible path. -/
theorem multipliers_eventually_ne_zero (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (ξ : ℂ) (hξ : ξ∈D.region) (p : ℝ→Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀)
    (hscale : ∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1=t)
    (hcenter : Tendsto (fun t=>(p t).1.val.val.2) (𝓝[>] (0:ℝ)) (𝓝 ξ))
    (hgrad : fderiv ℝ (regularLift D ξ) ξ≠0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),(s (p t)).2≠0 := by
  have H:=MovingSelected.selected_multipliers_tendsto D hρ hM hK hf ξ hξ
    p hp hscale hcenter
  have hn : MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0
      (leadingVector D ξ)≠0 := fun h=>hgrad ((inverse_leading_eq_zero_iff D ξ).mp h)
  filter_upwards [H.eventually_ne hn] with t ht
  intro hz
  apply ht
  simp [hz]

end PDELibNextR56.NecessaryCenter
