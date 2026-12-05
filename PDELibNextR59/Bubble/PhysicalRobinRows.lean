import PDELibNextR56.Bubble.NecessaryCenter
import PDELibNextR59.Bubble.DiskRobinSelection

/-!
# First reduced rows of the actual physical family in Robin coordinates

The multipliers belong to the R56 moving family. We use the R59 reciprocity
identity and its disk proof. Original private research contribution to PDELib;
the analytic and PDE results are credited in the two companion modules.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR59.RobinReciprocity
open PDELibNextR7.MovingProjection
open PDELibNextR25.PlanarGreenRobin
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR46.SelectedFamily
open PDELibNextR56.NecessaryCenter

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
/-- The physical translation rows are the two real components of the Robin
derivative. The two minus signs in the lift and in the R55 test convention
give the positive coefficient `16 π²`. The scale row still vanishes at this order. -/
theorem leadingVector_eq_robin (D : Domain) (hG : Reciprocal D) (a : D.region) :
    PDELibNextR55.BareLimit.leadingVector D a =
      ![0, 16 * Real.pi ^ 2 * fderiv ℝ (robin D) a 1,
        16 * Real.pi ^ 2 * fderiv ℝ (robin D) a Complex.I] := by
  funext i
  fin_cases i <;> simp [PDELibNextR55.BareLimit.leadingVector, robin_fderiv_apply D hG a]
    <;> field_simp <;> ring

/-- The scale-normalised physical rows of the nonlinear family converge to
the Robin derivative vector, for arbitrary convergent interior centre paths. -/
theorem actual_rows_tendsto (D : Domain) (hG : Reciprocal D) {ρ M K δ₀ : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (a : D.region) (p : ℝ → Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ AdmissibleSet D ρ M δ₀)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).1.val.val.1 = t)
    (ha : Tendsto (fun t => (p t).1.val.val.2) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ))) :
    Tendsto (fun t => (p t).1.val.val.1⁻¹ •
      PDELibNextR54.ReducedRemainder.rows D (p t) (s (p t))
        (PDELibNextR53.GrowingCutoff.width (ρ/2) (p t).1.val.val.1))
      (𝓝[>] (0 : ℝ)) (𝓝 ![0, 16 * Real.pi ^ 2 * fderiv ℝ (robin D) a 1,
        16 * Real.pi ^ 2 * fderiv ℝ (robin D) a Complex.I]) := by
  rw [← leadingVector_eq_robin D hG a]
  exact PDELibNextR56.MovingSelected.selected_rows_tendsto
    D hρ hM hK hf a a.property p hp hs ha

/-- Zeros along arbitrarily small positive scales already force criticality,
even if there are nonzero multipliers at other scales. -/
theorem critical_of_frequent_zero (D : Domain) (hG : Reciprocal D) {ρ M K δ₀ : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (a : D.region) (p : ℝ → Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ AdmissibleSet D ρ M δ₀)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).1.val.val.1 = t)
    (ha : Tendsto (fun t => (p t).1.val.val.2) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)))
    (hz : ∃ᶠ t in 𝓝[>] (0 : ℝ), (s (p t)).2 = 0) :
    fderiv ℝ (robin D) a = 0 := by
  by_contra hn
  have hsp : fderiv ℝ (regularLift D a) a ≠ 0 :=
    fun h => hn ((robin_critical_iff D hG a).mpr h)
  exact hz (multipliers_eventually_ne_zero D hρ hM hK hf a a.property p hp hs ha hsp)

/-- A necessary condition for an actual unaugmented concentrating path,
derived from the R56 weak PDE family. The centre may converge at any speed. -/
theorem critical_of_zero_multipliers (D : Domain) (hG : Reciprocal D) {ρ M K δ₀ : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (a : D.region) (p : ℝ → Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ AdmissibleSet D ρ M δ₀)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).1.val.val.1 = t)
    (ha : Tendsto (fun t => (p t).1.val.val.2) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)))
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), (s (p t)).2 = 0) :
    fderiv ℝ (robin D) a = 0 :=
  (robin_critical_iff D hG a).mpr
    (spatial_derivative_eq_zero_of_zero_multipliers D hρ hM hK hf a a.property p hp hs ha hz)

end PDELibNextR59.RobinReciprocity

namespace PDELibNextR59.DiskRobinSelection
open PDELibNextR59.RobinReciprocity
open PDELibNextR58.DiskProjection (domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR46.SelectedFamily
local instance : NormedAddCommGroup C(closure domain.region, ℝ) := inferInstance
local instance : NormedSpace ℝ C(closure domain.region, ℝ) := inferInstance
local instance : NormedAddCommGroup (zeroTrace domain) := inferInstance
local instance : NormedSpace ℝ (zeroTrace domain) := inferInstance

/-- Limiting location of the *actual* zero-multiplier paths, including those
whose centres never coincide with their limit for a positive scale. -/
theorem zero_multiplier_path_limits_at_origin {ρ M K δ₀ : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {s : Parameter domain → State domain} (hf : HasFamily domain ρ M K δ₀ s)
    (a : domain.region) (p : ℝ → Parameter domain)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ AdmissibleSet domain ρ M δ₀)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).1.val.val.1 = t)
    (ha : Tendsto (fun t => (p t).1.val.val.2) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)))
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), (s (p t)).2 = 0) : (a : ℂ) = 0 :=
  eq_zero_of_robin_critical a.property
    (critical_of_zero_multipliers domain disk_reciprocal hρ hM hK hf a p hp hs ha hz)

/-- Strong exclusion: if the centres approach a nonzero interior point, at
least one physical multiplier is nonzero at every sufficiently small scale. -/
theorem eventually_nonzero_at_offcentre {ρ M K δ₀ : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {s : Parameter domain → State domain} (hf : HasFamily domain ρ M K δ₀ s)
    (a : domain.region) (ha₀ : (a : ℂ) ≠ 0) (p : ℝ → Parameter domain)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ AdmissibleSet domain ρ M δ₀)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).1.val.val.1 = t)
    (ha : Tendsto (fun t => (p t).1.val.val.2) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (s (p t)).2 ≠ 0 := by
  apply PDELibNextR56.NecessaryCenter.multipliers_eventually_ne_zero
    domain hρ hM hK hf a a.property p hp hs ha
  intro hsp
  exact ha₀ (eq_zero_of_robin_critical a.property ((robin_critical_iff domain disk_reciprocal a).mpr hsp))

end PDELibNextR59.DiskRobinSelection
