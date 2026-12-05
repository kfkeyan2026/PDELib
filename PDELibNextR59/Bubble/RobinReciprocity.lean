import PDELibNextR25.Bubble.PlanarGreenRobin

/-!
# Robin criticality for the actual first reduced rows

On a domain with a reciprocal Dirichlet Green kernel, differentiating the
pole and the observation variable at the diagonal gives the same functional.
In the sign convention of R25 the Robin derivative is therefore
`-(4π)⁻¹` times the spatial derivative of the unnormalised Perron lift.
Reciprocity is a geometric kernel hypothesis. It is
verified on the disk in the companion module.

Original private research contribution to PDELib. Reuses the R25 Green
normalisation and moving-diagonal calculus, and the R56 physical multiplier
limit. We acknowledge the authors of these PDELib modules and mathlib.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR59.RobinReciprocity
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR24.HarmonicDiagonal
open PDELibNextR25.HarmonicDiagonalC1
open PDELibNextR25.PlanarGreenRobin

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance

/-- Only the usual off-diagonal kernel reciprocity is required. -/
def Reciprocal (D : Domain) : Prop :=
  ∀ a ∈ D.region, ∀ z ∈ D.region, a ≠ z → kernel D a z = kernel D z a

theorem lift_swap (D : Domain) (hG : Reciprocal D) {a z : ℂ}
    (ha : a ∈ D.region) (hz : z ∈ D.region) :
    regularLift D a z = regularLift D z a := by
  by_cases h : a = z
  · subst z
    rfl
  have hfund : fundamental a z = fundamental z a := by
    unfold fundamental
    rw [norm_sub_rev z a]
  have H := hG a ha z hz h
  unfold kernel at H
  rw [hfund] at H
  have hreg : regularPart D a z = regularPart D z a := by linarith
  unfold regularPart at hreg
  have hp : 8 * Real.pi ≠ 0 := by positivity
  exact neg_inj.mp ((div_left_inj₀ hp).mp hreg)

/-- Pole differentiation of the harmonic lift, followed by evaluation at the
pole, coincides with spatial differentiation there. -/
theorem center_eq_space (D : Domain) (hG : Reciprocal D) (a : D.region) :
    centerDiagonal D a = fderiv ℝ (regularLift D a) a := by
  obtain ⟨d, hd, hsep⟩ := exists_separated_of_mem a.property
  let ev : C(closure D.region, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (⟨a, subset_closure a.property⟩ : closure D.region)
  have hc := ev.hasFDerivAt.comp (a : ℂ) (regularFunction_hasFDerivAt hd hsep)
  have he : ev ∘ regularFunction D =ᶠ[𝓝 (a : ℂ)] regularLift D a := by
    filter_upwards [D.isOpen.mem_nhds a.property] with z hz
    obtain ⟨e, he, hzsep⟩ := exists_separated_of_mem hz
    change regularFunction D z ⟨a, subset_closure a.property⟩ = regularLift D a z
    rw [regularFunction_apply he hzsep]
    exact lift_swap D hG hz a.property
  unfold centerDiagonal
  rw [(regularFunction_hasFDerivAt hd hsep).fderiv]
  exact hc.fderiv.symm.trans he.fderiv_eq

/-- Exact normalization of the Robin derivative, as an equality of real
continuous linear functionals on the plane. -/
theorem robin_fderiv_apply (D : Domain) (hG : Reciprocal D) (a : D.region) (v : ℂ) :
    fderiv ℝ (robin D) a v = -(fderiv ℝ (regularLift D a) a v) / (4 * Real.pi) := by
  have hfun : robin D = (-(8 * Real.pi)⁻¹) • diagonal D := by
    funext x
    rw [robin_eq_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, fderiv_const_smul_field, Pi.smul_apply, fderiv_diagonal_eq D a, center_eq_space D hG a]
  simp only [smul_apply, add_apply, smul_eq_mul]
  field_simp
  ring

theorem robin_critical_iff (D : Domain) (hG : Reciprocal D) (a : D.region) :
    fderiv ℝ (robin D) a = 0 ↔ fderiv ℝ (regularLift D a) a = 0 := by
  constructor
  · intro H
    ext v
    have hv := robin_fderiv_apply D hG a v
    rw [H] at hv
    simp only [zero_apply] at hv ⊢
    have hp : 4 * Real.pi ≠ 0 := by positivity
    have h := (eq_div_iff hp).mp hv
    linarith
  · intro H
    ext v
    simp [robin_fderiv_apply D hG a v, H]

end PDELibNextR59.RobinReciprocity
