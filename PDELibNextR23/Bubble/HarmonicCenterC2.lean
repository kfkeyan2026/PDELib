import PDELibNextR23.Bubble.HarmonicCenterSecond

/-!
# Actual C² centre dependence of the Perron correction

Original private PDELib R23 proofs, 2026, by OpenAI Codex /robin_plan_r23.
The actual iterated Fréchet derivative is continuous in operator norm: compact
boundary continuity transports through the constructed bounded Perron solver.
This is uniform closed-domain C² dependence on the centre parameter only.
No spatial or mixed derivative, or Robin diagonal Hessian, is asserted here.
Retain inherited Mathlib/PDELib authorship and personal research-use scope.
-/
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace PDELibNextR23.HarmonicCenterC2
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open HarmonicCenterSecondData HarmonicCenterSecond

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (ℂ →L[ℝ] C(closure D.region,ℝ)) :=
  inferInstance
local instance (D : Domain) : NormedSpace ℝ (ℂ →L[ℝ] C(closure D.region,ℝ)) := inferInstance

/-- Proof-independent boundary Hessian data at an interior centre. -/
def interiorSecondBoundary (D : Domain) (ξ : D.region) (k h : ℂ) :
    C(frontier D.region,ℝ) :=
  ⟨fun z => secondData ξ k h z, by
    obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem ξ.property
    exact continuousOn_iff_continuous_domRestrict.mp (secondData_continuous hd hsep k h)⟩

theorem actualSecond_apply (D : Domain) (ξ : D.region) (k h : ℂ) :
    fderiv ℝ (fderiv ℝ (regularFunction D)) ξ k h=
      operator D (interiorSecondBoundary D ξ k h) := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem ξ.property
  rw [fderiv_fderiv_eq hd hsep,hessian_apply]
  rfl

theorem interiorSecondBoundary_continuous (D : Domain) (k h : ℂ) :
    Continuous (fun ξ : D.region => interiorSecondBoundary D ξ k h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : D.region × frontier D.region =>
    -4*(h*k/(q.2.1-q.1.1)^2).re)
  have Hden : Continuous (fun q : D.region × frontier D.region =>
      (q.2.1-q.1.1)^2) := by fun_prop
  have Hne : ∀ q : D.region × frontier D.region, (q.2.1-q.1.1)^2≠0 := by
    intro q
    apply pow_ne_zero 2
    intro heq
    have hz := q.2.property
    have hzout : q.2.1 ∉ D.region :=
      (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr D.isOpen)) hz
    exact hzout (sub_eq_zero.mp heq ▸ q.1.property)
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_const (y := h*k)).div Hden Hne))

/-- Continuity is in the double operator norm, not only after evaluation. -/
theorem actualSecond_continuous (D : Domain) :
    Continuous (fun ξ : D.region => fderiv ℝ (fderiv ℝ (regularFunction D)) ξ) := by
  apply continuous_clm_apply.mpr
  intro k
  apply continuous_clm_apply.mpr
  intro h
  simp_rw [actualSecond_apply]
  exact (operator D).continuous.comp (interiorSecondBoundary_continuous D k h)

theorem actualSecond_continuousOn (D : Domain) :
    ContinuousOn (fderiv ℝ (fderiv ℝ (regularFunction D))) D.region := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact actualSecond_continuous D

theorem actualFirst_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (fderiv ℝ (regularFunction D)) D.region := by
  have H : ContDiffOn ℝ ((0:ℕ∞ω)+1) (fderiv ℝ (regularFunction D)) D.region := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mpr
    refine ⟨?_,by norm_num,?_⟩
    · intro ξ hξ
      obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
      exact (fderiv_hasFDerivAt hd hsep).differentiableAt.differentiableWithinAt
    · exact contDiffOn_zero.mpr (actualSecond_continuousOn D)
  exact H

/-- Genuine Banach-valued C² centre dependence of the actual harmonic lift. -/
theorem regularFunction_contDiffOn_two (D : Domain) :
    ContDiffOn ℝ 2 (regularFunction D) D.region := by
  have H : ContDiffOn ℝ ((1:ℕ∞ω)+1) (regularFunction D) D.region := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mpr
    refine ⟨?_,by norm_num,actualFirst_contDiffOn D⟩
    intro ξ hξ
    obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
    exact (regularFunction_hasFDerivAt hd hsep).differentiableAt.differentiableWithinAt
  exact H

end PDELibNextR23.HarmonicCenterC2
