import PDELibNextR28.Bubble.EnergyLocal
import PDELibNextR25.Bubble.GeneralDomainWeakRegularity
import PDELibNextR27.Bubble.ResonantDisk

/-!
# Physical Poisson/Jacobi clients of the local energy bridge

Original private PDELib R28 proofs by OpenAI Codex /energy_bridge_r28.
Actual R24 Poisson constructions and R25 weak-to-classical uniqueness are
reused with their original PDELib, Mathlib and DifferentialGeometry credits.
The weak-candidate theorem assumes only the physical weak PDE, continuous
closure values and a compact C² source; it does not assume a derivative.
The R27 rational resonant mode supplies a strictly positive actual energy
integral with an explicit interior cutoff. No H₀¹ membership or singular
parameter-uniform inverse is claimed. Personal research use only; no external
publication or transmission. Preserve all inherited authorship and notices.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped Topology
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR28.EnergyPoisson
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.GeneralDomainWeakRegularity
open EnergyLocal

/-- The local energy of an actual weak Poisson candidate is finite and obeys
Caccioppoli. All first derivatives are derived from its physical weak PDE. -/
theorem weakCandidate_caccioppoli (D : Domain) {f u η : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hu : ContinuousOn u (closure D.region))
    (hw : SmoothWeakOn D.region u (fun _ => 0) (fun x => -f x))
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ D.region) :
    Integrable (fun x => (η x)^2 * energyDensity u x) ∧
      (∫ x in D.region, (η x)^2 * energyDensity u x) ≤
        2 * (∫ x in D.region, |f x * u x| * (η x)^2) +
        4 * (∫ x in D.region, (u x)^2 * energyDensity η x) := by
  have H := classical_regular D hc hf hu hw
  have hu2 : ContDiffOn ℝ 2 u D.region := fun x hx => (H x hx).1.contDiffWithinAt
  exact ⟨energy_integrable D.isOpen hu2 hη hηc hs,
    caccioppoli D.isOpen hu2 hf.continuous.continuousOn
      (fun x hx => by rw [(H x hx).2, neg_neg]) hη hηc hs⟩

/-- The actual Banach-limit continuous Dirichlet solver inherits the estimate
when the source is compact C². This is not an arbitrary assumed solution. -/
theorem constructed_caccioppoli (D : Domain) {f η : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ D.region) :
    let u : ℂ → ℝ := PDELibNextR24.GeneralDomainContinuousPoisson.solution D hc hf.continuous
    Integrable (fun x => (η x)^2 * energyDensity u x) ∧
      (∫ x in D.region, (η x)^2 * energyDensity u x) ≤
        2 * (∫ x in D.region, |f x * u x| * (η x)^2) +
        4 * (∫ x in D.region, (u x)^2 * energyDensity η x) := by
  apply weakCandidate_caccioppoli D hc hf
    (PDELibNextR24.GeneralDomainContinuousPoisson.solution D hc hf.continuous).continuous.continuousOn
    (PDELibNextR24.GeneralDomainContinuousPoisson.smooth_weak D hc hf.continuous) hη hηc hs

/-- The R25 closure-source Poisson operator has the same energy estimate for
physical data admitting a compact C² representative. The equality of sources
on the closure is a data condition, not an assumed solution representation. -/
theorem closureSource_caccioppoli (D : Domain) (f : C(closure D.region,ℝ))
    {F η : ℂ → ℝ} (hc : HasCompactSupport F) (hF : ContDiff ℝ 2 F)
    (he : ∀x : closure D.region, F x = f x)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ D.region) :
    let u : ℂ → ℝ := PDELibNextR25.DomainPoissonData.field D f
    Integrable (fun x => (η x)^2 * energyDensity u x) ∧
      (∫ x in D.region, (η x)^2 * energyDensity u x) ≤
        2 * (∫ x in D.region, |F x * u x| * (η x)^2) +
        4 * (∫ x in D.region, (u x)^2 * energyDensity η x) := by
  dsimp only
  rw [PDELibNextR25.DomainPoissonData.field_eq_of_extension D f hc hF.continuous he]
  exact constructed_caccioppoli D hc hF hη hηc hs

namespace ResonantClient
open PDELibNextR27.ResonantDisk

/-- A fixed genuine interior cutoff, centred where the resonant mode has a
nonzero actual derivative. -/
def cutoff : ContDiffBump ((1/2 : ℂ)) := ⟨1/16, 1/8, by norm_num, by norm_num⟩

theorem cutoff_support : tsupport cutoff ⊆ domain.region := by
  rw [cutoff.tsupport_eq]
  intro z hz
  simp only [mem_closedBall, dist_eq_norm] at hz
  change ‖z - (1/2 : ℂ)‖ ≤ (1/8 : ℝ) at hz
  change z ∈ ball (0 : ℂ) 1
  rw [mem_ball, dist_eq_norm]
  have hn : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  have H := norm_add_le (z-(1/2 : ℂ)) (1/2 : ℂ)
  rw [sub_add_cancel, hn] at H
  simpa only [sub_zero] using (show ‖z‖ < (1 : ℝ) by linarith)

theorem mode_energy_at_half : energyDensity mode (1/2 : ℂ) = 1024/625 := by
  simp only [energyDensity, directional, (mode_fderiv (1/2 : ℂ)).fderiv]
  norm_num [modeGradient]

/-- The exact resonant field has strictly positive local gradient energy;
this rules out zero-field or formally vacuous energy acceptance clients. -/
theorem mode_local_energy_pos :
    0 < ∫ x in domain.region, (cutoff x)^2 * energyDensity mode x := by
  have hc := energy_integrable domain.isOpen mode_smooth.contDiffOn
    (cutoff.contDiff : ContDiff ℝ 1 (cutoff : ℂ → ℝ)) cutoff.hasCompactSupport cutoff_support
  have hgd : Continuous (energyDensity mode) := by
    have hd (v : ℂ) : Continuous (directional mode v) :=
      (mode_smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact ((hd 1).pow 2).add ((hd Complex.I).pow 2)
  have hp : 0 < ∫ x : ℂ, (cutoff x)^2 * energyDensity mode x := by
    apply integral_pos_of_integrable_nonneg_ne_zero (cutoff.continuous.pow 2 |>.mul hgd) hc
      (fun x => mul_nonneg (sq_nonneg _) (energyDensity_nonneg _ _)) (x := (1/2 : ℂ))
    change (cutoff (1/2 : ℂ))^2 * energyDensity mode (1/2 : ℂ) ≠ 0
    rw [cutoff.one_of_mem_closedBall (by simp [cutoff]), mode_energy_at_half]
    norm_num
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hp
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := (cutoff : ℂ → ℝ))
      (fun H => hx (cutoff_support H))]
    simp

/-- Actual nonzero Dirichlet Jacobi mode: the estimate uses its true potential,
source V u, true rational derivative and a proven positive energy integral. -/
theorem mode_caccioppoli :
    (∫ x in domain.region, (cutoff x)^2 * energyDensity mode x) ≤
      2 * (∫ x in domain.region, |potential x * mode x * mode x| * (cutoff x)^2) +
      4 * (∫ x in domain.region, (mode x)^2 * energyDensity cutoff x) :=
  caccioppoli domain.isOpen mode_smooth.contDiffOn
    (potential_continuous.mul mode_smooth.continuous).continuousOn
    (fun x _ => mode_equation x) (cutoff.contDiff : ContDiff ℝ 1 (cutoff : ℂ → ℝ))
    cutoff.hasCompactSupport cutoff_support

end ResonantClient
end PDELibNextR28.EnergyPoisson
