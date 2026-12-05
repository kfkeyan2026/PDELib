import PDELibNextR30.Bubble.EnergyScaling

/-!
# Actual energy of the expanding physical cutoff

Original private PDELib R31 proofs by OpenAI Codex (contributor energy_r31).
The cutoff energy is a genuine planar Lebesgue integral of actual derivatives.
Its scale/centre invariance follows from the proved Laplacian rescaling and
compact integration by parts. Its strict positivity follows from the actual
nonzero compact cutoff, rather than an assumed positive constant.
Preserve inherited Mathlib, PDELib and DifferentialGeometry authors/notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped Topology
namespace PDELibNextR31.ExpandedEnergyCutoff
open PDELibNextR29.SmoothBubbleBasis (cutoff)
open PDELibNextR28.EnergyLocal (energyDensity directional)

/-- One fixed, actual cutoff energy. -/
def unitEnergy : ℝ := ∫ z, energyDensity (cutoff (by norm_num : (0:ℝ)<1) 0) z

/-- Every positive physical scale has exactly the same planar cutoff energy. -/
theorem energy_eq_unit {ρ : ℝ} (hρ : 0<ρ) (ξ : ℂ) :
    (∫ z, energyDensity (cutoff hρ ξ) z)=unitEnergy := by
  rw [←PDELibNextR29.CompactEnergy.source_energy_eq (cutoff hρ ξ).contDiff
    (cutoff hρ ξ).hasCompactSupport]
  unfold unitEnergy
  rw [←PDELibNextR29.CompactEnergy.source_energy_eq
    (cutoff (by norm_num : (0:ℝ)<1) 0).contDiff
    (cutoff (by norm_num : (0:ℝ)<1) 0).hasCompactSupport]
  have hc : (cutoff hρ ξ : ℂ→ℝ)=PDELibNextR29.SmoothBubbleScaling.rescale ρ ξ
      (cutoff (by norm_num : (0:ℝ)<1) 0) :=
    funext (fun z => PDELibNextR29.SmoothBubbleParameters.cutoff_scaling hρ ξ z)
  calc
    _ = ∫ z, ρ⁻¹^2 * ((-Laplacian.laplacian
        ((cutoff (by norm_num : (0:ℝ)<1) 0) : ℂ→ℝ) (ρ⁻¹ • (z-ξ))) *
        cutoff (by norm_num : (0:ℝ)<1) 0 (ρ⁻¹ • (z-ξ))) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hc,PDELibNextR29.SmoothBubbleScaling.source_rescale
        (cutoff (by norm_num : (0:ℝ)<1) 0).contDiff]
      simp only [PDELibNextR29.SmoothBubbleScaling.rescale,mul_assoc]
    _ = _ := PDELibNextR30.EnergyScaling.integral_rescaled_density hρ ξ
      (fun z : ℂ => (-Laplacian.laplacian
        ((cutoff (by norm_num : (0:ℝ)<1) 0) : ℂ→ℝ) z) *
        cutoff (by norm_num : (0:ℝ)<1) 0 z)

/-- Strict positivity comes from a genuinely nonzero compact C∞ function. -/
theorem unitEnergy_pos : 0<unitEnergy := by
  apply PDELibNextR29.CompactEnergy.energy_pos
    (cutoff (by norm_num : (0:ℝ)<1) 0).contDiff
    (cutoff (by norm_num : (0:ℝ)<1) 0).hasCompactSupport
  intro h
  have hc := congrFun h 0
  have hv : cutoff (by norm_num : (0:ℝ)<1) 0 (0:ℂ)=1 :=
    (cutoff (by norm_num : (0:ℝ)<1) 0).one_of_mem_closedBall (by
      simp only [cutoff,mem_closedBall,dist_self,one_mul]
      positivity)
  simp only [hv,Pi.zero_apply] at hc
  norm_num at hc

/-- The actual gradient vanishes on the whole region where the cutoff is one. -/
theorem density_zero_inner {ρ : ℝ} (hρ : 0<ρ) (ξ : ℂ) {z : ℂ}
    (hz : ‖z-ξ‖<ρ*Real.exp 1) : energyDensity (cutoff hρ ξ) z=0 := by
  have he := (cutoff hρ ξ).eventuallyEq_one_of_mem_ball (by
    simpa only [cutoff,mem_ball,dist_eq_norm] using hz)
  have hd := he.fderiv_eq (𝕜:=ℝ)
  simp [energyDensity,directional,hd]

/-- A nonzero gradient density can occur only beyond the true inner radius. -/
theorem inner_le_of_density_ne_zero {ρ : ℝ} (hρ : 0<ρ) (ξ : ℂ) {z : ℂ}
    (hz : energyDensity (cutoff hρ ξ) z≠0) : ρ*Real.exp 1≤‖z-ξ‖ := by
  by_contra hn
  exact hz (density_zero_inner hρ ξ (lt_of_not_ge hn))

/-- Actual mode weights are integrable against this compact derivative density. -/
theorem weighted_integrable {ρ : ℝ} (hρ : 0<ρ) (ξ : ℂ)
    {u : ℂ→ℝ} (hu : Continuous u) :
    Integrable (fun z => (u z)^2*energyDensity (cutoff hρ ξ) z) := by
  exact ((hu.pow 2).mul
    (PDELibNextR29.CompactEnergy.density_continuous (cutoff hρ ξ).contDiff)).integrable_of_hasCompactSupport
      (PDELibNextR29.CompactEnergy.density_compact (cutoff hρ ξ).hasCompactSupport).mul_left

end PDELibNextR31.ExpandedEnergyCutoff
