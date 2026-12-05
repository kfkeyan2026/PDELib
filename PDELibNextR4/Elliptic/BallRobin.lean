module
public import PDELibNextR3.Elliptic.BallGreenKernel

/-! # Robin function of the Euclidean ball
The convention is the positive regular part Φ−G for −Δ. The formula applies
in arbitrary dimension d≥3 and is obtained in physical pole coordinates.
Private research. Original PDELib proofs using the Kelvin kernel. -/
@[expose] public noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.BallGreenKernel
open BallInversion NewtonPotential
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem imageDistance_at_pole {a : X} (hn : a ≠ 0) (ha : ‖a‖ < 1) :
    imageDistance a a = 1-‖a‖^2 := by
  have eq := square_gap hn a
  rw [sub_self,norm_zero,zero_pow (by decide),sub_zero] at eq
  have hi : 0 ≤ imageDistance a a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  nlinarith

theorem robin_value {a : X} (ha : ‖a‖ < 1) :
    correction a a = coefficient d * (1-‖a‖^2)^(2-(d:ℝ)) := by
  by_cases hz : a=0
  · subst a
    simp [correction]
  · have hr := reflected_formula hz a
    unfold kernel at hr
    rw [imageDistance_at_pole hz ha] at hr
    simp only [pole] at hr
    linarith

/-- Subtract the physical Green function from the Newton singularity, then
send the observation point to the pole through punctured neighborhoods. -/
theorem robin_limit {a : X} (ha : ‖a‖ < 1) :
    Tendsto (fun x => pole a x - kernel a x) (𝓝[≠] a)
      (𝓝 (coefficient d * (1-‖a‖^2)^(2-(d:ℝ)))) := by
  have he : (fun x => pole a x - kernel a x) = correction a := by
    funext x
    dsimp [kernel]
    ring
  rw [he,← robin_value ha]
  exact (harmonic_correction ha ha.le).1.continuousAt.continuousWithinAt

theorem robin_boundary_weight {a : X} (ha : ‖a‖ < 1) :
    correction a a * ((1-‖a‖)*(1+‖a‖))^((d:ℝ)-2) = coefficient d := by
  rw [robin_value ha,show (1-‖a‖)*(1+‖a‖) = 1-‖a‖^2 by ring,mul_assoc]
  have hp : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [← Real.rpow_add hp,show 2-(d:ℝ)+((d:ℝ)-2)=0 by ring,Real.rpow_zero,mul_one]

end PDELib.Elliptic.BallGreenKernel
