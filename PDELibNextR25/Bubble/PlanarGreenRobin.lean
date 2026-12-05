import PDELibNextR25.Bubble.HarmonicDiagonalC1
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Normalized planar Green and Robin fields from the actual Perron correction

Original private PDELib R25 proofs by OpenAI Codex /weak_identification_r25.
The R7 field has boundary value 4 log |z-ξ|. For the positive operator -Δ,
this file fixes Γ = -log |z-ξ|/(2π), H = -regularLift/(8π), G = Γ-H,
and R(ξ) = H(ξ,ξ). Every pole theorem requires ξ in the actual open domain;
positive boundary separation is derived, not used in place of interiority.
No symmetry, source-integral representation, or Robin Hessian is claimed.
Retain inherited PDELib, Mathlib and DifferentialGeometry author attribution
and personal research-use scope. Definitions at the pole use Lean's total log;
the renormalization statement explicitly concerns the punctured limit.
-/
noncomputable section
open Set Metric Real Filter Topology InnerProductSpace
namespace PDELibNextR25.PlanarGreenRobin
open PDELibNextR7.MovingProjection
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR24.HarmonicDiagonal

/-- Fundamental solution with respect to planar volume for the operator `-Δ`. -/
def fundamental (ξ z : ℂ) : ℝ := -Real.log ‖z-ξ‖ / (2*Real.pi)

/-- The normalized harmonic term in the convention `G = Γ-H`. -/
def regularPart (D : Domain) (ξ z : ℂ) : ℝ := -regularLift D ξ z / (8*Real.pi)

/-- The actual Perron Dirichlet Green candidate; its point source is proved
in `PlanarGreenDistribution`. -/
def kernel (D : Domain) (ξ z : ℂ) : ℝ := fundamental ξ z-regularPart D ξ z

/-- The diagonal value of the actual normalized regular part. -/
def robin (D : Domain) (ξ : ℂ) : ℝ := regularPart D ξ ξ

theorem robin_eq_diagonal (D : Domain) (ξ : ℂ) :
    robin D ξ = -diagonal D ξ / (8*Real.pi) := rfl

theorem regularData_eq_log (ξ z : ℂ) : regularData ξ z = 4*Real.log ‖z-ξ‖ := by
  simp only [regularData,sqDist,Real.log_pow]
  norm_num
  ring

/-- The regular term is genuinely harmonic and continuous on the domain closure. -/
theorem regularPart_harmonic {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) :
    HarmonicContOnCl (regularPart D ξ) D.region := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  have H := (regularLift_harmonic hd hsep).const_smul (-(8*Real.pi)⁻¹)
  convert H using 1
  funext z
  simp only [regularPart,Pi.smul_apply,smul_eq_mul]
  ring

/-- The constructed normalized regular part has exactly the fundamental
solution's boundary data. -/
theorem regularPart_boundary {D : Domain} {ξ z : ℂ} (hξ : ξ∈D.region)
    (hz : z∈frontier D.region) : regularPart D ξ z = fundamental ξ z := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  have ht := (lift_spec D (regularData_continuous hd hsep)).2 hz
  change regularLift D ξ z = regularData ξ z at ht
  rw [regularPart,ht,regularData_eq_log,fundamental]
  field_simp
  ring

/-- Exact zero Dirichlet boundary values on the original domain. -/
theorem kernel_boundary {D : Domain} {ξ z : ℂ} (hξ : ξ∈D.region)
    (hz : z∈frontier D.region) : kernel D ξ z = 0 := by
  simp only [kernel,regularPart_boundary hξ hz,sub_self]

/-- The actual kernel is harmonic at every interior point other than its pole. -/
theorem harmonic_kernel {D : Domain} {ξ z : ℂ} (hξ : ξ∈D.region)
    (hz : z∈D.region) (hne : z≠ξ) : HarmonicAt (kernel D ξ) z := by
  have hlog := (show AnalyticAt ℂ (fun x : ℂ => x-ξ) z by fun_prop).harmonicAt_log_norm
    (sub_ne_zero.mpr hne)
  have hΓ : HarmonicAt (fundamental ξ) z := by
    convert hlog.const_smul (c := -(2*Real.pi)⁻¹) using 1
    funext x
    simp only [fundamental,Pi.smul_apply,smul_eq_mul]
    ring
  exact hΓ.sub ((regularPart_harmonic hξ).1 z hz)

/-- Exact singularity subtraction, with its sign fixed before taking a limit. -/
theorem renormalized_kernel (D : Domain) (ξ z : ℂ) :
    kernel D ξ z+Real.log ‖z-ξ‖/(2*Real.pi) = -regularPart D ξ z := by
  unfold kernel fundamental
  ring

/-- Removing the logarithmic pole converges to the negative Robin value. -/
theorem tendsto_renormalized_kernel {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) :
    Tendsto (fun z : ℂ => kernel D ξ z+Real.log ‖z-ξ‖/(2*Real.pi))
      (𝓝[≠] ξ) (𝓝 (-robin D ξ)) := by
  simp_rw [renormalized_kernel]
  exact (((regularPart_harmonic hξ).1 ξ hξ).1.continuousAt.neg.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {ξ}ᶜ))

/-- The old physical matching load now has an actual normalized Robin interpretation. -/
theorem matchingLoad_eq_robin (D : Domain) (a : ℝ) (ξ : ℂ) :
    matchingLoad D a ξ = 8*a*Real.exp (8*Real.pi*robin D ξ) := by
  unfold matchingLoad robin regularPart
  congr 2
  field_simp

/-- The constructed Robin field inherits the proved full moving-diagonal C¹ regularity. -/
theorem robin_contDiffOn_one (D : Domain) : ContDiffOn ℝ 1 (robin D) D.region := by
  exact (HarmonicDiagonalC1.diagonal_contDiffOn_one D).neg.div_const (8*Real.pi)

end PDELibNextR25.PlanarGreenRobin
