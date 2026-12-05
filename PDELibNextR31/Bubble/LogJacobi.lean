import PDELibNextR31.Bubble.LogCutoffEnergy
import PDELibNextR30.Bubble.EnergyLocalization
import PDELibNextR29.Bubble.SmoothBubbleSourcePoisson

/-!
# Logarithmic cutoff of the actual three Jacobi modes

Original private PDELib R31 proofs by OpenAI Codex /root. The cutoff is the
actual smooth logarithmic field constructed by OpenAI Codex (contributor log_cutoff_r31); its
energy is derived there from planar integration. The three uncut fields solve
the actual Jacobi PDE, and their physical moments were explicitly computed in
R28. Here all these premises are discharged for the logarithmically cut fields.
This proves finite-mode energy smallness, not an inverse on the infinite-
dimensional complement or a nonlinear branch. Preserve all inherited PDELib,
Mathlib and DifferentialGeometry authors/license notices. Personal research
use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter
open scoped Topology
namespace PDELibNextR31.LogJacobi
open PDELibNextR28.BubbleMomentModes (jacobi weight gram)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.EnergyLocal (energyDensity energyDensity_nonneg)

/-- The inner radius retains the original physical moment support. -/
def cutoff (δ T : ℝ) (ξ : ℂ) : ℂ→ℝ := LogCutoff.cutoff (δ*Real.exp 1) T ξ

def basis (δ T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  cutoff δ T ξ z*jacobi δ ξ i z

theorem cutoff_smooth {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (n : ℕ∞) :
    ContDiff ℝ n (cutoff δ T ξ) := LogCutoff.cutoff_smooth (by positivity) hT ξ n

theorem cutoff_compact {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    HasCompactSupport (cutoff δ T ξ) := LogCutoff.cutoff_compact (by positivity) hT ξ

theorem basis_smooth {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) (n : ℕ∞) :
    ContDiff ℝ n (basis δ T ξ i) :=
  (cutoff_smooth hδ hT ξ n).mul (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i n)

theorem basis_compact {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (basis δ T ξ i) := (cutoff_compact hδ hT ξ).mul_right

theorem basis_tsupport {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    tsupport (basis δ T ξ i)⊆closedBall ξ ((δ*Real.exp 1)*Real.exp T) :=
  tsupport_mul_subset_left.trans (LogCutoff.cutoff_tsupport (by positivity) hT ξ)

/-- Actual original physical moments are left completely unchanged. -/
theorem weight_basis {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) (z : ℂ) :
    weight δ ξ i z*basis δ T ξ j z=weight δ ξ i z*jacobi δ ξ j z := by
  by_cases hz : ‖z-ξ‖≤δ*Real.exp 1
  · have hc : cutoff δ T ξ z=1 := LogCutoff.cutoff_one (by positivity) hT ξ hz
    simp only [basis,hc,one_mul]
  · simp only [PDELibNextR28.BubbleMomentModes.weight_outer hδ ξ i (le_of_not_ge hz),zero_mul]

theorem basis_gram {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    (∫ z,weight δ ξ i z*basis δ T ξ j z)=if i=j then gram i else 0 := by
  simp_rw [weight_basis hδ hT]
  exact PDELibNextR28.BubbleMomentModes.actual_gram hδ ξ i j

/-- The full physical Jacobi quadratic, retaining its negative potential term. -/
def modeEnergy (δ T : ℝ) (ξ : ℂ) (i : Fin 3) : ℝ :=
  (∫ z,energyDensity (basis δ T ξ i) z)-(∫ z,coefficient δ ξ z*(basis δ T ξ i z)^2)

theorem modeEnergy_eq {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    modeEnergy δ T ξ i=∫ z,(jacobi δ ξ i z)^2*energyDensity (cutoff δ T ξ) z :=
  PDELibNextR30.EnergyLocalizationBasic.jacobi_cutoff_energy
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 2)
    (PDELibNextR30.JacobiDefectModes.jacobi_equation hδ ξ i)
    (cutoff_smooth hδ hT ξ 1) (cutoff_compact hδ hT ξ)

theorem modeEnergy_nonneg {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    0≤modeEnergy δ T ξ i := by
  rw [modeEnergy_eq hδ hT]
  exact integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (energyDensity_nonneg _ z))

/-- All three modes, including dilation, have a genuinely vanishing logarithmic bound. -/
theorem modeEnergy_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    modeEnergy δ T ξ i≤LogCutoffEnergy.energyConstant/T := by
  rw [modeEnergy_eq hδ hT]
  have hχ := cutoff_smooth hδ hT ξ 2
  have hc := cutoff_compact hδ hT ξ
  have hed := PDELibNextR29.CompactEnergy.density_continuous hχ
  have hec := PDELibNextR29.CompactEnergy.density_compact hc
  have hei : Integrable (energyDensity (cutoff δ T ξ)) := hed.integrable_of_hasCompactSupport hec
  have hw : Integrable (fun z => (jacobi δ ξ i z)^2*energyDensity (cutoff δ T ξ) z) := (((PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 0).continuous.pow 2).mul hed).integrable_of_hasCompactSupport hec.mul_left
  calc
    _ ≤ ∫ z,energyDensity (cutoff δ T ξ) z := by
      apply integral_mono hw hei
      intro z
      have hsq : (jacobi δ ξ i z)^2≤1 := by
        have h := PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z
        exact (sq_le_one_iff_abs_le_one _).mpr h
      exact (mul_le_mul_of_nonneg_right hsq (energyDensity_nonneg _ z)).trans_eq (one_mul _)
    _ = _ := LogCutoffEnergy.energy_eq (by positivity) hT ξ

/-- Every actual mode has vanishing energy along any positive concentrating
scale/centre path when the logarithmic transition width tends to infinity. -/
theorem modeEnergy_tendsto_zero {α : Type*} {l : Filter α}
    (δ T : α→ℝ) (ξ : α→ℂ) (hδ : ∀a,0<δ a) (hT : ∀a,0<T a)
    (hlim : Filter.Tendsto T l Filter.atTop) (i : Fin 3) :
    Filter.Tendsto (fun a => modeEnergy (δ a) (T a) (ξ a) i) l (𝓝 0) := by
  have hb : Filter.Tendsto (fun a => LogCutoffEnergy.energyConstant/T a) l (𝓝 0) := by
    have h : Tendsto (fun a => LogCutoffEnergy.energyConstant*(T a)⁻¹) l
        (𝓝 (LogCutoffEnergy.energyConstant*0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlim)
    simpa only [mul_zero,div_eq_mul_inv] using h
  exact squeeze_zero (fun a => modeEnergy_nonneg (hδ a) (hT a) (ξ a) i)
    (fun a => modeEnergy_le (hδ a) (hT a) (ξ a) i) hb

/-- Explicit source and actual original-domain Poisson response for each logarithmic mode. -/
def sourceMap (D : PDELibNextR7.MovingProjection.Domain) {δ T : ℝ}
    (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) : C(closure D.region,ℝ) :=
  PDELibNextR29.SmoothBubbleSourcePoisson.laplaceSource D (basis_smooth hδ hT ξ i 2)

theorem poisson_sourceMap (D : PDELibNextR7.MovingProjection.Domain) {δ T : ℝ}
    (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (hball : closedBall ξ ((δ*Real.exp 1)*Real.exp T)⊆D.region) (i : Fin 3) :
    PDELibNextR25.DomainPoissonOperator.poisson D (sourceMap D hδ hT ξ i)=
      (⟨fun z => basis δ T ξ i z,
        (basis_smooth hδ hT ξ i 0).continuous.comp continuous_subtype_val⟩ : C(closure D.region,ℝ)) :=
  PDELibNextR29.SmoothBubbleSourcePoisson.poisson_laplaceSource_of_tsupport D
    (basis_smooth hδ hT ξ i 2) ((basis_tsupport hδ hT ξ i).trans hball)

end PDELibNextR31.LogJacobi
