import PDELibNextR28.Bubble.EnergyLocal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Actual full-plane energy of compact smooth fields

Original private PDELib R29 proofs by OpenAI Codex /compact_energy_r29.
We reuse R28's genuine Cartesian Fréchet-derivative integration identity,
including the inherited DifferentialGeometry local integration-by-parts theorem
(qinz1yang; Apache-2.0), and Mathlib's mean-value and positive-measure theorems.
Positivity below is derived from the actual derivative and compact support;
neither a weak gradient nor a positive energy form is supplied as an assumption.
This is a compact-test energy bridge, not a global H₀¹ or Green symmetry theorem.
Retain inherited provenance, author and license notices. Personal research use.
-/
noncomputable section
open Set MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR29.CompactEnergy
open PDELibNextR28.EnergyLocal

theorem density_continuous {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (energyDensity u) :=
  continuousOn_univ.mp (energyDensity_continuousOn isOpen_univ hu.contDiffOn)

theorem density_compact {u : ℂ → ℝ} (hc : HasCompactSupport u) :
    HasCompactSupport (energyDensity u) := by
  have he : energyDensity u = (fun x => directional u 1 x * directional u 1 x +
      directional u Complex.I x * directional u Complex.I x) := by
    funext x
    simp only [energyDensity,pow_two]
  rw [he]
  exact ((hc.fderiv_apply ℝ 1).mul_right).add ((hc.fderiv_apply ℝ Complex.I).mul_right)

theorem energy_integrable {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) : Integrable (energyDensity u) :=
  (density_continuous hu).integrable_of_hasCompactSupport (density_compact hc)

theorem source_pair_integrable {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun x => -Laplacian.laplacian u x * v x) :=
  ((continuous_iff_continuousAt.mpr (fun _ => hu.contDiffAt.continuousAt_laplacian)).neg.mul hv).integrable_of_hasCompactSupport hc.mul_left

/-- The actual source pairing and first-derivative pairing agree, with compact
test function and genuine differentiability as the only analytic inputs. -/
theorem source_pair_eq_gradient {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    (∫ x, -Laplacian.laplacian u x * v x) = ∫ x, gradientPair u v x := by
  simpa using
    (firstOrder isOpen_univ hu.contDiffOn (fun _ _ => rfl) hv hc (subset_univ _)).symm

theorem source_energy_eq {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) :
    (∫ x, -Laplacian.laplacian u x * u x) = ∫ x, energyDensity u x := by
  rw [source_pair_eq_gradient hu (hu.of_le (by norm_num)) hc]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [gradientPair,energyDensity,pow_two]

/-- Symmetry is for compact actual test fields, not an unproved boundary
integration formula for arbitrary continuous Dirichlet solutions. -/
theorem source_pair_symmetric {u v : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    (∫ x, -Laplacian.laplacian u x * v x) =
      ∫ x, -Laplacian.laplacian v x * u x := by
  rw [source_pair_eq_gradient hu (hv.of_le (by norm_num)) hvc,
    source_pair_eq_gradient hv (hu.of_le (by norm_num)) huc]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [gradientPair,mul_comm]

theorem fderiv_eq_zero_of_density_zero {u : ℂ → ℝ} {x : ℂ}
    (h : energyDensity u x=0) : fderiv ℝ u x=0 := by
  have ha : directional u 1 x=0 := by
    dsimp only [energyDensity] at h
    nlinarith [sq_nonneg (directional u Complex.I x)]
  have hb : directional u Complex.I x=0 := by
    dsimp only [energyDensity] at h
    nlinarith [sq_nonneg (directional u 1 x)]
  ext z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  rw [hz,map_add,map_smul,map_smul]
  change z.re • directional u 1 x + z.im • directional u Complex.I x=0
  rw [ha,hb,smul_zero,smul_zero,add_zero]

/-- Zero integral energy forces the actual compact field itself to vanish. -/
theorem energy_eq_zero_iff {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) : (∫ x, energyDensity u x)=0 ↔ u=0 := by
  constructor
  · intro h
    have hae : energyDensity u =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (energyDensity_nonneg u) (energy_integrable hu hc)).mp h
    have he : energyDensity u=0 := MeasureTheory.Measure.eq_of_ae_eq hae (density_continuous hu) continuous_const
    have hd (x : ℂ) : fderiv ℝ u x=0 :=
      fderiv_eq_zero_of_density_zero (congrFun he x)
    obtain ⟨y,hy⟩ := (ne_univ_iff_exists_notMem _).mp hc.ne_univ
    funext x
    exact (is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num)) hd x y).trans
      (image_eq_zero_of_notMem_tsupport hy)
  · rintro rfl
    simp [energyDensity,directional]

/-- Strict positivity is a theorem for every nonzero compact C² field. -/
theorem energy_pos {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (hn : u≠0) : 0 < ∫ x, energyDensity u x := by
  have hne : (∫ x, energyDensity u x)≠0 := fun h => hn ((energy_eq_zero_iff hu hc).mp h)
  exact lt_of_le_of_ne (integral_nonneg (energyDensity_nonneg u)) hne.symm

theorem source_energy_pos {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (hn : u≠0) : 0 < ∫ x, -Laplacian.laplacian u x*u x := by
  rw [source_energy_eq hu hc]
  exact energy_pos hu hc hn

end PDELibNextR29.CompactEnergy
