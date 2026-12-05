import PDELibNextR29.Bubble.CompactEnergy

/-!
# Exact physical cutoff energy for an actual Jacobi field

Original private PDELib R30 proofs by OpenAI Codex (contributor physical_energy_r30).
This derives the cutoff energy identity from actual Frechet differentiation
and the inherited compact-test integration by parts. The equation hypothesis
in this reusable lemma will be discharged for all three actual Liouville modes
in EnergyLocalization. No positivity/coercivity assumption is introduced.
Mathlib and inherited PDELib/DifferentialGeometry author/license notices apply.
Personal research use only; no external publication or transmission.
-/
noncomputable section
set_option maxHeartbeats 200000
open Set MeasureTheory InnerProductSpace
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR30.EnergyLocalizationBasic
open PDELibNextR28.EnergyLocal

/-- Product rule for the actual directional derivative used in the energy. -/
theorem directional_mul {u η : ℂ → ℝ} {x : ℂ}
    (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) (v : ℂ) :
    directional (fun y => η y*u y) v x=
      η x*directional u v x+u x*directional η v x := by
  have h := hη.hasFDerivAt.mul hu.hasFDerivAt
  change HasFDerivAt (fun y => η y*u y) _ x at h
  rw [directional,h.fderiv]
  simp [directional]

/-- Exact pointwise cutoff decomposition, retaining the cross term. -/
theorem density_mul {u η : ℂ → ℝ} {x : ℂ}
    (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) :
    energyDensity (fun y => η y*u y) x=
      (η x)^2*energyDensity u x+2*(η x*u x*gradientPair u η x)+
        (u x)^2*energyDensity η x := by
  simp only [energyDensity,directional_mul hu hη,gradientPair]
  ring

/-- An exact identity for the true localized field and the true PDE source. -/
theorem cutoff_energy {u f η : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, -Laplacian.laplacian u x=f x)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    (∫ x, energyDensity (fun y => η y*u y) x)-
      (∫ x, f x*((η x)^2*u x))=
        ∫ x, (u x)^2*energyDensity η x := by
  have hi := cutoffIdentity isOpen_univ hu.contDiffOn (fun x _ => heq x)
    hη hc (subset_univ _)
  simp only [Measure.restrict_univ] at hi
  have hA := energy_integrable isOpen_univ hu.contDiffOn hη hc (subset_univ _)
  have hC := cutoffGradient_integrable isOpen_univ hu.contDiffOn hη hc (subset_univ _)
  have hB := cutoffError_integrable isOpen_univ hu.contDiffOn hη hc (subset_univ _)
  have hC2 := hC.const_mul (2:ℝ)
  have hAC := hA.add hC2
  have hd : (∫ x, energyDensity (fun y => η y*u y) x)=
      (∫ x, (η x)^2*energyDensity u x)+
        2*(∫ x, η x*u x*gradientPair u η x)+(∫ x, (u x)^2*energyDensity η x) := by
    calc
      _ = ∫ x, (η x)^2*energyDensity u x+2*(η x*u x*gradientPair u η x)+
          (u x)^2*energyDensity η x := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact density_mul (hu.differentiable (by norm_num) x) (hη.differentiable one_ne_zero x)
      _ = _ := by
        have hsum1 := integral_add hAC hB
        have hsum2 := integral_add hA hC2
        simp only [Pi.add_apply] at hsum1 hsum2
        rw [hsum1,hsum2,integral_const_mul]
  linarith

/-- The physical Jacobi cutoff energy is exactly a nonnegative cutoff error. -/
theorem jacobi_cutoff_energy {u V η : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, -Laplacian.laplacian u x=V x*u x)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    (∫ x, energyDensity (fun y => η y*u y) x)-
      (∫ x, V x*(η x*u x)^2)=
        ∫ x, (u x)^2*energyDensity η x := by
  have hi := cutoff_energy hu heq hη hc
  convert hi using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end PDELibNextR30.EnergyLocalizationBasic
