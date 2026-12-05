import PDELibNextR14.Bubble.PeriodicCutoff
import PDELibNextR14.Bubble.PeriodicPairing

/-!
# Exact cancellation of both angular cutoff errors

Original private PDELib R14 proofs by OpenAI Codex, 2026. The explicit smooth
partition and the real-line integral folding theorem are combined here. Each
error pairing is independently integrable and its integral is proved zero for
an actual continuous periodic factor. Preserve inherited authorship and private
research-use scope. This module alone is not a Cartesian PDE inverse.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR14.PeriodicCancellation
open PDELibNextR14.PeriodicCutoff

private theorem fold_pi {w F : ℝ → ℝ} {c : ℝ} (hw : Continuous w)
    (hF : Continuous F) (hs : tsupport w ⊆ Icc (-Real.pi) (3*Real.pi))
    (hp : Function.Periodic F (2*Real.pi))
    (he : ∀θ∈Icc (-Real.pi) Real.pi, w θ+w (θ+2*Real.pi)=c) :
    (∫ θ : ℝ, w θ*F θ)=c*(∫ θ in Ioo (-Real.pi) Real.pi, F θ) := by
  have A : -Real.pi+2*Real.pi=Real.pi := by ring
  have B : -Real.pi+2*(2*Real.pi)=3*Real.pi := by ring
  have H := PeriodicPairing.fold (a := -Real.pi) (L := 2*Real.pi) (c := c)
    (by positivity) hw hF (by rwa [B]) hp (by rwa [A])
  simpa only [A] using H

theorem cutoff_integrable {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun θ => cutoff θ*F θ) :=
  PeriodicPairing.weighted_integrable cutoff_contDiff.continuous hF cutoff_support

theorem first_integrable {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun θ => deriv cutoff θ*F θ) :=
  PeriodicPairing.weighted_integrable cutoff_first_continuous hF cutoff_first_support

theorem second_integrable {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun θ => deriv (deriv cutoff) θ*F θ) :=
  PeriodicPairing.weighted_integrable cutoff_second_continuous hF cutoff_second_support

/-- The actual compact cutoff retains one complete angular period. -/
theorem cutoff_integral {F : ℝ → ℝ} (hF : Continuous F)
    (hp : Function.Periodic F (2*Real.pi)) :
    (∫ θ : ℝ, cutoff θ*F θ)=(∫ θ in Ioo (-Real.pi) Real.pi, F θ) := by
  simpa only [one_mul] using fold_pi cutoff_contDiff.continuous hF cutoff_support hp
    (fun _ hθ => cutoff_partition hθ)

/-- The genuine first cutoff-error pairing has integral zero. -/
theorem first_integral {F : ℝ → ℝ} (hF : Continuous F)
    (hp : Function.Periodic F (2*Real.pi)) :
    (∫ θ : ℝ, deriv cutoff θ*F θ)=0 := by
  simpa only [zero_mul] using fold_pi cutoff_first_continuous hF cutoff_first_support hp
    (fun _ hθ => cutoff_first_partition_closed hθ)

/-- The genuine second cutoff-error pairing has integral zero. -/
theorem second_integral {F : ℝ → ℝ} (hF : Continuous F)
    (hp : Function.Periodic F (2*Real.pi)) :
    (∫ θ : ℝ, deriv (deriv cutoff) θ*F θ)=0 := by
  simpa only [zero_mul] using fold_pi cutoff_second_continuous hF cutoff_second_support hp
    (fun _ hθ => cutoff_second_partition_closed hθ)

end PDELibNextR14.PeriodicCancellation
