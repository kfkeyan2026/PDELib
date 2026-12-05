import PDELibNextR26.Bubble.GreenRepresentation
import PDELibNextR26.Bubble.DomainPotentialFactorization

/-!
# Actual Poisson solver represented by the actual Green kernel

Original private PDELib R26 proofs by OpenAI Codex /runtime_restore_r26.
For a continuous compactly supported source strictly inside the original
planar domain, the normalized Green source integral equals the already
constructed weak Poisson solution. The logarithmic singularity and regular
part are both genuinely integrable. The harmonic source integral is identified
with the actual Perron boundary correction via its exact trace and the bounded
projection, without assuming a Green representation or applying an unproved
Fubini identity. No kernel symmetry is asserted. Retain all inherited source
and author notices; personal research use only.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR26.GreenPoissonRepresentation
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicLift
open PDELibNextR24.HarmonicSpatialDerivative
open PDELibNextR25.PlanarGreenRobin
open GreenRepresentation PoissonPotentialMaps DomainBoundaryCorrection

/-- Source integration attains the actual potential trace on the original boundary. -/
theorem regularIntegral_trace {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region) :
    boundaryTrace D (regularIntegral D f)=boundaryTrace D (potentialOn D hc hf) := by
  ext z
  change regularIntegral D f ⟨z,frontier_subset_closure z.property⟩=
    PDELib.Elliptic.DiskPoisson.potential f z
  rw [regularIntegral_apply hc hf hs,potential_eq_integral]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hξ : ξ∈tsupport f
  · rw [regularPart_boundary (hs hξ) z.property]
  · simp [image_eq_zero_of_notMem_tsupport hξ]

/-- Identification of the integrated regular part with the actual Perron lift. -/
theorem perron_trace_potential {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region) :
    operator D (boundaryTrace D (potentialOn D hc hf))=regularIntegral D f := by
  rw [← regularIntegral_trace hc hf hs]
  exact regularIntegral_projection hc hf hs

/-- The genuine singular Green integrand is integrable at every closed-domain point. -/
theorem kernel_source_integrable {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) : Integrable (fun ξ => kernel D ξ z*f ξ) := by
  have H := (fundamental_source_integrable hc hf z).sub
    (regular_source_integrable hc hf hs z)
  apply H.congr
  filter_upwards with ξ
  change fundamental ξ z*f ξ-regularPart D ξ z*f ξ=kernel D ξ z*f ξ
  rw [kernel,sub_mul]

theorem kernel_integral_eq {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) :
    (∫ ξ, kernel D ξ z*f ξ)=
      PDELib.Elliptic.DiskPoisson.potential f z-regularIntegral D f z := by
  simp_rw [kernel,sub_mul]
  rw [integral_sub (fundamental_source_integrable hc hf z)
    (regular_source_integrable hc hf hs z),← potential_eq_integral,
    ← regularIntegral_apply hc hf hs]

/-- Integral representation of the actual corrected potential, not a new solver definition. -/
theorem correction_eq_integral {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) :
    correction D (potentialOn D hc hf) z=∫ ξ, kernel D ξ z*f ξ := by
  rw [correction_apply,perron_trace_potential hc hf hs,kernel_integral_eq hc hf hs]
  rfl

/-- The existing mollification/Banach-limit weak solution equals the true Green integral. -/
theorem solution_eq_integral {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) :
    PDELibNextR24.GeneralDomainContinuousPoisson.solution D hc hf z=
      ∫ ξ, kernel D ξ z*f ξ := by
  have E := congrArg (fun F : C(closure D.region,ℝ) => F z)
    (DomainPotentialFactorization.solution_factorization D hc hf)
  exact E.trans (correction_eq_integral hc hf hs z)

/-- The original closed-domain Poisson operator has this representation for genuine
compact interior data. The off-domain source is supplied explicitly and its
support/continuity are checked; no extension or Green identity is assumed. -/
theorem poisson_eq_integral {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) :
    PDELibNextR25.DomainPoissonOperator.poisson D
      ⟨fun x => f x,hf.comp continuous_subtype_val⟩ z=
      ∫ ξ, kernel D ξ z*f ξ := by
  change PDELibNextR25.DomainPoissonData.field D
    ⟨fun x => f x,hf.comp continuous_subtype_val⟩ z=_
  rw [PDELibNextR25.DomainPoissonData.field_eq_of_extension D _ hc hf (fun _ => rfl)]
  exact solution_eq_integral hc hf hs z

end PDELibNextR26.GreenPoissonRepresentation
