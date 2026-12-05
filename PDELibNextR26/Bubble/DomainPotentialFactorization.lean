import PDELibNextR26.Bubble.DomainBoundaryCorrection
import PDELibNextR26.Bubble.DomainUniformExtension
import PDELibNextR26.Bubble.PoissonPotentialMaps

/-!
# Identification of the actual continuous-source Poisson solver

Original private PDELib R26 proofs by OpenAI Codex /root. We compare the
actual R24 smooth-source approximants and their Banach limit with the
logarithmic potential followed by the proved Perron boundary correction.
Compact support and uniform convergence of the genuine source mollifications
give convergence of the actual potentials; uniqueness of limits identifies
the two constructions. No integral representation or PDE inverse is assumed.
Preserve all inherited authorship and notices; personal research use only.
-/
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace PDELibNextR26.DomainPotentialFactorization
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakApproximation
open PDELibNextR24.GeneralDomainContinuousPoisson
open PDELibNextR25.DomainPoissonOperator
open DomainBoundaryCorrection PoissonPotentialMaps

theorem approximant_factorization (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (n : ℕ) :
    restriction D (approximant D hc hf n)=
      correction D (potentialOn D (smooth_compact hc n) (smooth_contDiff hf n).continuous) := by
  ext z
  change approximant D hc hf n z=_
  rw [approximant_on D hc hf n z.property]
  exact (correction_eq_solution D (smooth f n)
    (PoissonPotentialBounds.potential_continuous (smooth_compact hc n)
      (smooth_contDiff hf n).continuous)
    (potentialOn D (smooth_compact hc n) (smooth_contDiff hf n).continuous)
    (fun _ => rfl) z).symm

theorem solution_factorization (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    restriction D (solution D hc hf)=correction D (potentialOn D hc hf) := by
  obtain ⟨K,hK,_,hs,hsn⟩ := eventually_support hc isOpen_univ (subset_univ _)
  have hp := potentialOn_tendsto D hc hf (fun n => smooth_compact hc n)
    (fun n => (smooth_contDiff hf n).continuous) hK hs hsn (smooth_uniform hf hc)
  have hcorrect := ((correction D).continuous.tendsto _).comp hp
  have hactual := ((restriction D).continuous.tendsto _).comp (solution_tendsto D hc hf)
  apply tendsto_nhds_unique hactual
  exact hcorrect.congr' (Eventually.of_forall fun n => (approximant_factorization D hc hf n).symm)

theorem poisson_factorization (D : Domain) (f : C(closure D.region,ℝ)) :
    poisson D f=correction D
      (potentialOn D (DomainUniformExtension.extend_compact D f)
        (DomainUniformExtension.extend D f).continuous) := by
  change restriction D (PDELibNextR25.DomainPoissonData.field D f)=_
  rw [DomainUniformExtension.poisson_choice_independent]
  exact solution_factorization D _ _

end PDELibNextR26.DomainPotentialFactorization
