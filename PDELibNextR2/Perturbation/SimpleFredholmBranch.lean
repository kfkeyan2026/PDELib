module
public import PDELibNextR2.Perturbation.CrandallRabinowitzBanach
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-! # Bifurcation with a prescribed generator of the nullspace
The original Fredholm condition, a spanning vector, scalar codimension, and the
transverse mixed derivative suffice. Both functional coordinates are constructed. -/
@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.FredholmBifurcation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
variable {T : E →L[ℝ] F}

/-- The bifurcating state has the prescribed derivative. The parameterization
classifies all small zeros, with amplitude computed by a bounded linear functional. -/
theorem simple_branch (hFred : T.IsFredholm) (v : E) (hv : v ≠ 0)
    (hker : T.ker = ℝ ∙ v) (hcodim : Module.finrank ℝ (F ⧸ T.range) = 1)
    (f : ℝ × E → F) (p₀ : ℝ) (u₀ : E)
    (hf : ContDiffAt ℝ 2 f (p₀,u₀)) (hline : ∀ᶠ p in 𝓝 p₀, f (p,u₀) = 0)
    (hT : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ E = T)
    (hcross : mixedDerivative f p₀ u₀ v ∉ T.range) :
    ∃ (ℓ : E →L[ℝ] ℝ) (b : ℝ → ℝ) (u : ℝ → E),
      ℓ v = 1 ∧ b 0 = p₀ ∧ u 0 = u₀ ∧ ContDiffAt ℝ 1 b 0 ∧ ContDiffAt ℝ 1 u 0 ∧
      HasDerivAt u v 0 ∧ (∀ᶠ s in 𝓝[≠] (0:ℝ), u s ≠ u₀ ∧ f (b s,u s) = 0) ∧
      ∀ᶠ q in 𝓝 (p₀,u₀), let s := ℓ (q.2-u₀)
        f q = 0 ↔ q.2 = u₀ ∨ (q.1 = b s ∧ q.2 = u s) := by
  let D := FredholmReduction.splitting hFred
  let e : ℝ ≃L[ℝ] D.decDom.X₀ := (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ v hv).trans
    (ContinuousLinearEquiv.ofEq _ _ (hker.symm.trans D.ker_eq))
  have he : (e 1 : E) = v := by change (1:ℝ) • v = v; exact one_smul ℝ v
  have hdim : Module.finrank ℝ D.decCodom.X₀ = 1 := by
    rw [D.range_eq] at hcodim
    exact (D.decCodom.X₁.quotientEquivOfIsTopCompl _ D.decCodom.isTopCompl).toLinearEquiv.finrank_eq.symm.trans hcodim
  let : FiniteDimensional ℝ D.decCodom.X₀ := D.decCodom.finite_X₀
  let k : D.decCodom.X₀ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  let ℓ : E →L[ℝ] ℝ := e.symm.toContinuousLinearMap ∘L fst ℝ D.decDom.X₀ D.decDom.X₁ ∘L
    (domainEquiv D).symm.toContinuousLinearMap
  have hnorm : ℓ v = 1 := by
    have hpair : domainEquiv D (e 1,0) = v := by simp [domainEquiv_apply,he]
    change e.symm ((domainEquiv D).symm v).1 = 1
    rw [← hpair,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨b,u,hb,hu,hr,hs,ht,hn,hall⟩ := original_bifurcation hFred e k f p₀ u₀ hf hline hT
    (show mixedDerivative f p₀ u₀ (e 1) ∉ T.range by rwa [he])
  exact ⟨ℓ,b,u,hnorm,hb,hu,hr,hs,he ▸ ht,hn,hall⟩

end PDELib.Perturbation.FredholmBifurcation
