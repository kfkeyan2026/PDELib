import PDELibNextR38.Bubble.DetunedCorrection
import PDELibNextR38.Bubble.DetunedPDE

/-!
# Actual augmented Gelfand fields on the full original planar domain

Original private PDELib R38 proofs by OpenAI Codex (contributor physical_r38).
Adapted from accepted R37 FullDomainGelfand by OpenAI Codex /root.
The actual load now varies as matchingLoad * exp σ in the proved detuning
region |σ|≤Mδ, with constants uniform over the allowed load parameter.
The accepted all-domain inverse and proved geometric nonlinear estimates give
an actual zero-Dirichlet projected bubble plus a globally continuous zero-
extended correction. Its three original moments and actual Q multipliers are
kept explicit. This is nonlinear complement closure, not a reduced zero or
an unaugmented single-bubble branch. Inherited authors/licenses retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR38.DetunedFullDomain
open PDELibNextR7.MovingProjection
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR37.ActualComplementCorrection (field)

/-- Uniform nonlinear whole-domain construction with the original Dirichlet
boundary, all original moments, and three quantitatively controlled actual
multipliers. Every input beyond D, its positive interior margin, and M≥0 specifies
the geometric/parameter region; the actual correction is constructed. -/
theorem exists_total_field (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0≤M) :
    ∃ K δ₀ : ℝ,0<K ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ) (σ : ℝ),
        δ<δ₀ → ball ξ ρ⊆D.region → |σ|≤M*δ →
      ∃ (w : ℂ → ℝ) (c : Fin 3 → ℝ),
        Continuous w ∧ (∀x∉D.region,w x=0) ∧
        (∀j : Fin 3,(∫x,PDELibNextR28.BubbleMomentModes.weight δ ξ j x*w x)=0) ∧
        (∀x : ℂ,|w x|+‖c‖≤K*δ) ∧
        PDELibNextR24.GelfandWeakEquation.WeakOn D.region
          (fun x=>projected D (δ^2) ξ x+w x) (DetunedData.load D δ ξ σ)
          (fun x=>-(∑j,c j*PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
        (∀x∈frontier D.region,projected D (δ^2) ξ x+w x=0) ∧
        0<DetunedData.load D δ ξ σ := by
  obtain ⟨K,δ₀,hK,hδ₀,H⟩ := DetunedCorrection.exists_uniform_correction D hρ hM
  refine ⟨K,δ₀,hK,hδ₀,?_⟩
  intro δ hδ ξ σ hsmall hinside hσ
  obtain ⟨hsep,hball,u,c,_hu,hw,hbound,_unique⟩ := H δ hδ ξ σ hsmall hinside hσ
  let U := field D hδ ξ hball u
  refine ⟨zeroField D U,c,zeroField_continuous D hw,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact zeroField_off D hw hx
  · exact zeroField_moments D hδ ξ hball U u.property
  · intro x
    calc
      |zeroField D U x|+‖c‖ ≤ ‖U‖+‖c‖ := add_le_add (zeroField_bound D U x) le_rfl
      _ = ‖u‖+‖c‖ := rfl
      _ ≤ K*δ := hbound
  · exact DetunedPDE.total_weak D hδ hρ hsep σ U c hw
  · exact DetunedPDE.total_boundary D hδ hρ hsep σ U c hw
  · exact DetunedData.load_pos D hδ ξ σ

end PDELibNextR38.DetunedFullDomain
