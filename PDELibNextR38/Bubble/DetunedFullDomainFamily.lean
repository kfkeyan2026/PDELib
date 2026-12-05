import PDELibNextR38.Bubble.DetunedCorrectionFamily
import PDELibNextR38.Bubble.DetunedPDE

/-!
# Load-Lipschitz actual augmented Dirichlet fields on the original domain

Original private PDELib R38 proofs by OpenAI Codex /root.
The same constructed family gives the full-domain weak PDE and the parameter
comparison, including all original moments and multipliers. Zero extension is
used only for genuine original-domain zero-trace states. This is Lipschitz in
the logarithmic load at fixed scale and centre, not joint parameter C1 and not
vanishing of the reduced coefficients. Inherited authors/licenses retained.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR38.DetunedFullDomainFamily
open PDELibNextR7.MovingProjection
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR37.ActualComplementCorrection (field)

theorem zeroField_difference_bound (D : Domain) (u v : C(closure D.region,ℝ)) (x : ℂ) :
    |zeroField D u x-zeroField D v x|≤‖u-v‖ := by
  by_cases hx : x∈closure D.region
  · simpa only [zeroField_on D u ⟨x,hx⟩,zeroField_on D v ⟨x,hx⟩,
      ContinuousMap.sub_apply,Real.norm_eq_abs] using (u-v).norm_coe_le_norm ⟨x,hx⟩
  · simp only [zeroField,PDELibNextR25.GeneralDomainWeakIdentification.zeroExtension,
      indicator_of_notMem hx,sub_self,abs_zero]
    exact norm_nonneg _

/-- One actual family simultaneously has the full-domain weak PDE, original
Dirichlet trace and three moments, smallness, and load-Lipschitz comparison.
No inverse, estimate, solution, or parameter regularity is a final hypothesis. -/
theorem exists_total_family (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0≤M) :
    ∃ K L δ₀ : ℝ,0<K ∧ 0<L ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (w : {σ : ℝ // |σ|≤M*δ} → ℂ → ℝ)
        (c : {σ : ℝ // |σ|≤M*δ} → Fin 3 → ℝ),
        (∀ σ, Continuous (w σ) ∧ (∀x∉D.region,w σ x=0) ∧
          (∀j : Fin 3,(∫x,PDELibNextR28.BubbleMomentModes.weight δ ξ j x*w σ x)=0) ∧
          (∀x : ℂ,|w σ x|+‖c σ‖≤K*δ) ∧
          PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x=>projected D (δ^2) ξ x+w σ x) (DetunedData.load D δ ξ σ.val)
            (fun x=>-(∑j,c σ j*PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
          (∀x∈frontier D.region,projected D (δ^2) ξ x+w σ x=0) ∧
          0<DetunedData.load D δ ξ σ.val) ∧
        ∀ σ τ (x : ℂ),|w σ x-w τ x|+‖c σ-c τ‖≤L*|σ.val-τ.val| := by
  obtain ⟨K,L,δ₀,hK,hL,hδ₀,H⟩ := DetunedCorrectionFamily.exists_uniform_family D hρ hM
  refine ⟨K,L,δ₀,hK,hL,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep,hball,u,c,hu,hlip⟩ := H δ hδ ξ hsmall hinside
  let U := fun σ=>field D hδ ξ hball (u σ)
  refine ⟨fun σ=>zeroField D (U σ),c,?_,?_⟩
  · intro σ
    have hw := (hu σ).2.1
    refine ⟨zeroField_continuous D hw,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      exact zeroField_off D hw hx
    · exact zeroField_moments D hδ ξ hball (U σ) (u σ).property
    · intro x
      exact (add_le_add (zeroField_bound D (U σ) x) le_rfl).trans (hu σ).2.2.1
    · exact DetunedPDE.total_weak D hδ hρ hsep σ.val (U σ) (c σ) hw
    · exact DetunedPDE.total_boundary D hδ hρ hsep σ.val (U σ) (c σ) hw
    · exact DetunedData.load_pos D hδ ξ σ.val
  · intro σ τ x
    exact (add_le_add (zeroField_difference_bound D (U σ) (U τ) x) le_rfl).trans (hlip σ τ)

end PDELibNextR38.DetunedFullDomainFamily
