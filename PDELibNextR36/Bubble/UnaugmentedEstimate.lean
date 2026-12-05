import PDELibNextR36.Bubble.DomainJacobiBridge
import PDELibNextR36.Bubble.UnaugmentedCoercivity
import PDELibNextR36.Bubble.SourceNorm

/-!
# Uniform original-domain cubic-source a priori estimate on the actual three-moment space

Original private PDELib R36 proofs by OpenAI Codex (contributor unaugmented_r36).
The constant and small-scale threshold are derived from the accepted actual PDE
contradiction theorem. The physical closure candidate, its true sup norm, its
actual zero trace and original three moment functionals are retained. This is
an unaugmented estimate: multiplier source terms and surjectivity are not
silently included. Preserve all inherited authors/licenses. Private research.
-/
noncomputable section
open Set MeasureTheory Metric
namespace PDELibNextR36.UnaugmentedEstimate
open PDELibNextR7.MovingProjection (Domain sourceWeight)
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain
open PDELibNextR28.BubbleMomentModes (weight)
open DomainJacobiBridge SourceNorm

/-- The actual continuous closure norm is attained at a genuine physical point. -/
theorem norm_attained (D : Domain) (u : C(closure D.region,ℝ))
    (hne : (closure D.region).Nonempty) :
    ∃x : closure D.region,|u x|=‖u‖ := by
  let : Nonempty (closure D.region) := hne.to_subtype
  obtain ⟨x,_,hx⟩ := (isCompact_univ : IsCompact (univ : Set (closure D.region))).exists_isMaxOn
    Set.univ_nonempty u.continuous.norm.continuousOn
  refine ⟨x,?_⟩
  apply le_antisymm
  · simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
  · apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
    intro y
    simpa only [Set.mem_ofPred_eq,Real.norm_eq_abs] using hx (Set.mem_univ y)

/-- Fixed original domain and fixed positive interior radius give a single
small-scale threshold and a single constant for all moving centres and all
actual zero-moment weak Dirichlet candidates. No target estimate is assumed. -/
theorem uniform_apriori (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃ C δ₀ : ℝ,0<C ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ r⊆D.region →
      ∀ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (f u : C(closure D.region,ℝ)),
      moments D hδ ξ hball u=0 →
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)) f u →
      ‖u‖≤C*sourceNorm D hδ ξ f := by
  obtain ⟨c,δ₀,hc,hδ₀,hgap⟩ :=
    UnaugmentedCoercivity.normalized_source_lower_bound D.isOpen D.compact hr
  refine ⟨1/c,δ₀,by positivity,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hball f u hm hw
  by_cases hnu : ‖u‖=0
  · rw [hnu]
    exact mul_nonneg (by positivity) (sourceNorm_nonneg D hδ ξ f)
  have hnu : 0<‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hnu)
  let a : ℝ := ‖u‖⁻¹
  have ha : 0<a := inv_pos.mpr hnu
  have hane : a*‖u‖=1 := inv_mul_cancel₀ hnu.ne'
  have hstate := zeroField_continuous D hw
  have hne : (closure D.region).Nonempty :=
    ⟨ξ,subset_closure (hinside (mem_ball_self hr))⟩
  obtain ⟨x,hx⟩ := norm_attained D u hne
  have H := hgap δ ξ (fun z=>a*zeroField D u z) (fun z=>a*(-extend D f z))
    (a*sourceNorm D hδ ξ f) hδ hsmall hinside
    (continuous_const.mul hstate) (continuous_const.mul (extend D f).continuous.neg)
    (fun z=>by
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (zeroField_bound D u z) ha.le).trans hane.le)
    (fun z hz=>by rw [zeroField_off D hw hz,mul_zero])
    ⟨x,by rw [abs_mul,abs_of_pos ha,zeroField_on,hx,hane]⟩
    (mul_nonneg ha.le (sourceNorm_nonneg D hδ ξ f))
    (fun z hz=>by
      rw [abs_mul,abs_of_pos ha,abs_neg,extend_apply D f ⟨z,subset_closure hz⟩]
      calc
        sourceWeight (δ^2) ξ z*(a*|f ⟨z,subset_closure hz⟩|)=
            a*(sourceWeight (δ^2) ξ z*|f ⟨z,subset_closure hz⟩|) := by ring
        _ ≤ a*sourceNorm D hδ ξ f :=
          mul_le_mul_of_nonneg_left (weighted_pointwise D hδ ξ f ⟨z,subset_closure hz⟩) ha.le)
    (c2_smul (actual_c2 D hδ ξ hw) a)
    (fun i=>by
      have he : (fun z=>weight δ ξ i z*(a*zeroField D u z))=
          (fun z=>a*(weight δ ξ i z*zeroField D u z)) := by funext z;ring
      rw [he,integral_const_mul,zeroField_moments D hδ ξ hball u hm i,mul_zero])
  have H' : c≤sourceNorm D hδ ξ f/‖u‖ := by simpa only [a,inv_mul_eq_div] using H
  have H'' : c*‖u‖≤sourceNorm D hδ ξ f := (le_div_iff₀ hnu).mp H'
  calc
    ‖u‖ ≤ sourceNorm D hδ ξ f/c := (le_div_iff₀ hc).mpr (by nlinarith)
    _ = (1/c)*sourceNorm D hδ ξ f := by ring

/-- The corresponding actual homogeneous PDE has no nonzero original
three-moment-zero candidate at sufficiently small scales. This is not a
surjectivity assertion for the projected or augmented operator. -/
theorem homogeneous_unique (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃δ₀ : ℝ,0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ r⊆D.region →
      ∀ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (u : C(closure D.region,ℝ)),
      moments D hδ ξ hball u=0 →
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)) 0 u →
      u=0 := by
  obtain ⟨C,δ₀,_,hδ₀,H⟩ := uniform_apriori D hr
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hball u hm hw
  have hn := H δ hδ ξ hsmall hinside hball 0 u hm hw
  simp only [sourceNorm_zero,mul_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg u))

end PDELibNextR36.UnaugmentedEstimate
