import PDELibNextR31.Bubble.ExpandedCutoff

/-!
# Physical scaling with an independent dimensionless cutoff radius

Original private PDELib R31 proofs by OpenAI Codex (contributor expanded_cutoff_r31).
The radius ratio R is kept fixed while the actual bubble scale and centre
vary. These identities retain R in the unit profile. The estimates below
are uniform only in δ and ξ; their constants may depend on R. They do not
assert that increasing a fixed-ratio cutoff makes every mode's energy small.
Reuse the proved Mathlib/PDELib differentiation and scaling rules with all
inherited source, authorship and license notices. Private research use only.
-/
noncomputable section
open Set InnerProductSpace
namespace PDELibNextR31.ExpandedCutoffScaling
open ExpandedCutoff
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient)

/-- True radius-ratio cutoff under physical scale and centre change. -/
theorem cutoff_scaling {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ z : ℂ) :
    cutoff hδ hR ξ z = cutoff (by norm_num : (0:ℝ)<1) hR 0 (δ⁻¹ • (z-ξ)) := by
  unfold cutoff
  rw [PDELibNextR29.SmoothBubbleParameters.cutoff_scaling (mul_pos hR hδ),
    PDELibNextR29.SmoothBubbleParameters.cutoff_scaling (mul_pos hR (by norm_num : (0:ℝ)<1))]
  simp only [mul_one,sub_zero,smul_smul,mul_inv_rev]
  congr 2
  ring

theorem basis_scaling {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ z : ℂ) (i : Fin 3) :
    basis hδ hR ξ i z = basis (by norm_num : (0:ℝ)<1) hR 0 i (δ⁻¹ • (z-ξ)) := by
  rw [basis,cutoff_scaling hδ hR,PDELibNextR29.SmoothBubbleParameters.jacobi_scaling hδ]
  rfl

/-- Actual Laplacian scaling is derived from the actual basis identity. -/
theorem source_scaling {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ z : ℂ) (i : Fin 3) :
    source hδ hR ξ i z =
      δ⁻¹^2*source (by norm_num : (0:ℝ)<1) hR 0 i (δ⁻¹ • (z-ξ)) := by
  have hb : basis hδ hR ξ i=PDELibNextR29.SmoothBubbleScaling.rescale δ ξ
      (basis (by norm_num : (0:ℝ)<1) hR 0 i) :=
    funext (fun z => basis_scaling hδ hR ξ z i)
  unfold source
  rw [hb]
  exact PDELibNextR29.SmoothBubbleScaling.source_rescale
    (basis_smooth (by norm_num : (0:ℝ)<1) hR 0 i 2) δ ξ z

/-- The actual Jacobi defect retains the same physical inverse-square scaling. -/
theorem defect_scaling {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ z : ℂ) (i : Fin 3) :
    defect hδ hR ξ i z =
      δ⁻¹^2*defect (by norm_num : (0:ℝ)<1) hR 0 i (δ⁻¹ • (z-ξ)) := by
  unfold defect
  rw [source_scaling hδ hR,basis_scaling hδ hR,
    PDELibNextR30.JacobiDefectModes.coefficient_scaling hδ]
  ring

/-- For each fixed radius ratio, the actual compact defect profile is bounded.
This is not a uniform bound in the independent radius parameter. -/
theorem exists_profile_defect_bound {R : ℝ} (hR : 0<R) (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ z, ‖defect (by norm_num : (0:ℝ)<1) hR 0 i z‖≤C := by
  obtain ⟨C,hC⟩ := (defect_smooth (by norm_num : (0:ℝ)<1) hR 0 i).continuous.bounded_above_of_compact_support
    (defect_compact (by norm_num : (0:ℝ)<1) hR 0 i)
  exact ⟨max C 0,le_max_right _ _,fun z => (hC z).trans (le_max_left _ _)⟩

/-- Uniform in physical scale and moving centre, with the radius ratio fixed. -/
theorem exists_scaled_defect_bound {R : ℝ} (hR : 0<R) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3),
      ‖defect hδ hR ξ i z‖≤C/δ^2 := by
  choose C hC hbound using exists_profile_defect_bound hR
  refine ⟨∑ i : Fin 3,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro δ hδ ξ z i
  rw [defect_scaling hδ hR,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ δ⁻¹^2*C i := mul_le_mul_of_nonneg_left (hbound i _) (sq_nonneg _)
    _ ≤ δ⁻¹^2*∑ j : Fin 3,C j := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (sq_nonneg _)
    _ = (∑ j : Fin 3,C j)/δ^2 := by rw [inv_pow]; ring

end PDELibNextR31.ExpandedCutoffScaling
