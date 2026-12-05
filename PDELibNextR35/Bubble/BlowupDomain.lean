import PDELibNextR34.Bubble.WeakRescaling

/-!
# Actual affine domain geometry for moving-centre blow-up

Original private PDELib R35 proofs by OpenAI Codex /root, 2026.
The affine homeomorphism transports open domains, compact closures, and the
original outer boundary exactly. No boundary decomposition or compactness of
the transformed domain is assumed. Inherited authorship is retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
namespace PDELibNextR35.BlowupDomain
open PDELibNextR34.WeakRescaling

def affineHomeomorph {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : ℂ ≃ₜ ℂ where
  toFun := affine δ ξ
  invFun := fun x => δ⁻¹ • (x-ξ)
  left_inv := inverse_affine hδ ξ
  right_inv := affine_inverse hδ ξ
  continuous_toFun := affine_continuous δ ξ
  continuous_invFun := (continuous_id.sub continuous_const).const_smul δ⁻¹

theorem closure_preimage {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (Ω : Set ℂ) :
    closure ((affine δ ξ) ⁻¹' Ω)=(affine δ ξ) ⁻¹' closure Ω :=
  ((affineHomeomorph hδ ξ).preimage_closure Ω).symm

theorem frontier_preimage {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (Ω : Set ℂ) :
    frontier ((affine δ ξ) ⁻¹' Ω)=(affine δ ξ) ⁻¹' frontier Ω :=
  ((affineHomeomorph hδ ξ).preimage_frontier Ω).symm

theorem compact_closure_preimage {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {Ω : Set ℂ} (hc : IsCompact (closure Ω)) :
    IsCompact (closure ((affine δ ξ) ⁻¹' Ω)) := by
  rw [closure_preimage hδ ξ]
  change IsCompact ((affineHomeomorph hδ ξ) ⁻¹' closure Ω)
  rw [← Homeomorph.image_symm]
  exact hc.image (affineHomeomorph hδ ξ).symm.continuous

end PDELibNextR35.BlowupDomain
