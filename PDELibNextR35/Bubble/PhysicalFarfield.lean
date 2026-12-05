import PDELibNextR35.Bubble.ExteriorWeakEstimate
import PDELibNextR35.Bubble.BlowupDomain
import PDELibNextR35.Bubble.SourceWeightBlowup

/-!
# Original-domain far-field control in the original cubic source weight

Original private PDELib R35 proof by OpenAI Codex /root, 2026.
Uses exactly R7 sourceWeight and the actual moving-centre weak equation.
The outer zero Dirichlet trace and a near-bubble bound give a scale-independent
bound on the entire physical closure. No assumed transport or far-field
estimate enters. Inherited authorship and private research scope are retained.
-/
noncomputable section
open Set
namespace PDELibNextR35.PhysicalFarfield
open PDELibNextR34.WeakRescaling
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR7.MovingProjection (sourceWeight)

theorem global_bound {Ω : Set ℂ} {u F : ℂ → ℝ} {δ R A S : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hδ : 0<δ) (ξ : ℂ)
    (hR : 8≤R) (hA : 0≤A) (hS : 0≤S)
    (hu : Continuous u) (hF : Continuous F)
    (hw : C2WeakOn Ω u (coefficient δ ξ) F)
    (hs : ∀x∈Ω,sourceWeight (δ^2) ξ x*|F x|≤S)
    (hb : ∀x∈frontier Ω,u x=0)
    (hi : ∀x∈closure Ω,‖x-ξ‖≤δ*R→|u x|≤A) :
    ∀x∈closure Ω,|u x|≤2*A+4*S/R := by
  let Γ := (affine δ ξ) ⁻¹' Ω
  have H := ExteriorWeakEstimate.global_bound
    (ho.preimage (affine_continuous δ ξ))
    (BlowupDomain.compact_closure_preimage hδ ξ hc) hR hA hS
    (blowup_continuous hu δ ξ)
    (continuous_const.mul (blowup_continuous hF δ ξ))
    (jacobi_c2WeakOn_blowup hδ ξ hw)
    (fun y hy => by
      have hyr : R<‖y‖ := by simpa only [Set.mem_ofPred_eq,sub_zero] using hy.2
      have hy0 : y≠0 := norm_pos_iff.mp (lt_trans (by linarith : (0:ℝ)<R) hyr)
      exact SourceWeightBlowup.source_tail hδ ξ F hy0 (hs _ hy.1))
    (fun y hy => by
      rw [BlowupDomain.frontier_preimage hδ ξ] at hy
      exact hb _ hy)
    (fun y hy hyr => by
      rw [BlowupDomain.closure_preimage hδ ξ] at hy
      apply hi _ hy
      simpa only [affine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
        using mul_le_mul_of_nonneg_left hyr hδ.le)
  intro x hx
  have hy : δ⁻¹ • (x-ξ)∈closure Γ := by
    rw [show Γ=(affine δ ξ) ⁻¹' Ω from rfl,BlowupDomain.closure_preimage hδ ξ]
    change affine δ ξ (δ⁻¹ • (x-ξ))∈closure Ω
    simpa only [affine_inverse hδ] using hx
  simpa only [blowup,affine_inverse hδ] using H _ hy

end PDELibNextR35.PhysicalFarfield
