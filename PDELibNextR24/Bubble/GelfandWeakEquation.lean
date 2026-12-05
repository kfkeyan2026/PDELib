import PDELibNextR24.Bubble.ProjectedNonlinearWeakEquation
import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian

/-!
# Recovering the actual Gelfand weak equation from a projected correction

Original private PDELib R24 proofs by OpenAI Codex /root. Actual local
integration by parts and exponential algebra combine the classical projected
bubble with its nonlinear weak correction. The final specialization uses the
constructed projection and actual residual, not an assumed background PDE.
Three augmentation multipliers and the contained-disk scope remain explicit.
Retain inherited PDELib, Mathlib and DifferentialGeometry credits/private use.
-/
noncomputable section
open Set Metric Real MeasureTheory Filter
open PDELib.External.DifferentialGeometry.Analysis
open scoped ContDiff
namespace PDELibNextR24.GelfandWeakEquation
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR22.SmoothWeakEquation (pairing_integrable)
open PDELibNextR23

/-- The actual total-field Gelfand PDE ΔU+load exp(U)=F, under smooth compact tests. -/
def WeakOn (Ω : Set ℂ) (U : ℂ → ℝ) (load : ℝ) (F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆Ω →
    (∫x : ℂ,U x*Laplacian.laplacian φ x)+
      (∫x : ℂ,load*Real.exp (U x)*φ x)=∫x : ℂ,F x*φ x

/-- Genuine integration by parts combines a classical background with a
continuous nonlinear weak correction; no regularity of the correction is assumed. -/
theorem add_background {Ω : Set ℂ} (ho : IsOpen Ω) {P w B F : ℂ → ℝ} (load : ℝ)
    (hP : ∀x∈Ω,ContDiffAt ℝ 2 P x) (hw : ContinuousOn w Ω)
    (hB : ContinuousOn B Ω) (hF : ContinuousOn F Ω)
    (hΔ : ∀x∈Ω,-Laplacian.laplacian P x=B x)
    (h : ProjectedNonlinearWeakEquation.SmoothWeakOn Ω w (fun x => load*Real.exp (P x))
      (fun x => B x-load*Real.exp (P x)+F x)) :
    WeakOn Ω (fun x => P x+w x) load F := by
  intro φ hφ hc hs
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hPc : ContinuousOn P Ω := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hV : ContinuousOn (fun x => load*Real.exp (P x)) Ω :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hPc)
  have iB := pairing_integrable ho hB hφ.continuous hc hs
  have iV := pairing_integrable ho hV hφ.continuous hc hs
  have iF := pairing_integrable ho hF hφ.continuous hc hs
  have iP := pairing_integrable ho hPc (laplacian_continuous hφ2)
    (hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support) (laplacian_support.trans hs)
  have iw := pairing_integrable ho hw (laplacian_continuous hφ2)
    (hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support) (laplacian_support.trans hs)
  have iN : Integrable (fun x : ℂ => load*Real.exp (P x)*(Real.exp (w x)-1)*φ x) := pairing_integrable ho
    (hV.mul ((Real.continuous_exp.comp_continuousOn hw).sub continuousOn_const)) hφ.continuous hc hs
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    hφ2 hc (fun x hx => hP x (hs hx))
  have E : (∫x : ℂ,P x*Laplacian.laplacian φ x)=-(∫x : ℂ,B x*φ x) := by
    calc
      _ = ∫x : ℂ,φ x*Laplacian.laplacian P x := by
        simpa only [smul_eq_mul,mul_comm] using hp.symm
      _ = ∫x : ℂ,-(B x*φ x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          by_cases hx : φ x=0
          · simp [hx]
          · have H := hΔ x (hs (subset_tsupport _ hx))
            dsimp only
            rw [←H]
            ring
      _ = _ := integral_neg _
  have L : (∫x : ℂ,(P x+w x)*Laplacian.laplacian φ x)=
      (∫x : ℂ,P x*Laplacian.laplacian φ x)+(∫x : ℂ,w x*Laplacian.laplacian φ x) := by
    simp only [add_mul]
    exact integral_add iP iw
  have N : (∫x : ℂ,load*Real.exp (P x+w x)*φ x)=
      (∫x : ℂ,load*Real.exp (P x)*(Real.exp (w x)-1)*φ x)+(∫x : ℂ,load*Real.exp (P x)*φ x) := by
    calc
      _ = ∫x : ℂ,(load*Real.exp (P x)*(Real.exp (w x)-1)*φ x)+(load*Real.exp (P x)*φ x) := by
        congr 1;funext x;rw [Real.exp_add];ring
      _ = _ := integral_add iN iV
  have R : (∫x : ℂ,(B x-load*Real.exp (P x)+F x)*φ x)=
      (∫x : ℂ,B x*φ x)-(∫x : ℂ,load*Real.exp (P x)*φ x)+(∫x : ℂ,F x*φ x) := by
    simp only [add_mul,sub_mul]
    have iBV : Integrable (fun x : ℂ => B x*φ x-load*Real.exp (P x)*φ x) := iB.sub iV
    rw [integral_add iBV iF,integral_sub iB iV]
  have H := h φ hφ hc hs
  change (∫x : ℂ,(P x+w x)*Laplacian.laplacian φ x)+(∫x : ℂ,load*Real.exp (P x+w x)*φ x)=_
  rw [L,N,E]
  rw [R] at H
  linarith

/-- The original residual source recovers the actual total Gelfand PDE.
The source is the computed projection residual, not an arbitrary prescribed load. -/
theorem from_residual_correction {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r)
    {w F : ℂ → ℝ} (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hF : ContinuousOn F (ball ξ (δ*Real.exp T)))
    (h : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
      (fun x => physicalData D (δ^2) ξ (ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball) x+F x)) :
    WeakOn (ball ξ (δ*Real.exp T)) (fun x => projected D (δ^2) ξ x+w x)
      (matchingLoad D (δ^2) ξ) F := by
  apply add_background isOpen_ball (matchingLoad D (δ^2) ξ)
    (fun x hx => projected_smooth (sq_pos_of_pos hδ) hd hsep
      (hball ((closedBall_subset_closedBall hrT) (ball_subset_closedBall hx))))
    (hw.mono ball_subset_closedBall)
    (PDELibNextR18.NonlinearCoefficient.potential_continuous hδ ξ).continuousOn hF
  · intro x hx
    have H := ProjectedCoefficient.potential_difference hδ hd hsep
      (hball ((closedBall_subset_closedBall hrT) (ball_subset_closedBall hx)))
    unfold gelfandResidual ProjectedCoefficient.potential at H
    linarith
  · apply ProjectedNonlinearWeakEquation.smooth_congr (fun _ _ => rfl) ?_ h
    intro x hx
    have hxD := hball ((closedBall_subset_closedBall hrT) (ball_subset_closedBall hx))
    rw [physicalData_inside D (δ^2) ξ _ hxD,ProjectedCoefficient.defect_decode hδ hδ1 hd hr hsep houter hball ⟨x,hxD⟩]
    rfl

end PDELibNextR24.GelfandWeakEquation
