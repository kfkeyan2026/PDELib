import PDELibNextR24.Bubble.HarmonicDiagonal
import PDELibNextR24.Bubble.HarmonicMixedRegularity

/-!
# Actual C¹ moving-diagonal regularity of the harmonic Perron correction

Original private PDELib R25 proofs by OpenAI Codex /diagonal_r25.
Uniform local gradient control is supplied by the actual R24 Poisson-derived
bounded gradient map; fixed-field gradient continuity comes from genuine
harmonic spatial C² regularity. This proves continuity of the full moving
diagonal derivative, not merely of its centre or fixed-space parts.
Inherited PDELib, DifferentialGeometry and Mathlib authorship and private
research-use notices remain. No normalized Robin identification is asserted.
-/
noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace PDELibNextR25.HarmonicDiagonalC1
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR23.HarmonicCenterC2
open PDELibNextR24 HarmonicSpatialDerivative HarmonicDiagonal

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- Nearby spatial centres have a common genuine interior radius. -/
theorem moving_closedBall_subset {D : Domain} {ξ η : ℂ} {r : ℝ}
    (hball : closedBall ξ r⊆D.region) (hη : ‖η-ξ‖≤r/2) :
    closedBall η (r/2)⊆D.region := by
  intro x hx
  apply hball
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  calc
    ‖x-ξ‖=‖(x-η)+(η-ξ)‖ := by congr 1; abel
    _≤‖x-η‖+‖η-ξ‖ := norm_add_le _ _
    _≤r := by linarith

/-- The real spatial gradients of two actual centre fields satisfy a uniform
local source estimate, including when the evaluation point moves. -/
theorem spatial_gradient_sub_bound {D : Domain} {ξ η z : ℂ} {d e r : ℝ}
    (hd : 0<d) (hξ : Separated D d ξ) (he : 0<e) (hη : Separated D e η)
    (hr : 0<r) (hball : closedBall z r⊆D.region) :
    ‖fderiv ℝ (regularLift D η) z-fderiv ℝ (regularLift D ξ) z‖≤
      (4/r)*‖regularFunction D η-regularFunction D ξ‖ := by
  rw [←gradient_regularFunction hr hball he hη,
    ←gradient_regularFunction hr hball hd hξ,←map_sub]
  exact (gradient D hr hball).le_of_opNorm_le (norm_gradient_le D hr hball) _

/-- Spatial differentiation evaluated on the moving centre is genuinely
continuous; this uses both the actual spatial and centre regularity. -/
theorem moving_spatialGradient_continuousAt {D : Domain} {ξ : ℂ}
    (hξ : ξ∈D.region) :
    ContinuousAt (fun η => fderiv ℝ (regularLift D η) η) ξ := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp D.isOpen ξ hξ
  let r := s/2
  have hr : 0<r := half_pos hs
  have hclosed : closedBall ξ r⊆D.region :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  have hc : ContinuousAt (regularFunction D) ξ :=
    (regularFunction_contDiffOn_two D).continuousOn.continuousAt (D.isOpen.mem_nhds hξ)
  have hb : Tendsto (fun η => (4/(r/2))*‖regularFunction D η-regularFunction D ξ‖)
      (𝓝 ξ) (𝓝 0) := by
    simpa only [Pi.sub_apply,sub_self,norm_zero,mul_zero] using
      ((hc.sub (continuousAt_const (y := regularFunction D ξ))).norm.const_mul (4/(r/2))).tendsto
  have hdiff : Tendsto (fun η => fderiv ℝ (regularLift D η) η-
      fderiv ℝ (regularLift D ξ) η) (𝓝 ξ) (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [ball_mem_nhds ξ (by positivity : 0<min (d/8) (r/2))] with η hη
    have hdη : η∈ball ξ (d/8) := ball_subset_ball (min_le_left _ _) hη
    have hrη : ‖η-ξ‖≤r/2 :=
      (mem_ball_iff_norm.mp (ball_subset_ball (min_le_right _ _) hη)).le
    exact spatial_gradient_sub_bound hd hsep (half_pos hd)
      (separated_of_mem_ball hd hsep hdη) (half_pos hr)
      (moving_closedBall_subset hclosed hrη)
  have hfixed : ContinuousAt (fun η => fderiv ℝ (regularLift D ξ) η) ξ :=
    ((regularLift_harmonic hd hsep).1 ξ hξ).1.continuousAt_fderiv (by norm_num)
  have H := hdiff.add hfixed
  change Tendsto (fun η => fderiv ℝ (regularLift D η) η) (𝓝 ξ)
    (𝓝 (fderiv ℝ (regularLift D ξ) ξ))
  simpa only [sub_add_cancel,zero_add] using H

/-- Continuity of the genuine moving spatial-gradient term on the whole domain. -/
theorem moving_spatialGradient_continuousOn (D : Domain) :
    ContinuousOn (fun ξ => fderiv ℝ (regularLift D ξ) ξ) D.region :=
  fun _ hξ => (moving_spatialGradient_continuousAt hξ).continuousWithinAt

/-- The actual centre-derivative term evaluated at the moving spatial point. -/
def centerDiagonal (D : Domain) (ξ : D.region) : ℂ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨ξ,subset_closure ξ.property⟩).comp
    (fderiv ℝ (regularFunction D) ξ)

/-- Moving evaluation is continuous jointly with the true centre derivative. -/
theorem centerDiagonal_continuous (D : Domain) : Continuous (centerDiagonal D) := by
  apply continuous_clm_apply.mpr
  intro h
  have H : Continuous (fun ξ : D.region => fderiv ℝ (regularFunction D) ξ h) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (actualFirst_contDiffOn D).continuousOn).clm_apply continuous_const
  have X : Continuous (fun ξ : D.region => (⟨ξ,subset_closure ξ.property⟩ : closure D.region)) :=
    continuous_subtype_val.subtype_mk _
  exact continuous_eval.comp (H.prodMk X)

/-- The actual Fréchet derivative is the sum of the moving centre and space terms. -/
theorem fderiv_diagonal_eq (D : Domain) (ξ : D.region) :
    fderiv ℝ (diagonal D) ξ=centerDiagonal D ξ+fderiv ℝ (regularLift D ξ) ξ := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem ξ.property
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.isOpen ξ ξ.property
  have hclosed : closedBall (ξ:ℂ) (r/2)⊆D.region :=
    (closedBall_subset_ball (by linarith)).trans hball
  rw [(diagonal_hasFDerivAt hd hsep (half_pos hr) hclosed).fderiv]
  unfold diagonalDerivative centerDiagonal
  rw [(regularFunction_hasFDerivAt hd hsep).fderiv]

/-- The full actual diagonal derivative is continuous in operator norm. -/
theorem fderiv_diagonal_continuousOn (D : Domain) :
    ContinuousOn (fderiv ℝ (diagonal D)) D.region := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun ξ : D.region => fderiv ℝ (diagonal D) ξ)
  simp_rw [fderiv_diagonal_eq]
  exact (centerDiagonal_continuous D).add
    (continuousOn_iff_continuous_domRestrict.mp (moving_spatialGradient_continuousOn D))

/-- Genuine C¹ of the original moving-diagonal regular part. -/
theorem diagonal_contDiffOn_one (D : Domain) : ContDiffOn ℝ 1 (diagonal D) D.region := by
  have H : ContDiffOn ℝ ((0:ℕ∞ω)+1) (diagonal D) D.region := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mpr
    exact ⟨diagonal_differentiableOn D,by norm_num,
      contDiffOn_zero.mpr (fderiv_diagonal_continuousOn D)⟩
  exact H

/-- Actual C¹ centre dependence of the original Gelfand matching coefficient. -/
theorem matchingLoad_contDiffOn_one (D : Domain) (a : ℝ) :
    ContDiffOn ℝ 1 (fun ξ => matchingLoad D a ξ) D.region := by
  have H := ((diagonal_contDiffOn_one D).neg.exp).const_smul (8*a)
  exact H

end PDELibNextR25.HarmonicDiagonalC1
