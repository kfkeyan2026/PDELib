import PDELibNextR50.Bubble.PhysicalDerivative
import PDELibNextR14.Bubble.ProjectionJointDerivative

/-!
# Inverse-scale bound for the actual Poisson background derivative

Original private PDELib R52 proofs by OpenAI Codex (contributor background_r52).
Uses the accepted original logarithmic projection, actual Perron maximum
principle and the actual Poisson/background identification. No background
estimate is supplied as a hypothesis. The centre is boundary-separated, as
on every original admissible parameter; the constant is independent of that
separation, the domain, scale, centre and load. Preserve inherited PDELib,
Mathlib and DifferentialGeometry source and author/license notices.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology InnerProductSpace
namespace PDELibNextR52.BackgroundDerivativeBound
open PDELibNextR7.MovingProjection (Domain Separated)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR49.GeometryChart (Coordinates)
open PDELibNextR50.PhysicalDerivative (backgroundDerivative)
open PDELibNextR14.ProjectionJointData (variation)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The genuine logarithmic first variation, with physical scale as parameter. -/
theorem variation_scale_bound {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (h : ℝ × ℂ) :
    |variation (δ^2,ξ) (2*δ*h.1,h.2) z| ≤ (6/δ)*‖h‖ := by
  have hn : 0≤‖h‖ := norm_nonneg _
  have hr : 0≤‖z-ξ‖ := norm_nonneg _
  have hd : 0<δ^2+‖z-ξ‖^2 := by positivity
  have hh1 : |h.1|≤‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have hh2 : ‖h.2‖≤‖h‖ := norm_snd_le h
  have hi : |inner ℝ (z-ξ) h.2| ≤ ‖z-ξ‖*‖h‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hh2 hr)
  have hv : |2*δ*h.1-2*inner ℝ (z-ξ) h.2| ≤ (2*δ+2*‖z-ξ‖)*‖h‖ := by
    calc
      _ ≤ |2*δ*h.1|+|2*inner ℝ (z-ξ) h.2| := abs_sub _ _
      _ = 2*δ*|h.1|+2*|inner ℝ (z-ξ) h.2| := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos hδ]
        norm_num
      _ ≤ 2*δ*‖h‖+2*(‖z-ξ‖*‖h‖) := by gcongr
      _ = _ := by ring
  have hrδ : 2*δ*‖z-ξ‖≤δ^2+‖z-ξ‖^2 := by nlinarith [sq_nonneg (δ-‖z-ξ‖)]
  unfold variation PDELibNextR7.MovingProjection.sqDist
  rw [abs_div,abs_mul,abs_of_pos hd]
  rw [show |(2:ℝ)|=2 by norm_num]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hd.le).trans
  apply (div_le_iff₀ hd).mpr
  apply (mul_le_mul_iff_right₀ hδ).mp
  convert mul_le_mul_of_nonneg_right (show δ*(2*(2*δ+2*‖z-ξ‖))≤6*(δ^2+‖z-ξ‖^2) by nlinarith [sq_nonneg ‖z-ξ‖]) hn using 1 <;> field_simp

/-- The actual harmonic variation inherits the same uniform boundary bound. -/
theorem harmonic_variation_bound (D : Domain) {δ : ℝ} (hδ : 0<δ)
    (ξ : ℂ) (h : ℝ × ℂ) (z : closure D.region) :
    |PDELibNextR14.ProjectionJoint.derivative D (δ^2,ξ) (2*δ*h.1,h.2) z|
      ≤ (6/δ)*‖h‖ := by
  have hv : ‖PDELibNextR14.ProjectionJoint.boundaryVariation D (p:=(δ^2,ξ)) (sq_pos_of_pos hδ)
      (2*δ*h.1,h.2)‖ ≤ (6/δ)*‖h‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact variation_scale_bound hδ ξ x h
  have he := (PDELibNextR8.HarmonicLift.norm_extend_le D
    (PDELibNextR14.ProjectionJoint.boundaryVariation D (p:=(δ^2,ξ)) (sq_pos_of_pos hδ)
      (2*δ*h.1,h.2))).trans hv
  have hz := (PDELibNextR14.ProjectionJoint.derivativeMap D (p:=(δ^2,ξ)) (sq_pos_of_pos hδ)
      (2*δ*h.1,h.2)).norm_coe_le_norm z
  rw [PDELibNextR14.ProjectionJoint.derivativeMap_apply] at hz
  exact hz.trans he

/-- Uniform pointwise bound for the actual projected first variation. -/
theorem projected_variation_bound (D : Domain) {δ : ℝ} (hδ : 0<δ)
    (ξ : ℂ) (h : ℝ × ℂ) (z : closure D.region) :
    |PDELibNextR14.ProjectionJointDerivative.projectedDerivative D (p:=(δ^2,ξ)) (sq_pos_of_pos hδ)
      z (2*δ*h.1,h.2)| ≤ (12/δ)*‖h‖ := by
  rw [PDELibNextR14.ProjectionJointDerivative.projectedDerivative_apply]
  calc
    _ ≤ |-(variation (δ^2,ξ) (2*δ*h.1,h.2) z)|+
        |PDELibNextR14.ProjectionJoint.derivative D (δ^2,ξ) (2*δ*h.1,h.2) z| := abs_add_le _ _
    _ ≤ (6/δ)*‖h‖+(6/δ)*‖h‖ := by
      rw [abs_neg]
      exact add_le_add (variation_scale_bound hδ ξ z h) (harmonic_variation_bound D hδ ξ h z)
    _ = _ := by ring

local instance : AddCommGroup Coordinates := (inferInstance : NormedAddCommGroup Coordinates).toAddCommGroup
local instance : Module ℝ Coordinates := (inferInstance : NormedSpace ℝ Coordinates).toModule
local instance : TopologicalSpace Coordinates :=
  (inferInstance : PseudoMetricSpace Coordinates).toUniformSpace.toTopologicalSpace

/-- Physical scale-to-squared-scale chart, retaining both moving-centre coordinates. -/
def squareChart (q : Coordinates) : ℝ × ℂ := (q.1.1^2,q.1.2)

def squareChartDerivative (q : Coordinates) : Coordinates →L[ℝ] (ℝ × ℂ) :=
  ((2*q.1.1) • ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ))).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ))

@[simp] theorem squareChartDerivative_apply (q h : Coordinates) :
    squareChartDerivative q h = (2*q.1.1*h.1.1,h.1.2) := rfl

theorem squareChart_hasFDerivAt (q : Coordinates) :
    HasFDerivAt squareChart (squareChartDerivative q) q := by
  have hg : HasFDerivAt (fun r : Coordinates => r.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ) q := hasFDerivAt_fst
  have hs := hg.fst.pow 2
  convert! hs.prodMk hg.snd using 1
  apply ContinuousLinearMap.ext
  intro h
  apply Prod.ext
  · change 2*q.1.1*h.1.1=(2 • q.1.1^(2-1))*h.1.1
    simp [nsmul_eq_mul]
  · rfl

/-- Local identification with the same original projected bubble. -/
theorem background_eventually_eq (D : Domain) {q : Coordinates} {d : ℝ}
    (hq : 0<q.1.1) (hd : 0<d) (hsep : Separated D d q.1.2)
    (z : closure D.region) :
    (fun r : Coordinates => PDELibNextR45.PhysicalCoefficients.background D r.1 z)
      =ᶠ[𝓝 q] (fun r => PDELibNextR7.MovingProjection.projected D (r.1.1^2) r.1.2 z) := by
  have hp : ∀ᶠ r : Coordinates in 𝓝 q, 0<r.1.1 :=
    (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq)
  filter_upwards [hp,Metric.ball_mem_nhds q (by positivity : 0<d/8)] with r hr hdist
  have hsmall : ‖r.1.2-q.1.2‖≤d/8 := by
    have hn : ‖r.1.2-q.1.2‖≤‖r-q‖ := (norm_snd_le (r-q).1).trans (norm_fst_le (r-q))
    exact hn.trans (by simpa only [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hdist).le)
  have hsepr : Separated D (d/2) r.1.2 := by
    simpa only [add_sub_cancel] using
      PDELibNextR8.HarmonicCenter.separated_shift hd hsep hsmall
  exact PDELibNextR45.PhysicalCoefficients.background_apply D hr
    (by positivity : 0<d/2) hsepr z

/-- The constructed Poisson derivative equals the explicit original projection variation. -/
theorem backgroundDerivative_eq_projected (D : Domain) {q : Coordinates} {d : ℝ}
    (hq : 0<q.1.1) (hd : 0<d) (hsep : Separated D d q.1.2)
    (h : Coordinates) (z : closure D.region) :
    (backgroundDerivative D q h : C(closure D.region,ℝ)) z =
      PDELibNextR14.ProjectionJointDerivative.projectedDerivative D
        (p:=squareChart q) (sq_pos_of_pos hq) z (2*q.1.1*h.1.1,h.1.2) := by
  have hb := ((ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp q
    ((zeroTrace D).subtypeL.hasFDerivAt.comp q
      (PDELibNextR50.PhysicalDerivative.background_hasFDerivAt D hq)))
  have hp := (PDELibNextR14.ProjectionJointDerivative.projected_hasFDerivAt
    (D:=D) (p:=squareChart q) (sq_pos_of_pos hq) hd hsep z).comp q
      (squareChart_hasFDerivAt q)
  have hp' : HasFDerivAt (fun r : Coordinates =>
      PDELibNextR45.PhysicalCoefficients.background D r.1 z)
      ((PDELibNextR14.ProjectionJointDerivative.projectedDerivative D
        (p:=squareChart q) (sq_pos_of_pos hq) z).comp (squareChartDerivative q)) q :=
    hp.congr_of_eventuallyEq (background_eventually_eq D hq hd hsep z)
  exact congrArg (fun f : Coordinates →L[ℝ] ℝ => f h) (hb.unique hp')

/-- Domain- and separation-independent inverse-scale bound for the actual background. -/
theorem backgroundDerivative_bound (D : Domain) {q : Coordinates} {d : ℝ}
    (hq : 0<q.1.1) (hd : 0<d) (hsep : Separated D d q.1.2) (h : Coordinates) :
    ‖backgroundDerivative D q h‖ ≤ (12/q.1.1)*‖h.1‖ := by
  change ‖(backgroundDerivative D q h : C(closure D.region,ℝ))‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  rw [backgroundDerivative_eq_projected D hq hd hsep h z]
  exact projected_variation_bound D hq q.1.2 h.1 z

end PDELibNextR52.BackgroundDerivativeBound
