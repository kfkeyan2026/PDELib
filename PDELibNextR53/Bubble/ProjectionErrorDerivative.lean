import PDELibNextR14.Bubble.ProjectionJointDerivative

/-!
# Small parameter derivatives of the actual harmonic projection remainder

Original private PDELib R53 proofs by OpenAI Codex (contributor error_r53).
The continuous closed-domain family below is the accepted Perron correction
minus the accepted regular harmonic lift. At positive scale and a separated
centre it is exactly R7.MovingProjection.error, with squared scale a = δ².
R14 and R8 discharge its Banach differentiability. R13 supplies the actual
scale variation, while R7's actual centre Lipschitz estimate bounds its
centre derivative. No differentiability or target estimate is assumed.
Preserve all inherited PDELib, Mathlib and DifferentialGeometry authors and
source/license notices. Personal research only; no external publication.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR53.ProjectionErrorDerivative
open PDELibNextR7.MovingProjection (Domain Separated)
open PDELibNextR8.HarmonicCenter (regularFunction regularFunction_apply
  regularFunction_hasFDerivAt centerDerivative)
open PDELibNextR13 PDELibNextR14

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- The original error, as a total continuous-function-valued squared-scale family. -/
def squaredFamily (D : Domain) (p : ℝ × ℂ) : C(closure D.region,ℝ) :=
  ProjectionJoint.family D p - regularFunction D p.2

theorem squaredFamily_apply (D : Domain) {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (z : closure D.region) :
    squaredFamily D (a,ξ) z = PDELibNextR7.MovingProjection.error D a ξ z := by
  change ProjectionJoint.family D (a,ξ) z - regularFunction D ξ z = _
  rw [ProjectionJoint.family_apply D ha, regularFunction_apply hd hsep,
    ProjectionScaleDerivative.correction_split ha hd hsep z z.property]
  ring

/-- Joint derivative in the full closed-domain supremum norm. -/
theorem squaredFamily_hasFDerivAt (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (ha : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) :
    HasFDerivAt (squaredFamily D)
      (ProjectionJoint.derivativeMap D ha -
        (centerDerivative D hd hsep).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := by
  exact (ProjectionJoint.family_hasFDerivAt D ha).sub
    ((regularFunction_hasFDerivAt hd hsep).comp p
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt)

/-- Physical coordinates: p.1 is the radius δ, not the squared radius. -/
def family (D : Domain) (p : ℝ × ℂ) : C(closure D.region,ℝ) :=
  squaredFamily D (p.1^2,p.2)

theorem family_apply (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) (z : closure D.region) :
    family D p z = PDELibNextR7.MovingProjection.error D (p.1^2) p.2 z :=
  squaredFamily_apply D (sq_pos_of_pos hδ) hd hsep z

/-- Differentiability is proved, rather than supplied as a hypothesis on error. -/
theorem family_differentiableAt (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) :
    DifferentiableAt ℝ (family D) p := by
  exact (squaredFamily_hasFDerivAt D (p := (p.1^2,p.2)) (sq_pos_of_pos hδ) hd hsep).differentiableAt.comp p
    ((differentiableAt_fst.pow 2).prodMk differentiableAt_snd)

theorem family_hasFDerivAt (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) :
    HasFDerivAt (family D) (fderiv ℝ (family D) p) p :=
  (family_differentiableAt D hδ hd hsep).hasFDerivAt

/-- Exact scale derivative, including the chain-rule factor 2δ. -/
theorem family_radius_hasDerivAt (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    HasDerivAt (fun s : ℝ => family D (s,ξ))
      ((2*δ) • ProjectionScale.derivativeFunction D ξ (sq_pos_of_pos hδ)) δ := by
  have hs : HasDerivAt (fun s : ℝ => s^2) (2*δ) δ := by
    simpa using! (hasDerivAt_id δ).pow 2
  have H := ((ProjectionScale.family_hasDerivAt D ξ (sq_pos_of_pos hδ)).sub_const
    (regularFunction D ξ)).scomp δ hs
  exact H

/-- Actual squared-scale harmonic derivative, uniformly over the full closure. -/
theorem scale_function_bound (D : Domain) {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ‖ProjectionScale.derivativeFunction D ξ ha‖ ≤ 2/d^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  rw [ProjectionScale.derivativeFunction_apply, Real.norm_eq_abs]
  have H := ProjectionScaleDerivative.derivative_bounds ha hd hsep z z.property
  rw [abs_of_nonneg H.1]
  exact H.2

/-- The radius coordinate of the actual joint Fréchet derivative is small. -/
theorem radius_derivative_bound (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) :
    ‖fderiv ℝ (family D) p (1,0)‖ ≤ 4*p.1/d^2 := by
  have H := (family_hasFDerivAt D hδ hd hsep).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have E := H.unique (family_radius_hasDerivAt D hδ p.2)
  change fderiv ℝ (family D) p (1,0) = _ at E
  rw [E, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0<2*p.1)]
  calc
    _ ≤ (2*p.1)*(2/d^2) := mul_le_mul_of_nonneg_left
      (scale_function_bound D (sq_pos_of_pos hδ) hd hsep) (by positivity)
    _ = _ := by ring

/-- Centres near ξ retain half the stated geometric boundary separation. -/
theorem separated_near {D : Domain} {d : ℝ} {ξ η : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hsmall : ‖η-ξ‖<d/8) :
    Separated D (d/2) η := by
  simpa only [add_sub_cancel] using
    PDELibNextR8.HarmonicCenter.separated_shift hd hsep hsmall.le

/-- The local Lipschitz estimate concerns the original error, in supremum norm. -/
theorem family_center_lipschitz_near (D : Domain) {δ d : ℝ} {ξ η : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hsmall : ‖η-ξ‖<d/8) :
    ‖family D (δ,η)-family D (δ,ξ)‖ ≤ (32*δ^2/d^3)*‖η-ξ‖ := by
  have hη := separated_near hd hsep hsmall
  have hξ : Separated D (d/2) ξ := fun z hz => (by linarith : d/2≤d).trans (hsep z hz)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  simp only [ContinuousMap.sub_apply]
  rw [family_apply D (p := (δ,η)) hδ (by positivity : 0<d/2) hη z,
    family_apply D (p := (δ,ξ)) hδ (by positivity : 0<d/2) hξ z, Real.norm_eq_abs]
  convert PDELibNextR7.MovingProjection.error_center_lipschitz
    (sq_nonneg δ) (by positivity : 0<d/2) hη hξ z z.property using 1
  ring

/-- Actual centre derivative operator bound; the constant is independent of δ and D. -/
theorem center_derivative_bound (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) :
    ‖(fderiv ℝ (family D) p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)‖ ≤ 32*p.1^2/d^3 := by
  have hi : HasFDerivAt (fun ξ : ℂ => (p.1,ξ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have H := (family_hasFDerivAt D hδ hd hsep).comp p.2 hi
  have H' : HasFDerivAt (fun ξ : ℂ => family D (p.1,ξ))
      ((fderiv ℝ (family D) p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) p.2 := by
    exact H
  apply H'.le_of_lip' (by positivity)
  filter_upwards [Metric.ball_mem_nhds p.2 (by positivity : 0<d/8)] with η hη
  apply family_center_lipschitz_near D hδ hd hsep
  simpa only [Metric.mem_ball, dist_eq_norm] using hη

/-- Full geometric variation estimate for the actual projected remainder.
Both directional estimates are in the supremum norm on the entire closure. -/
theorem derivative_bound (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) (h : ℝ × ℂ) :
    ‖fderiv ℝ (family D) p h‖ ≤
      (4*p.1/d^2)*|h.1|+(32*p.1^2/d^3)*‖h.2‖ := by
  let L := fderiv ℝ (family D) p
  have hsplit : h = h.1 • ((1,0) : ℝ × ℂ) + ((0,h.2) : ℝ × ℂ) := by
    ext <;> simp
  have hc : ‖L (0,h.2)‖ ≤ (32*p.1^2/d^3)*‖h.2‖ := by
    calc
      _ ≤ ‖L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)‖*‖h.2‖ :=
        (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).le_opNorm h.2
      _ ≤ _ := mul_le_mul_of_nonneg_right (center_derivative_bound D hδ hd hsep) (norm_nonneg _)
  calc
    _ = ‖L (h.1 • ((1,0) : ℝ × ℂ)) + L (0,h.2)‖ := by
      change ‖L h‖ = _
      rw [← map_add, ← hsplit]
    _ ≤ ‖L (h.1 • ((1,0) : ℝ × ℂ))‖ + ‖L (0,h.2)‖ := norm_add_le _ _
    _ = |h.1| * ‖L (1,0)‖ + ‖L (0,h.2)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ |h.1| * (4*p.1/d^2)+(32*p.1^2/d^3)*‖h.2‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (radius_derivative_bound D hδ hd hsep) (abs_nonneg _)) hc
    _ = _ := by ring

/-- At every fixed physical point, the same Banach derivative differentiates
the original R7 error itself, not merely a family identified at one parameter. -/
theorem original_error_hasFDerivAt (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) (z : closure D.region) :
    HasFDerivAt (fun q : ℝ × ℂ => PDELibNextR7.MovingProjection.error D (q.1^2) q.2 z)
      ((ContinuousMap.evalCLM ℝ z).comp (fderiv ℝ (family D) p)) p := by
  have H := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp p
    (family_hasFDerivAt D hδ hd hsep)
  apply H.congr_of_eventuallyEq
  have hp : ∀ᶠ q : ℝ × ℂ in 𝓝 p, 0<q.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hδ)
  filter_upwards [hp, Metric.ball_mem_nhds p (by positivity : 0<d/8)] with q hq hdist
  have hsmall : ‖q.2-p.2‖<d/8 := by
    have hn : ‖q.2-p.2‖≤‖q-p‖ := norm_snd_le (q-p)
    exact hn.trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hdist)
  exact (family_apply D hq (by positivity : 0<d/2) (separated_near hd hsep hsmall) z).symm

/-- Uniform pointwise bound on the actual original-error Fréchet derivative. -/
theorem original_error_derivative_bound (D : Domain) {p : ℝ × ℂ} {d : ℝ}
    (hδ : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2) (z : closure D.region)
    (h : ℝ × ℂ) :
    ‖fderiv ℝ (fun q : ℝ × ℂ => PDELibNextR7.MovingProjection.error D (q.1^2) q.2 z) p h‖ ≤
      (4*p.1/d^2)*|h.1|+(32*p.1^2/d^3)*‖h.2‖ := by
  rw [(original_error_hasFDerivAt D hδ hd hsep z).fderiv]
  exact ((fderiv ℝ (family D) p h).norm_coe_le_norm z).trans
    (derivative_bound D hδ hd hsep h)

end PDELibNextR53.ProjectionErrorDerivative
