import PDELibNextR28.Bubble.BubbleMomentOperatorParameters
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# L¹ kernels for the original physical moment functionals

Original private PDELib R47 proofs by OpenAI Codex (contributor moment_r47).
The actual scalar volume pairing on the original compact closure constructs a
bounded linear map from L¹ kernels to the dual of the continuous-field space.
The old annular tent moments are identified without changing their kernel or
Gram normalization. No Bochner integral of point-evaluation operators is used,
and no linearity of the off-domain Tietze extension is assumed.
Inherited PDELib and Mathlib authors and notices are retained. Private research
use only. This module does not prove differentiability of the tent kernel.
-/
noncomputable section
open Set MeasureTheory
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR47.MomentKernelDual
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR28.BubbleMomentModes PDELibNextR28.BubbleMomentDomain

abbrev Field (D : Domain) := C(closure D.region, ℝ)
abbrev Kernel (D : Domain) : Type := Lp ℝ 1 (volume.restrict (closure D.region))

local instance fieldNormed (D : Domain) : NormedAddCommGroup (Field D) := inferInstance
local instance fieldSpace (D : Domain) : NormedSpace ℝ (Field D) := inferInstance

/-- Scalar pairing; only values on the physical closure contribute. -/
def pairing (D : Domain) (k : Kernel D) (u : Field D) : ℝ :=
  ∫ x in closure D.region, k x * extend D u x

theorem integrable_pairing (D : Domain) (k : Kernel D) (u : Field D) :
    Integrable (fun x => k x * extend D u x) (volume.restrict (closure D.region)) :=
  (memLp_one_iff_integrable.mp (Lp.memLp k)).mul_bdd
    (extend D u).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (extend_norm_le D u))

theorem pairing_add_field (D : Domain) (k : Kernel D) (u v : Field D) :
    pairing D k (u+v) = pairing D k u + pairing D k v := by
  unfold pairing
  calc
    _ = ∫ x in closure D.region, k x * extend D u x + k x * extend D v x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) isClosed_closure.measurableSet] with x hx
      simp only [extend_apply D (u+v) ⟨x,hx⟩, extend_apply D u ⟨x,hx⟩,
        extend_apply D v ⟨x,hx⟩, ContinuousMap.add_apply, mul_add]
    _ = _ := integral_add (integrable_pairing D k u) (integrable_pairing D k v)

theorem pairing_smul_field (D : Domain) (k : Kernel D) (c : ℝ) (u : Field D) :
    pairing D k (c • u) = c * pairing D k u := by
  unfold pairing
  calc
    _ = ∫ x in closure D.region, c * (k x * extend D u x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) isClosed_closure.measurableSet] with x hx
      simp only [extend_apply D (c • u) ⟨x,hx⟩, extend_apply D u ⟨x,hx⟩,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := integral_const_mul c _

theorem norm_pairing_le (D : Domain) (k : Kernel D) (u : Field D) :
    ‖pairing D k u‖ ≤ ‖k‖ * ‖u‖ := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ ≤ ∫ x in closure D.region, ‖k x‖ * ‖u‖ := by
      apply norm_integral_le_of_norm_le
        ((memLp_one_iff_integrable.mp (Lp.memLp k)).norm.mul_const ‖u‖)
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (extend_norm_le D u x) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- An arbitrary L¹ kernel gives a genuine bounded functional. -/
def functional (D : Domain) (k : Kernel D) : Field D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := pairing D k
      map_add' := pairing_add_field D k
      map_smul' := fun c u => pairing_smul_field D k c u }
    ‖k‖ (norm_pairing_le D k)

@[simp] theorem functional_apply (D : Domain) (k : Kernel D) (u : Field D) :
    functional D k u = pairing D k u := rfl

theorem norm_functional_le (D : Domain) (k : Kernel D) :
    ‖functional D k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_pairing_le D k)

theorem pairing_add_kernel (D : Domain) (k l : Kernel D) (u : Field D) :
    pairing D (k+l) u = pairing D k u + pairing D l u := by
  unfold pairing
  calc
    _ = ∫ x in closure D.region, k x * extend D u x + l x * extend D u x := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add k l] with x hx
      simp only [hx, Pi.add_apply, add_mul]
    _ = _ := integral_add (integrable_pairing D k u) (integrable_pairing D l u)

theorem pairing_smul_kernel (D : Domain) (c : ℝ) (k : Kernel D) (u : Field D) :
    pairing D (c • k) u = c * pairing D k u := by
  unfold pairing
  calc
    _ = ∫ x in closure D.region, c * (k x * extend D u x) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c k] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := integral_const_mul c _

/-- Kernel-to-dual operator, bounded in L¹ rather than the supremum norm. -/
def operator (D : Domain) : Kernel D →L[ℝ] (Field D →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := functional D
      map_add' := fun k l => by ext u; exact pairing_add_kernel D k l u
      map_smul' := fun c k => by ext u; exact pairing_smul_kernel D c k u }
    1 (fun k => by
      change ‖functional D k‖ ≤ 1 * ‖k‖
      simpa only [one_mul] using norm_functional_le D k)

@[simp] theorem operator_apply (D : Domain) (k : Kernel D) (u : Field D) :
    operator D k u = pairing D k u := rfl

theorem norm_operator_le (D : Domain) : ‖operator D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro k
  change ‖functional D k‖ ≤ 1 * ‖k‖
  simpa only [one_mul] using norm_functional_le D k

/-- Uniform over all continuous test fields, including nonsmooth fields. -/
theorem norm_operator_sub_le (D : Domain) (k l : Kernel D) :
    ‖operator D k - operator D l‖ ≤ ‖k-l‖ := by
  rw [← map_sub]
  exact norm_functional_le D (k-l)

/-- A measurable integrable scalar kernel in the fixed physical L¹ space. -/
def ofIntegrable (D : Domain) (k : ℂ → ℝ)
    (hk : Integrable k (volume.restrict (closure D.region))) : Kernel D :=
  hk.toL1 k

theorem operator_ofIntegrable_apply (D : Domain) (k : ℂ → ℝ)
    (hk : Integrable k (volume.restrict (closure D.region))) (u : Field D) :
    operator D (ofIntegrable D k hk) u =
      ∫ x in closure D.region, k x * extend D u x := by
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toL1] with x hx
  rw [ofIntegrable, hx]

theorem operator_ofIntegrable_eq_functional (D : Domain) {k : ℂ → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k)
    (hl : ∀ x, x ∉ closure D.region → k x = 0) :
    operator D (ofIntegrable D k (hk.integrable_of_hasCompactSupport hc).integrableOn) =
      PDELibNextR28.BubbleMomentFunctional.functional D hk hc hl := by
  ext u
  change pairing D _ u = _
  unfold pairing ofIntegrable
  calc
    _ = ∫ x in closure D.region, k x * extend D u x := by
      apply integral_congr_ae
      filter_upwards [((hk.integrable_of_hasCompactSupport hc).integrableOn).coeFn_toL1] with x hx
      rw [hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hl x hx, zero_mul])

/-- The original annular tent times its original Jacobi mode, as an L¹ kernel.
No smoothing or substitution of a different moment is made. -/
def momentKernel (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (i : Fin 3) : Kernel D :=
  ofIntegrable D (weight δ ξ i)
    ((weight_continuous hδ ξ i).integrable_of_hasCompactSupport
      (weight_compact hδ ξ i)).integrableOn

/-- Exact identification with the accepted original normalized physical moment. -/
theorem moment_eq_operator (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (i : Fin 3) :
    moment D hδ ξ hball i = (gram i)⁻¹ • operator D (momentKernel D hδ ξ i) := by
  rw [momentKernel, operator_ofIntegrable_eq_functional D
    (weight_continuous hδ ξ i) (weight_compact hδ ξ i)
    (weight_local D hδ ξ hball i)]
  rfl

/-- Genuine L¹ control of moving original moments, uniform over the unit ball
of continuous test functions, which need not have spatial derivatives. -/
theorem norm_moment_sub_le (D : Domain) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ξ η : ℂ) (hballδ : Metric.closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region)
    (hballε : Metric.closedBall η (2*(ε*Real.exp 1)) ⊆ D.region) (i : Fin 3) :
    ‖moment D hδ ξ hballδ i - moment D hε η hballε i‖ ≤
      (gram i)⁻¹ * ‖momentKernel D hδ ξ i - momentKernel D hε η i‖ := by
  have heq : moment D hδ ξ hballδ i - moment D hε η hballε i =
      (gram i)⁻¹ • operator D (momentKernel D hδ ξ i - momentKernel D hε η i) := by
    rw [moment_eq_operator D hδ ξ hballδ i, moment_eq_operator D hε η hballε i]
    ext u
    change (gram i)⁻¹ * operator D (momentKernel D hδ ξ i) u -
      (gram i)⁻¹ * operator D (momentKernel D hε η i) u =
      (gram i)⁻¹ * operator D (momentKernel D hδ ξ i - momentKernel D hε η i) u
    rw [map_sub]
    change _ = (gram i)⁻¹ * (operator D (momentKernel D hδ ξ i) u -
      operator D (momentKernel D hε η i) u)
    ring
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (gram_pos i).le)]
  exact mul_le_mul_of_nonneg_left (norm_functional_le D _)
    (inv_nonneg.mpr (gram_pos i).le)

/-- L¹ Taylor remainder controls the full operator-norm Taylor remainder.
The candidate remainder kernel need only be integrable, so jump derivatives
on moving tent circles are allowed. Establishing the actual L¹ remainder
as o(‖h‖) remains a separate analytic obligation. -/
theorem norm_moment_remainder_le (D : Domain) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ξ η : ℂ) (hballδ : Metric.closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region)
    (hballε : Metric.closedBall η (2*(ε*Real.exp 1)) ⊆ D.region)
    (i : Fin 3) (r : Kernel D) :
    ‖moment D hδ ξ hballδ i - moment D hε η hballε i -
      (gram i)⁻¹ • operator D r‖ ≤
      (gram i)⁻¹ * ‖momentKernel D hδ ξ i - momentKernel D hε η i - r‖ := by
  have heq : moment D hδ ξ hballδ i - moment D hε η hballε i -
      (gram i)⁻¹ • operator D r =
      (gram i)⁻¹ • operator D (momentKernel D hδ ξ i - momentKernel D hε η i - r) := by
    rw [moment_eq_operator D hδ ξ hballδ i, moment_eq_operator D hε η hballε i]
    ext u
    change (gram i)⁻¹ * operator D (momentKernel D hδ ξ i) u -
      (gram i)⁻¹ * operator D (momentKernel D hε η i) u -
      (gram i)⁻¹ * operator D r u =
      (gram i)⁻¹ * operator D (momentKernel D hδ ξ i - momentKernel D hε η i - r) u
    rw [map_sub, map_sub]
    change _ = (gram i)⁻¹ * ((operator D (momentKernel D hδ ξ i) u -
      operator D (momentKernel D hε η i) u) - operator D r u)
    ring
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (gram_pos i).le)]
  exact mul_le_mul_of_nonneg_left (norm_functional_le D _)
    (inv_nonneg.mpr (gram_pos i).le)

/-- The quotient L¹ distance is exactly the physical kernel-difference integral. -/
theorem norm_momentKernel_sub_eq_integral (D : Domain) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (ξ η : ℂ) (i : Fin 3) :
    ‖momentKernel D hδ ξ i - momentKernel D hε η i‖ =
      ∫ x in closure D.region, ‖weight δ ξ i x - weight ε η i x‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  have hδae : (momentKernel D hδ ξ i : ℂ → ℝ) =ᵐ[volume.restrict (closure D.region)]
      weight δ ξ i :=
    (((weight_continuous hδ ξ i).integrable_of_hasCompactSupport
      (weight_compact hδ ξ i)).integrableOn).coeFn_toL1
  have hεae : (momentKernel D hε η i : ℂ → ℝ) =ᵐ[volume.restrict (closure D.region)]
      weight ε η i :=
    (((weight_continuous hε η i).integrable_of_hasCompactSupport
      (weight_compact hε η i)).integrableOn).coeFn_toL1
  filter_upwards [Lp.coeFn_sub (momentKernel D hδ ξ i) (momentKernel D hε η i),
    hδae, hεae] with x hsub hx hy
  simp only [hsub, Pi.sub_apply, hx, hy]

/-- A scalar area-integral estimate suffices for operator-norm comparison of the
original moving moments; no derivative of the continuous test field is needed. -/
theorem norm_moment_sub_le_integral (D : Domain) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ξ η : ℂ) (hballδ : Metric.closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region)
    (hballε : Metric.closedBall η (2*(ε*Real.exp 1)) ⊆ D.region) (i : Fin 3) :
    ‖moment D hδ ξ hballδ i - moment D hε η hballε i‖ ≤
      (gram i)⁻¹ * ∫ x in closure D.region, ‖weight δ ξ i x - weight ε η i x‖ := by
  rw [← norm_momentKernel_sub_eq_integral D hδ hε ξ η i]
  exact norm_moment_sub_le D hδ hε ξ η hballδ hballε i

end PDELibNextR47.MomentKernelDual
