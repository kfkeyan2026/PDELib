import PDELibNextR29.Bubble.SmoothBubbleParameterSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform-norm differentiation of compact continuous-function families

Original private PDELib R30 proofs by OpenAI Codex (contributor banach_parameters_r30).
The uniform remainder follows from the genuine scalar mean-value inequality and
continuity in the operator norm. No Banach derivative is supplied as a premise.
Mathlib calculus and continuous-map APIs are reused with their authors' notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter Asymptotics
open scoped Topology
namespace PDELibNextR30.BanachParametersBasic
variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance : NormedAddCommGroup C(K,F) := inferInstance
local instance : NormedSpace ℝ C(K,F) := inferInstance
local instance : NormedAddCommGroup C(K,E→L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ C(K,E→L[ℝ] F) := inferInstance

/-- A continuous field of linear maps acts into the actual uniform-norm space. -/
def fieldOperator (A : C(K,E→L[ℝ] F)) : E→L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun k => A k v, A.continuous.clm_apply continuous_const⟩
      map_add' := by intro v w; ext k; exact (A k).map_add v w
      map_smul' := by intro c v; ext k; exact (A k).map_smul c v }
    ‖A‖ (by
      intro v
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro k
      exact ((A k).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm k) (norm_nonneg v)))

@[simp] theorem fieldOperator_apply (A : C(K,E→L[ℝ] F)) (v : E) (k : K) :
    fieldOperator A v k=A k v := rfl

theorem fieldOperator_norm (A : C(K,E→L[ℝ] F)) : ‖fieldOperator A‖≤‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro k
  exact ((A k).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm k) (norm_nonneg v))

/-- The field-to-operator conversion is bounded linear. -/
def fieldOperatorL : C(K,E→L[ℝ] F) →L[ℝ] (E→L[ℝ] C(K,F)) :=
  LinearMap.mkContinuous
    { toFun := fieldOperator (K:=K) (E:=E) (F:=F)
      map_add' := by intro A B; ext v k; rfl
      map_smul' := by intro c A; ext v k; rfl }
    1 (by intro A; simpa using fieldOperator_norm A)

/-- Pointwise differentiability and norm-continuity of the actual derivative
field imply a genuine uniform-norm Fréchet derivative. -/
theorem hasFDerivAt_of_field (f : E→C(K,F)) (A : E→C(K,E→L[ℝ] F)) (x : E)
    (hder : ∀ᶠ y in 𝓝 x, ∀ k, HasFDerivAt (fun z => f z k) (A y k) y)
    (hcont : ContinuousAt A x) :
    HasFDerivAt f (fieldOperator (A x)) x := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro c hc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hder (hcont (ball_mem_nhds _ hc)))
  filter_upwards [ball_mem_nhds x hε] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro k
  change ‖f y k-f x k-A x k (y-x)‖≤c*‖y-x‖
  apply (convex_ball x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hball hz).1 k |>.hasFDerivWithinAt)
    (fun z hz => ?_) (mem_ball_self hε) hy
  calc
    ‖A z k-A x k‖ ≤ ‖A z-A x‖ := (A z-A x).norm_coe_le_norm k
    _ ≤ c := by
      have hzC : ‖A z-A x‖<c := by simpa only [mem_preimage,mem_ball,dist_eq_norm] using (hball hz).2
      exact hzC.le

/-- Continuous derivative fields give actual C¹ in the uniform norm. -/
theorem contDiffOn_one_of_field (f : E→C(K,F)) (A : E→C(K,E→L[ℝ] F))
    {s : Set E} (hs : IsOpen s)
    (hder : ∀ y∈s, ∀ k, HasFDerivAt (fun z => f z k) (A y k) y)
    (hcont : ContinuousOn A s) : ContDiffOn ℝ 1 f s := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  rw [show (1 : WithTop ℕ∞)=(0:ℕ)+1 by rfl,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y => fieldOperator (A y),⟨s,hs.mem_nhds hx,?_⟩,?_⟩
  · intro y hy
    apply hasFDerivAt_of_field f A y
    · filter_upwards [hs.mem_nhds hy] with z hz
      exact hder z hz
    · exact (hcont y hy).continuousAt (hs.mem_nhds hy)
  · apply contDiffAt_zero.mpr
    exact ⟨s,hs.mem_nhds hx,fieldOperatorL.continuous.comp_continuousOn hcont⟩

end PDELibNextR30.BanachParametersBasic
