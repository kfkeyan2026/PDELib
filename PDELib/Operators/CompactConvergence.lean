module

/-
Extracted for PDELib from MultiPeak/LEMultipeaks/Forward/OriginalSplitCountCompact.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Filter Set Metric
open scoped Topology
namespace PDELib.Operators.CompactConvergence

/-- A uniformly bounded strongly null family is uniformly null on each compact set.
This is the finite-cover argument, with no finite-rank approximation assumption. -/
theorem strong_null_uniform_on_compact
    {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter I} (T : I → E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (hstrong : ∀ x, Tendsto (fun i => T i x) l (𝓝 0))
    {K : Set E} (hK : IsCompact K) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ x ∈ K, ‖T i x‖ < e := by
  let r : ℝ := e / (2 * (C+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨s,_hs,hfinite,hcover⟩ := hK.finite_cover_balls hr
  have hcentres : ∀ᶠ i in l, ∀ y ∈ s, ‖T i y‖ < e/2 :=
    hfinite.eventually_all.mpr fun y _ => by
      simpa only [dist_zero_right] using
        (Metric.tendsto_nhds.mp (hstrong y) (e/2) (by positivity))
  filter_upwards [hbound,hcentres] with i hi hsi
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have hd : ‖x-y‖ < r := by simpa only [mem_ball,dist_eq_norm] using hxy
  have hsmall : C*r < e/2 := by
    dsimp [r]
    have hc : 0 < C+1 := by positivity
    have hcancel : (C+1)*(e/(2*(C+1))) = e/2 := by field_simp
    have hrpos : 0 < e/(2*(C+1)) := by positivity
    nlinarith
  calc
    ‖T i x‖ = ‖T i (x-y)+T i y‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖T i (x-y)‖+‖T i y‖ := norm_add_le _ _
    _ ≤ C*‖x-y‖+‖T i y‖ := add_le_add
      ((T i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) le_rfl
    _ ≤ C*r+‖T i y‖ := add_le_add (mul_le_mul_of_nonneg_left hd.le hC) le_rfl
    _ < e := by linarith [hsi y hy]

/-- Right composition by a genuine compact operator upgrades bounded strong convergence
to operator-norm convergence. It applies to arbitrary filters. -/
theorem strong_null_compact_norm
    {I E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter I} (T : I → F →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (hstrong : ∀ x, Tendsto (fun i => T i x) l (𝓝 0))
    (K : E →L[ℝ] F) (hK : IsCompactOperator K) :
    Tendsto (fun i => (T i).comp K) l (𝓝 0) := by
  obtain ⟨S,hS,hKS⟩ := hK.image_closedBall_subset_compact 1
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [strong_null_uniform_on_compact T hC hbound hstrong hS
    (show 0 < e/2 by positivity)] with i hi
  rw [dist_zero_right]
  have hnorm : ‖(T i).comp K‖ ≤ e/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    exact (hi (K x) (hKS ⟨x,by simp [mem_closedBall,dist_zero_right,hx],rfl⟩)).le
  linarith

/-- The exact localized resolvent identity, followed by the compact strong-to-norm
argument. The factors are actual maps on the common domain; an inverse identity is
used to derive the resolvent formula rather than postulated as its conclusion. -/
theorem localized_inverse_tendsto
    {I D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter I} (J : D →L[ℝ] H) (A : D →L[ℝ] H)
    (An : I → D →L[ℝ] H) (R : H →L[ℝ] D)
    (Rn : I → H →L[ℝ] D) (V : I → H →L[ℝ] H) (P : H →L[ℝ] H)
    (hR : A.comp R = ContinuousLinearMap.id ℝ H)
    (hRn : ∀ i, (Rn i).comp (An i) = ContinuousLinearMap.id ℝ D)
    (hV : ∀ i, A-An i = (V i).comp J)
    {C M : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in l, ‖V i‖ ≤ C)
    (hstrong : ∀ x, Tendsto (fun i => V i x) l (𝓝 0))
    (hcompact : IsCompactOperator (J.comp (R.comp P)))
    (hinv : ∀ᶠ i in l, ‖J.comp (Rn i)‖ ≤ M) :
    Tendsto (fun i => (J.comp (Rn i-R)).comp P) l (𝓝 0) := by
  have hidentity (i : I) : (J.comp (Rn i-R)).comp P =
      (J.comp (Rn i)).comp ((V i).comp (J.comp (R.comp P))) := by
    apply ContinuousLinearMap.ext
    intro x
    have hr := congrArg (fun L : H →L[ℝ] H => L (P x)) hR
    have hn := congrArg (fun L : D →L[ℝ] D => L (R (P x))) (hRn i)
    have hv := congrArg (fun L : D →L[ℝ] H => L (R (P x))) (hV i)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      sub_apply] at hr hn hv ⊢
    rw [← hv,hr,map_sub,map_sub,hn,map_sub]
  have ht := strong_null_compact_norm V hC hbound hstrong
    (J.comp (R.comp P)) hcompact
  have hnorm : Tendsto (fun i => M*‖(V i).comp (J.comp (R.comp P))‖) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht.norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hnorm
  filter_upwards [hinv] with i hi
  rw [hidentity]
  exact ((J.comp (Rn i)).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

end PDELib.Operators.CompactConvergence

