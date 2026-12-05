module

public import PDELibNextR2.Perturbation.SimpleSpectralBranch
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Full eigenspaces of a bounded isolated simple eigenvalue
The complementary compression stays invertible under small perturbations. Every eigenvector
at the analytic branch eigenvalue is consequently a scalar multiple of its generator. The
orthogonal projection onto this line is analytic in operator norm. 对自伴扰动，该秩一正交投影
与扰动后算子交换。传入算子可取原算子减去原特征值乘恒等算子。 -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace Filter
open scoped Topology ContDiff
namespace PDELib.Perturbation.SimpleSpectralProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Operator-norm formula for the orthogonal projection onto a single line. -/
def line (v : H) : H →L[ℝ] H := (‖v‖ ^ 2)⁻¹ • rankOne ℝ v v

omit [CompleteSpace H] in
theorem line_eq (v : H) : line v = (ℝ ∙ v).starProjection := by
  ext x
  simp only [line,smul_apply,rankOne_apply,smul_smul,Submodule.starProjection_singleton]
  rw [div_eq_inv_mul]
  simp

omit [CompleteSpace H] in
theorem analytic_line {v : H} (hv : v ≠ 0) : AnalyticAt ℝ (line : H → H →L[ℝ] H) v := by
  have hr : ContDiff ℝ ω (fun v : H => rankOne ℝ v v) :=
    (rankOne ℝ : H →L[ℝ] H →L[ℝ] H →L[ℝ] H).contDiff.clm_apply contDiff_id
  exact ((contDiff_norm_sq (𝕜 := ℝ)).contDiffAt.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
    |>.smul hr.contDiffAt).analyticAt

theorem selfAdjoint_line (v : H) : (line v).adjoint = line v := by
  simp [line]

theorem commute_line (A : H →L[ℝ] H) (hA : A.adjoint = A) {l : ℝ} {v : H}
    (hv : A v = l • v) : Commute A (line v) := by
  apply ContinuousLinearMap.ext
  intro x
  have hi := A.adjoint_inner_left x v
  rw [hA,hv,real_inner_smul_left] at hi
  change A (line v x) = line v (A x)
  simp only [line,smul_apply,rankOne_apply,map_smul,hv,←hi,smul_smul]
  congr 1
  ring

/-- Compression onto the orthogonal complement of the *original* kernel. -/
def compression (T A : H →L[ℝ] H) : T.kerᗮ →L[ℝ] T.kerᗮ :=
  T.kerᗮ.orthogonalProjectionOnto ∘L A ∘L T.kerᗮ.subtypeL

private theorem full_eigenspace (T A : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker) (l : ℝ) (w : T.kerᗮ)
    (he : A ((e 1 : H) + w) = l • ((e 1 : H) + w))
    (hinv : (compression T (A - l • (1 : H →L[ℝ] H))).IsInvertible) :
    Module.End.eigenspace A.toLinearMap l = ℝ ∙ ((e 1 : H) + w) := by
  let u : H := (e 1 : H) + w
  have hu : T.ker.orthogonalProjectionOnto u = e 1 := by
    rw [show u = (e 1 : H) + w from rfl,map_add,
      T.ker.orthogonalProjectionOnto_mem_subspace_eq_self,
      T.ker.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property,add_zero]
  apply le_antisymm
  · intro y hy
    have hy' : A y = l • y := Module.End.mem_eigenspace_iff.mp hy
    let c := e.symm (T.ker.orthogonalProjectionOnto y)
    have hc : c • e 1 = T.ker.orthogonalProjectionOnto y := by
      rw [← e.map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]
    have hz : y - c • u ∈ T.kerᗮ := by
      apply T.ker.orthogonalProjectionOnto_eq_zero_iff.mp
      rw [map_sub,map_smul,hu,hc,sub_self]
    let z : T.kerᗮ := ⟨y-c • u,hz⟩
    have hzero : compression T (A - l • (1 : H →L[ℝ] H)) z = 0 := by
      change T.kerᗮ.orthogonalProjectionOnto (A (y-c • u) - l • (y-c • u)) = 0
      have heu : A u = l • u := he
      have heig : A (y-c • u) = l • (y-c • u) := by
        rw [A.map_sub,A.map_smul,hy',heu,smul_sub,smul_comm c l]
      rw [heig,sub_self,map_zero]
    obtain ⟨B,hB⟩ := hinv
    have hz0 : z = 0 := B.injective (by rw [← hB] at hzero; simpa using hzero)
    have hsub : y - c • u = 0 := congrArg Subtype.val hz0
    exact Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp hsub).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr he)

omit [CompleteSpace H] in
private theorem span_generator (T : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker) :
    ℝ ∙ (e 1 : H) = T.ker := by
  apply le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr (e 1).property)
  intro x hx
  let c := e.symm ⟨x,hx⟩
  have he : c • e 1 = ⟨x,hx⟩ := by
    rw [← e.map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val he⟩

omit [CompleteSpace H] in
/-- Conversion from the shifted problem to the original operator and eigenvalue. -/
theorem eigenspace_unshift (A S : H →L[ℝ] H) (a r : ℝ) :
    Module.End.eigenspace ((A - a • (1 : H →L[ℝ] H)) + S).toLinearMap r =
      Module.End.eigenspace (A+S).toLinearMap (a+r) := by
  ext x
  rw [Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff]
  change ((A - a • (1 : H →L[ℝ] H)) + S) x = r • x ↔ (A+S) x = (a+r) • x
  have he : (A+S) x = ((A-a • (1 : H →L[ℝ] H))+S) x + a • x := by
    change A x + S x = A x - a • x + S x + a • x
    abel
  rw [he,add_smul,add_comm (a • x) (r • x),add_left_inj]

omit [CompleteSpace H] in
private theorem projection_congr {U V : Submodule ℝ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) : U.starProjection = V.starProjection := by
  subst V
  rfl

/-- An analytic branch of eigenvalues and orthogonal projections. Every nearby operator has the
stated *entire* eigenspace for its branch eigenvalue. Self-adjoint nearby operators commute with
the projection. Operator perturbations are measured in the full operator norm. -/
theorem analytic_eigenprojection (T : H →L[ℝ] H) (hself : T.adjoint = T)
    (hc : IsClosed (T.range : Set H)) (e : ℝ ≃L[ℝ] T.ker) :
    ∃ (l : (H →L[ℝ] H) → ℝ) (u : (H →L[ℝ] H) → H)
      (Q : (H →L[ℝ] H) → (H →L[ℝ] H)),
      l 0 = 0 ∧ u 0 = (e 1 : H) ∧ AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ Q 0 ∧ Q 0 = T.ker.starProjection ∧
      ∀ᶠ S in 𝓝 (0 : H →L[ℝ] H),
        AnalyticAt ℝ l S ∧ AnalyticAt ℝ u S ∧ AnalyticAt ℝ Q S ∧ u S ≠ 0 ∧ (T+S) (u S) = l S • u S ∧
        Module.End.eigenspace (T+S).toLinearMap (l S) = ℝ ∙ u S ∧
        Q S = (ℝ ∙ u S).starProjection ∧ (Q S).range = Module.End.eigenspace (T+S).toLinearMap (l S) ∧
        Module.finrank ℝ (Q S).range = 1 ∧ (Q S).adjoint = Q S ∧ Q S * Q S = Q S ∧
        (S.adjoint = S → Commute (T+S) (Q S)) := by
  obtain ⟨l,w,hl,hw,hal,haw,hpair,_⟩ := SimpleSpectralChart.analytic_branch T hself hc e
  let u : (H →L[ℝ] H) → H := fun S => (e 1 : H) + w S
  have hu : u 0 = (e 1 : H) := by simp [u,hw]
  let incl : T.kerᗮ →L[ℝ] H := T.kerᗮ.subtypeL
  have hau : AnalyticAt ℝ u 0 := analyticAt_const.add ((incl.analyticAt (w 0)).comp haw)
  have hv : (e 1 : H) ≠ 0 := fun h => one_ne_zero (e.injective (by
    apply Subtype.ext; simpa only [map_zero,Submodule.coe_zero] using h))
  have hu0 : u 0 ≠ 0 := by rw [hu]; exact hv
  have hq : AnalyticAt ℝ (fun S => line (u S)) 0 := (analytic_line hu0).comp hau
  let B : (H →L[ℝ] H) → T.kerᗮ →L[ℝ] T.kerᗮ := fun S => compression T ((T+S)-l S • 1)
  have hb : B 0 = HilbertReduction.complementMap T := by simp [B,hl,compression,HilbertReduction.complementMap]
  have hbcont : ContinuousAt B 0 := by
    have hlcont := hal.continuousAt
    dsimp [B,compression]
    fun_prop
  have hi : (B 0).IsInvertible := by
    rw [hb]
    exact HilbertReduction.complementMap_isInvertible T hself hc
  have hbase : line (u 0) = T.ker.starProjection := by
    rw [line_eq,hu]
    exact projection_congr (span_generator T e)
  refine ⟨l,u,fun S => line (u S),hl,hu,hal,hau,hq,hbase,?_⟩
  filter_upwards [hpair,hbcont.tendsto.eventually hi.eventually_nhds,
    hau.continuousAt.tendsto.eventually_ne hu0,hal.eventually_analyticAt,
    hau.eventually_analyticAt,hq.eventually_analyticAt] with S he hB hn hls hus hQs
  have hspace := full_eigenspace T (T+S) e (l S) (w S) he hB
  have hline := line_eq (u S)
  have hr : (line (u S)).range = ℝ ∙ u S := by rw [hline,Submodule.range_starProjection]
  refine ⟨hls,hus,hQs,hn,he,hspace,hline,hr.trans hspace.symm,?_,selfAdjoint_line _,?_,?_⟩
  · rw [hr,finrank_span_singleton hn]
  · rw [hline]; exact (ℝ ∙ u S).isIdempotentElem_starProjection
  · intro hS
    exact commute_line (T+S) (by rw [map_add,hself,hS]) he

end PDELib.Perturbation.SimpleSpectralProjection
