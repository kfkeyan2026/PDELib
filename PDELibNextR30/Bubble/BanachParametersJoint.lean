import PDELibNextR30.Bubble.BanachParametersBasic

/-!
# Compact uniform-norm C¹ regularity from actual joint C¹ regularity

Original private PDELib R30 proofs by OpenAI Codex (contributor banach_parameters_r30).
The derivative field is constructed from the actual joint Fréchet derivative.
Compact continuous-map currying gives its operator-norm continuity, and the
proved uniform remainder lemma supplies the Banach derivative. No target
Banach regularity is assumed. Mathlib authors and source notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR30.BanachParametersJoint
open BanachParametersBasic
variable {K E X F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance : NormedAddCommGroup C(K,F) := inferInstance
local instance : NormedSpace ℝ C(K,F) := inferInstance
local instance : NormedAddCommGroup C(K,E→L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ C(K,E→L[ℝ] F) := inferInstance

/-- Restriction of a genuine jointly C¹ family to a compact space is C¹ in
its uniform Banach norm, with no assumed uniform derivative estimate. -/
theorem contDiffOn_one_of_joint (f : E→C(K,F)) (H : E×X→F) (j : K→X)
    (hj : Continuous j) (heq : ∀ p k, f p k=H (p,j k))
    {s : Set E} (hs : IsOpen s) (hH : ContDiffOn ℝ 1 H (s×ˢuniv)) :
    ContDiffOn ℝ 1 f s := by
  classical
  let P : E×K→E→L[ℝ] F := fun q =>
    (fderiv ℝ H (q.1,j q.2)).comp (ContinuousLinearMap.inl ℝ E X)
  have hP : ContinuousOn P (s×ˢuniv) := by
    apply ContinuousOn.clm_comp _ continuousOn_const
    exact (hH.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) (by norm_num)).comp
      (continuous_fst.prodMk (hj.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1,mem_univ _⟩)
  have hPk (p : E) (hp : p∈s) : Continuous (fun k => P (p,k)) :=
    hP.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hp,mem_univ _⟩)
  let A : E→C(K,E→L[ℝ] F) := fun p => if hp : p∈s then ⟨fun k => P (p,k),hPk p hp⟩ else 0
  have hA (p : E) (hp : p∈s) (k : K) : A p k=P (p,k) := by simp [A,hp]
  have hAc : ContinuousOn A s := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    exact hP.congr (fun q hq => hA q.1 hq.1 q.2)
  apply contDiffOn_one_of_field f A hs _ hAc
  intro p hp k
  rw [hA p hp k]
  have hHd : HasFDerivAt H (fderiv ℝ H (p,j k)) (p,j k) :=
    ((hH (p,j k) ⟨hp,mem_univ _⟩).contDiffAt
      ((hs.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by norm_num) |>.hasFDerivAt
  convert hHd.comp p (hasFDerivAt_prodMk_left (𝕜:=ℝ) p (j k)) using 1
  exact funext (fun p => heq p k)

/-- Evaluation of the genuine uniform-norm derivative agrees with the joint
partial derivative. -/
theorem fderiv_apply_of_joint (f : E→C(K,F)) (H : E×X→F) (j : K→X)
    (hj : Continuous j) (heq : ∀ p k, f p k=H (p,j k))
    {s : Set E} (hs : IsOpen s) (hH : ContDiffOn ℝ 1 H (s×ˢuniv))
    {p : E} (hp : p∈s) (v : E) (k : K) :
    fderiv ℝ f p v k=fderiv ℝ H (p,j k) (v,0) := by
  have hf := ((contDiffOn_one_of_joint f H j hj heq hs hH p hp).contDiffAt
    (hs.mem_nhds hp)).differentiableAt (by norm_num)
  have heval := (ContinuousMap.evalCLM ℝ k).hasFDerivAt.comp p hf.hasFDerivAt
  have hHd := ((hH (p,j k) ⟨hp,mem_univ _⟩).contDiffAt
    ((hs.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by norm_num)
  have hpartial := hHd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜:=ℝ) p (j k))
  have heqfun : (fun p => f p k)=(fun p => H (p,j k)) := funext (fun p => heq p k)
  simp only [Function.comp_def] at hpartial
  rw [← heqfun] at hpartial
  have hh := congrArg (fun L : E→L[ℝ] F => L v) (heval.unique hpartial)
  simpa using hh

end PDELibNextR30.BanachParametersJoint
