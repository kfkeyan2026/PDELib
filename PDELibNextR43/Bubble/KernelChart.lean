import PDELibNextR28.Bubble.MomentJacobi
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Explicit charts between nearby physical moment kernels

Original private PDELib R43 proofs by OpenAI Codex (contributor kernel_chart_r43).
This generic module constructs a genuine continuous linear equivalence between
kernels of nearby moment maps from a proved reference right inverse. The finite
block is inverted by Mathlib's convergent Neumann series, not by assuming the
wanted kernel equivalence. The actual domain moments are instantiated elsewhere.
Mathlib contributors and all inherited PDELib sources/authors remain credited.
Personal research only; no publication or external transmission.
-/
noncomputable section
namespace PDELibNextR43.KernelChart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (M N : E →L[ℝ] F) (e : F →L[ℝ] E)
  (he : Function.RightInverse e M) (A : F ≃L[ℝ] F)
  (hA : ∀ z : F, A z = N (e z))

include hA in
/-- The corrected section is a right inverse for the new moment map. -/
theorem corrected_rightInverse :
    Function.RightInverse (e.comp A.symm.toContinuousLinearMap) N := by
  intro z
  change N (e (A.symm z))=z
  rw [←hA]
  exact A.apply_symm_apply z

/-- Subtract the reference section corrected by the actual finite block. -/
def forward : M.ker →L[ℝ] N.ker :=
  (N.projKerOfRightInverse (e.comp A.symm.toContinuousLinearMap)
    (corrected_rightInverse N e A hA)).comp M.ker.subtypeL

/-- The inverse chart uses the original reference moment projection. -/
def backward : N.ker →L[ℝ] M.ker :=
  (M.projKerOfRightInverse e he).comp N.ker.subtypeL

@[simp] theorem forward_val (x : M.ker) :
    (forward M N e A hA x : E) = (x:E)-e (A.symm (N x)) := rfl

@[simp] theorem backward_val (y : N.ker) :
    (backward M N e he y : E) = (y:E)-e (M y) := rfl

theorem backward_forward (x : M.ker) :
    backward M N e he (forward M N e A hA x)=x := by
  apply Subtype.ext
  change (x:E)-e (A.symm (N x))-e (M ((x:E)-e (A.symm (N x))))=(x:E)
  have hx : M (x:E)=0 := x.property
  rw [map_sub,hx,he (A.symm (N x))]
  simp

theorem forward_backward (y : N.ker) :
    forward M N e A hA (backward M N e he y)=y := by
  apply Subtype.ext
  change (y:E)-e (M y)-e (A.symm (N ((y:E)-e (M y))))=(y:E)
  have hy : N (y:E)=0 := y.property
  rw [map_sub,hy,zero_sub,←hA]
  simp

/-- Explicit equivalence; no equivalence of the moving kernels is an input. -/
def chart : M.ker ≃L[ℝ] N.ker :=
  ContinuousLinearEquiv.equivOfInverse (forward M N e A hA) (backward M N e he)
    (backward_forward M N e he A hA) (forward_backward M N e he A hA)

@[simp] theorem chart_val (x : M.ker) :
    (chart M N e he A hA x : E) = (x:E)-e (A.symm (N x)) := rfl

@[simp] theorem chart_symm_val (y : N.ker) :
    ((chart M N e he A hA).symm y : E) = (y:E)-e (M y) := rfl

/-- The transport defect is driven by the difference of the actual moments. -/
theorem chart_defect_bound (x : M.ker) :
    ‖(chart M N e he A hA x : E)-(x:E)‖ ≤
      ‖e‖*‖A.symm.toContinuousLinearMap‖*‖N-M‖*‖x‖ := by
  have hx : M (x:E)=0 := x.property
  have hNx : N (x:E)=(N-M) (x:E) := by simp [hx]
  rw [chart_val,sub_sub_cancel_left,norm_neg]
  calc
    ‖e (A.symm (N x))‖ ≤ ‖e‖*‖A.symm (N x)‖ := e.le_opNorm _
    _ ≤ ‖e‖*(‖A.symm.toContinuousLinearMap‖*‖N x‖) :=
      mul_le_mul_of_nonneg_left (A.symm.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖e‖*(‖A.symm.toContinuousLinearMap‖*(‖N-M‖*‖x‖)) := by
      rw [hNx]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((N-M).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The inverse chart also approaches the identity as the moments approach. -/
theorem chart_symm_defect_bound (y : N.ker) :
    ‖((chart M N e he A hA).symm y : E)-(y:E)‖ ≤
      ‖e‖*‖M-N‖*‖y‖ := by
  have hy : N (y:E)=0 := y.property
  have hMy : M (y:E)=(M-N) (y:E) := by simp [hy]
  rw [chart_symm_val,sub_sub_cancel_left,norm_neg]
  calc
    ‖e (M y)‖ ≤ ‖e‖*‖M y‖ := e.le_opNorm _
    _ ≤ ‖e‖*(‖M-N‖*‖y‖) := by
      rw [hMy]
      exact mul_le_mul_of_nonneg_left ((M-N).le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- Quantitative norm bound for the actual forward chart. -/
theorem chart_norm_bound (x : M.ker) :
    ‖chart M N e he A hA x‖ ≤
      (1+‖e‖*‖A.symm.toContinuousLinearMap‖*‖N-M‖)*‖x‖ := by
  have hd := chart_defect_bound M N e he A hA x
  have hn := norm_le_norm_sub_add (chart M N e he A hA x : E) (x:E)
  change ‖(chart M N e he A hA x : E)‖≤_
  calc
    _ ≤ ‖(chart M N e he A hA x : E)-(x:E)‖+‖(x:E)‖ := hn
    _ ≤ ‖e‖*‖A.symm.toContinuousLinearMap‖*‖N-M‖*‖x‖+‖x‖ :=
      add_le_add hd le_rfl
    _ = _ := by ring

/-- Quantitative norm bound for the inverse reference projection. -/
theorem chart_symm_norm_bound (y : N.ker) :
    ‖(chart M N e he A hA).symm y‖ ≤ (1+‖e‖*‖M-N‖)*‖y‖ := by
  have hd := chart_symm_defect_bound M N e he A hA y
  have hn := norm_le_norm_sub_add ((chart M N e he A hA).symm y : E) (y:E)
  change ‖((chart M N e he A hA).symm y : E)‖≤_
  calc
    _ ≤ ‖((chart M N e he A hA).symm y : E)-(y:E)‖+‖(y:E)‖ := hn
    _ ≤ ‖e‖*‖M-N‖*‖y‖+‖y‖ := add_le_add hd le_rfl
    _ = _ := by ring

section Complete
variable [CompleteSpace F]

/-- The actual finite block inverse is supplied by the convergent Neumann series. -/
def nearBlock (h : ‖1-N.comp e‖<1) : F ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (1-N.comp e) h)

@[simp] theorem nearBlock_apply (h : ‖1-N.comp e‖<1) (z : F) :
    nearBlock N e h z=N (e z) := by
  change (1-(1-N.comp e)) z=N (e z)
  simp

/-- A half-size finite-block perturbation gives an inverse bound independent
of the chosen parameter neighbourhood. -/
theorem nearBlock_symm_norm_le_two (h : ‖1-N.comp e‖<1)
    (hhalf : ‖1-N.comp e‖≤(1/2:ℝ)) :
    ‖(nearBlock N e h).symm.toContinuousLinearMap‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  let z := (nearBlock N e h).symm y
  have haz : N (e z)=y := by
    rw [←nearBlock_apply N e h]
    exact (nearBlock N e h).apply_symm_apply y
  have hd : (1-N.comp e) z=z-y := by simp [haz]
  have hb := (1-N.comp e).le_opNorm z
  rw [hd] at hb
  have hc : ‖1-N.comp e‖*‖z‖≤(1/2:ℝ)*‖z‖ :=
    mul_le_mul_of_nonneg_right hhalf (norm_nonneg z)
  have hn := norm_le_norm_sub_add z y
  change ‖z‖≤2*‖y‖
  linarith

/-- Nearby moments have explicitly equivalent kernels. -/
def nearChart (h : ‖1-N.comp e‖<1) : M.ker ≃L[ℝ] N.ker :=
  chart M N e he (nearBlock N e h) (nearBlock_apply N e h)

@[simp] theorem nearChart_val (h : ‖1-N.comp e‖<1) (x : M.ker) :
    (nearChart M N e he h x:E)=(x:E)-e ((nearBlock N e h).symm (N x)) := rfl

@[simp] theorem nearChart_symm_val (h : ‖1-N.comp e‖<1) (y : N.ker) :
    ((nearChart M N e he h).symm y:E)=(y:E)-e (M y) := rfl

end Complete
end PDELibNextR43.KernelChart
