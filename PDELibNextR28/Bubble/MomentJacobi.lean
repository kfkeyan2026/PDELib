import PDELibNextR27.Bubble.CompactFredholm

/-!
# Compact Jacobi equations on a prescribed moment subspace

Original PDELib R28 proofs by OpenAI Codex /root, private research use.
We reuse Mathlib's `projKerOfRightInverse` (continuous linear map restriction
API; Mathlib contributors) and the independently proved R27 compact Fredholm
theorem. The moment map and its section here are explicit input data; the
physical bubble application constructs both from actual integrals and proves
their splitting. No kernel classification, injectivity, inverse estimate or
concentration-uniform bound is assumed or concluded by this generic module.
-/
noncomputable section
namespace PDELibNextR28.MomentJacobi

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (M : E →L[ℝ] F) (e : F →L[ℝ] E) (he : Function.RightInverse e M)

/-- Mathlib's actual bounded projection onto the kernel of the specified moments. -/
abbrev project : E →L[ℝ] M.ker := M.projKerOfRightInverse e he

/-- The projected compact term on the specified moment subspace. -/
def compactTerm (K : E →L[ℝ] E) : M.ker →L[ℝ] M.ker :=
  (project M e he).comp (K.comp M.ker.subtypeL)

def operator (K : E →L[ℝ] E) : M.ker →L[ℝ] M.ker :=
  1 - compactTerm M e he K

theorem compact (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    IsCompactOperator (compactTerm M e he K) :=
  (hK.comp_clm M.ker.subtypeL).clm_comp (project M e he)

/-- Projection equality is an exact finite-dimensional residual equation when F is finite. -/
theorem project_eq_iff (x y : E) :
    project M e he x = project M e he y ↔ ∃ c : F, x = y + e c := by
  constructor
  · intro h
    have h' : x - e (M x) = y - e (M y) := congrArg Subtype.val h
    refine ⟨M x - M y, ?_⟩
    rw [map_sub]
    calc
      x = (x - e (M x)) + e (M x) := (sub_add_cancel _ _).symm
      _ = (y - e (M y)) + e (M x) := congrArg (fun z => z + e (M x)) h'
      _ = y + (e (M x) - e (M y)) := by abel
  · rintro ⟨c, rfl⟩
    rw [map_add, ContinuousLinearMap.projKerOfRightInverse_comp_inv, add_zero]

theorem operator_eq_project (K : E →L[ℝ] E) (u : M.ker) :
    operator M e he K u = project M e he ((1-K) (u : E)) := by
  change u - project M e he (K u) = project M e he ((u : E) - K u)
  rw [map_sub, ContinuousLinearMap.projKerOfRightInverse_apply_idem]

/-- Exact multiplier residual; it does not assert that the multiplier vanishes. -/
theorem equation_iff (K : E →L[ℝ] E) (u : M.ker) (f : E) :
    operator M e he K u = project M e he f ↔
      ∃ c : F, (1-K) (u : E) = f + e c := by
  rw [operator_eq_project, project_eq_iff]

theorem zero_moments (u : M.ker) : M u = 0 := u.property

variable [CompleteSpace E]

/-- Fixed-operator Fredholmness on the actual specified moment subspace. -/
theorem isFredholm (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    (operator M e he K).IsFredholm :=
  PDELibNextR27.CompactFredholm.isFredholm (compactTerm M e he K)
    (compact M e he K hK)

/-- The normalized moment space retains a closed range even at resonance. -/
theorem isClosed_range (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    IsClosed ((operator M e he K).range : Set M.ker) :=
  (isFredholm M e he K hK).isClosed_range

theorem finiteDimensional_kernel (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    FiniteDimensional ℝ (operator M e he K).ker :=
  (isFredholm M e he K hK).finite_ker

theorem finiteDimensional_cokernel (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    FiniteDimensional ℝ (M.ker ⧸ (operator M e he K).range) := by
  let := (isFredholm M e he K hK).finite_coker
  infer_instance

end PDELibNextR28.MomentJacobi
