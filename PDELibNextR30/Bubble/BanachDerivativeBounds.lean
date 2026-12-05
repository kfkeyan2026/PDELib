import PDELibNextR30.Bubble.BanachParametersBubble
import PDELibNextR30.Bubble.ParameterDerivativeBoundsCompact

/-!
# Quantitative actual Banach parameter derivatives of the compact bubble fields

Original private PDELib R30 proofs by OpenAI Codex /root. Uniform pointwise
bounds on genuine parameter derivatives are transferred to the derivative in
C(closure D)'s uniform norm using the proved Banach differentiability and the
continuous evaluation chain rule. Constants come from the actual compact
profiles; no bound on the target Banach derivative is assumed.
All inherited PDELib, Mathlib and DifferentialGeometry credits remain in force.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
namespace PDELibNextR30.BanachDerivativeBounds

/-- A bound on all actual evaluation derivatives controls the genuine uniform-norm derivative. -/
theorem norm_fderiv_le_of_eval {E K F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→C(K,F)} {p : E} (hf : DifferentiableAt ℝ f p)
    {C : ℝ} (hC : 0≤C)
    (he : ∀ z : K, ‖fderiv ℝ (fun q => f q z) p‖≤C) :
    ‖fderiv ℝ f p‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr
  intro z
  have hd := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp p hf.hasFDerivAt
  change HasFDerivAt (fun q => f q z) _ p at hd
  calc
    ‖fderiv ℝ f p v z‖ = ‖fderiv ℝ (fun q => f q z) p v‖ := by
      rw [hd.fderiv]
      rfl
    _ ≤ ‖fderiv ℝ (fun q => f q z) p‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C*‖v‖ := mul_le_mul_of_nonneg_right (he z) (norm_nonneg _)

open PDELibNextR7.MovingProjection

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup ((Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ)) := inferInstance
local instance (D : Domain) : NormedSpace ℝ ((Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ)) := inferInstance

/-- True Banach derivative bound, uniform in original domain and moving centre. -/
theorem exists_basis_fderiv_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (_hδ : 0<δ) (ξ : ℂ),
      ‖fderiv ℝ (BanachParametersBubble.basisMap D i) (δ,ξ)‖≤C/δ := by
  obtain ⟨C,hC,hbound⟩ := ParameterDerivativeBoundsCompact.exists_basis_parameter_bound i
  refine ⟨C,hC,?_⟩
  intro D δ hδ ξ
  apply norm_fderiv_le_of_eval
    ((BanachParametersBubble.basisMap_contDiffAt D i hδ).differentiableAt (by norm_num))
    (div_nonneg hC hδ.le)
  intro z
  exact hbound δ hδ ξ z

/-- Actual source derivative in the uniform Banach norm costs inverse cube scale. -/
theorem exists_source_fderiv_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (_hδ : 0<δ) (ξ : ℂ),
      ‖fderiv ℝ (BanachParametersBubble.sourceMap D i) (δ,ξ)‖≤C/δ^3 := by
  obtain ⟨C,hC,hbound⟩ := ParameterDerivativeBoundsCompact.exists_bubble_source_parameter_bound i
  refine ⟨C,hC,?_⟩
  intro D δ hδ ξ
  apply norm_fderiv_le_of_eval
    ((BanachParametersBubble.sourceMap_contDiffAt D i hδ).differentiableAt (by norm_num))
    (div_nonneg hC (by positivity))
  intro z
  exact hbound δ hδ ξ z

/-- Finite physical synthesis transfers derivative bounds without assuming a
bound on the synthesized operator family. -/
theorem norm_fderiv_synthesis_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Fin 3→E→F) {p : E} (hf : ∀i,DifferentiableAt ℝ (f i) p)
    (C : Fin 3→ℝ) (hb : ∀i,‖fderiv ℝ (f i) p‖≤C i) :
    ‖fderiv ℝ (fun q => ∑ i : Fin 3,
      (ContinuousLinearMap.proj i : (Fin 3→ℝ)→L[ℝ] ℝ).smulRight (f i q)) p‖≤∑i,C i := by
  let L (i : Fin 3) : F→L[ℝ] ((Fin 3→ℝ)→L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ (Fin 3→ℝ) F (ContinuousLinearMap.proj i)
  have hL (i : Fin 3) : ‖L i‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    change ‖a i • v‖≤‖v‖*‖a‖
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg v)
  have hd := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (L i).hasFDerivAt.comp p (hf i).hasFDerivAt)
  change HasFDerivAt (fun q => ∑ i : Fin 3,
    (ContinuousLinearMap.proj i : (Fin 3→ℝ)→L[ℝ] ℝ).smulRight (f i q)) _ p at hd
  rw [hd.fderiv]
  have hs : ‖∑ i : Fin 3,(L i).comp (fderiv ℝ (f i) p)‖ ≤
      ∑ i : Fin 3,‖(L i).comp (fderiv ℝ (f i) p)‖ :=
    norm_sum_le Finset.univ (fun i : Fin 3 => (L i).comp (fderiv ℝ (f i) p))
  apply hs.trans
  apply Finset.sum_le_sum
  intro i _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul (hL i) (hb i) (norm_nonneg _) (by norm_num : (0:ℝ)≤1))

/-- Actual section-operator parameter derivative bound in operator norm. -/
theorem exists_sectionOperator_fderiv_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (_hδ : 0<δ) (ξ : ℂ),
      ‖fderiv ℝ (BanachParametersBubble.sectionOperator D) (δ,ξ)‖≤C/δ := by
  choose C hC hb using exists_basis_fderiv_bound
  refine ⟨∑i,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro D δ hδ ξ
  unfold BanachParametersBubble.sectionOperator
  calc
    _ ≤ ∑i,C i/δ := norm_fderiv_synthesis_le _
      (fun i => (BanachParametersBubble.basisMap_contDiffAt D i hδ).differentiableAt (by norm_num))
      (fun i => C i/δ) (fun i => hb i D δ hδ ξ)
    _ = _ := (Finset.sum_div _ _ _).symm

/-- Actual source synthesis derivative costs δ⁻³ also in the operator norm. -/
theorem exists_sourceOperator_fderiv_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (_hδ : 0<δ) (ξ : ℂ),
      ‖fderiv ℝ (BanachParametersBubble.sourceOperator D) (δ,ξ)‖≤C/δ^3 := by
  choose C hC hb using exists_source_fderiv_bound
  refine ⟨∑i,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro D δ hδ ξ
  unfold BanachParametersBubble.sourceOperator
  calc
    _ ≤ ∑i,C i/δ^3 := norm_fderiv_synthesis_le _
      (fun i => (BanachParametersBubble.sourceMap_contDiffAt D i hδ).differentiableAt (by norm_num))
      (fun i => C i/δ^3) (fun i => hb i D δ hδ ξ)
    _ = _ := (Finset.sum_div _ _ _).symm

end PDELibNextR30.BanachDerivativeBounds
