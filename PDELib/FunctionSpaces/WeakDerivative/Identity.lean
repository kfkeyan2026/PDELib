module

/- Derived from DifferentialGeometry/DeGiorgi through LE1010.
Apache-2.0: see licenses/DeGiorgi-LICENSE and DifferentialGeometry-NOTICE.
The original integration identities are retained and explicitly named as identities;
local integrability is supplied by the separate HasWeakPartial interface.
See inventory/sources.tsv for the exact selected source. -/

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Function Set
open scoped Pointwise

namespace PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The integration-by-parts identity in coordinate `i` on `Ω`.
This predicate alone does not assert local integrability. -/
def WeakPartialIdentity (i : Fin d) (g f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x

/-- Alternate name for `WeakPartialIdentity`. -/
abbrev WeakPartialIdentity' (i : Fin d) (g f : E → ℝ) (Ω : Set E) : Prop :=
  WeakPartialIdentity (d := d) i g f Ω

/-- Coordinatewise weak-gradient identities, without integrability premises. -/
def WeakGradientIdentity (G : E → E) (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ i : Fin d, WeakPartialIdentity i (fun x => G x i) f Ω

/-- The weak-divergence integration identity, without integrability premises. -/
def WeakDivergenceIdentity (g : E → ℝ) (F : E → E) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, (∑ i, F x i * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      -∫ x in Ω, g x * φ x

omit [NeZero d] in
/-- A weak partial derivative on an open set is unique up to a.e. equality. -/
theorem WeakPartialIdentity.ae_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g₁ g₂ f : E → ℝ}
    (h1 : WeakPartialIdentity i g₁ f Ω) (h2 : WeakPartialIdentity i g₂ f Ω)
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  suffices h : ∀ᵐ x ∂(volume.restrict Ω), (g₁ - g₂) x = 0 by
    filter_upwards [h] with x hx
    simp only [sub_eq_zero, Pi.sub_apply] at hx
    exact hx
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hg₁.sub hg₂)
  · intro φ hφ hφ_supp hφ_tsupport
    have eq1 := h1 φ hφ hφ_supp hφ_tsupport
    have eq2 := h2 φ hφ hφ_supp hφ_tsupport
    have h_eq : ∫ x in Ω, g₁ x * φ x = ∫ x in Ω, g₂ x * φ x := by
      linarith
    have h_zero : ∀ x, x ∉ Ω → φ x • (g₁ - g₂) x = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        by_contra h
        exact hx (hφ_tsupport (subset_tsupport _ h))
      simp [hφx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · simp_rw [mul_comm (φ _)]
      linarith
    · have : Integrable (fun x => φ x • g₁ x) (volume.restrict Ω) :=
        hg₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hφ_supp
      simpa [smul_eq_mul] using this
    · have : Integrable (fun x => φ x • g₂ x) (volume.restrict Ω) :=
        hg₂.integrable_smul_left_of_hasCompactSupport hφ.continuous hφ_supp
      simpa [smul_eq_mul] using this

omit [NeZero d] in
/-- Classical `C¹` derivatives give weak derivatives on open sets. -/
theorem WeakPartialIdentity.of_contDiff {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    WeakPartialIdentity i (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω := by
  let _ := hΩ
  intro φ hφ hφ_supp hφ_sub
  let v := EuclideanSpace.single i (1 : ℝ)
  have h_fderiv_supp : tsupport (fun x => (fderiv ℝ φ x) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hφ_sub
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hf_cont : Continuous f := hf_diff.continuous
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hfderiv_φ_cont : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfderiv_f_cont : Continuous (fun x => (fderiv ℝ f x) v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ_fderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) v) :=
    hφ_supp.fderiv_apply (𝕜 := ℝ) v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hfderiv_f_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left)
      ((hf_cont.mul hfderiv_φ_cont).integrable_of_hasCompactSupport hφ_fderiv_supp.mul_left)
      ((hf_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left)
      (fun x _ => hf_diff x) (fun x _ => hφ_diff x)
  · intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφ_sub h)
    simp only [mul_eq_zero]
    right
    by_contra hf'
    exact this (subset_tsupport φ (mem_support.mpr hf'))
  · intro x hx
    have : x ∉ tsupport (fun x => (fderiv ℝ φ x) v) := fun h => hx (h_fderiv_supp h)
    simp only [mul_eq_zero]
    right
    by_contra hf'
    exact this (subset_tsupport _ (mem_support.mpr hf'))

omit [NeZero d] in
/-- Product rule for weak derivatives against a smooth scalar factor. -/
theorem WeakPartialIdentity.mul_smooth {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : E → ℝ}
    (hf : WeakPartialIdentity i g f Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hf_int : LocallyIntegrable f (volume.restrict Ω))
    (hg_int : LocallyIntegrable g (volume.restrict Ω)) :
    WeakPartialIdentity i
      (fun x => η x * g x + (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
      (fun x => η x * f x) Ω := by
  let _ := hΩ
  intro φ hφ_smooth hφ_supp hφ_sub
  have hηφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => η x * φ x) := hη.mul hφ_smooth
  have hηφ_supp : HasCompactSupport (fun x => η x * φ x) := hφ_supp.mul_left
  have hηφ_tsub : tsupport (fun x => η x * φ x) ⊆ Ω :=
    (tsupport_smul_subset_right η φ).trans hφ_sub
  have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
  let ei : E := EuclideanSpace.single i (1 : ℝ)
  have fderiv_prod : ∀ x : E, (fderiv ℝ (fun y => η y * φ y) x) ei =
      η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei := by
    intro x
    rw [fderiv_fun_mul hη_diff.differentiableAt hφ_diff.differentiableAt]
    simp [add_apply, smul_apply, smul_eq_mul]
  have key :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simpa [fderiv_prod, ei] using hf (fun x => η x * φ x) hηφ_smooth hηφ_supp hηφ_tsub
  have hη_deriv_cont : Continuous (fun x => (fderiv ℝ η x) ei) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
    (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
    hφ_supp.fderiv_apply (𝕜 := ℝ) ei
  have int_f_φ_dη :
      Integrable (fun x => f x * (φ x * (fderiv ℝ η x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hφ_smooth.continuous.mul hη_deriv_cont) hφ_supp.smul_right
    simpa [smul_eq_mul] using h
  have int_f_η_dφ :
      Integrable (fun x => f x * (η x * (fderiv ℝ φ x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul hφ_deriv_cont) hφ_deriv_supp.mul_left
    simpa [smul_eq_mul] using h
  have int_g_ηφ : Integrable (fun x => g x * (η x * φ x)) (volume.restrict Ω) := by
    have h := hg_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul hφ_smooth.continuous) hηφ_supp
    simpa [smul_eq_mul] using h
  have key2 :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei) + f x * (φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simp_rw [← mul_add] at key ⊢
    exact key
  rw [integral_add int_f_η_dφ int_f_φ_dη] at key2
  change ∫ x in Ω, η x * f x * (fderiv ℝ φ x) ei =
    -∫ x in Ω, (η x * g x + (fderiv ℝ η x) ei * f x) * φ x
  have goal_rhs_conv :
      (fun x => (η x * g x + (fderiv ℝ η x) ei * f x) * φ x) =
        (fun x => g x * (η x * φ x) + f x * (φ x * (fderiv ℝ η x) ei)) := by
    ext x
    ring
  simp_rw [goal_rhs_conv]
  rw [integral_add int_g_ηφ int_f_φ_dη, neg_add]
  have goal_lhs_conv :
      (fun x => η x * f x * (fderiv ℝ φ x) ei) =
        (fun x => f x * (η x * (fderiv ℝ φ x) ei)) := by
    ext x
    ring
  simp_rw [goal_lhs_conv]
  linarith

omit [NeZero d] in
theorem WeakPartialIdentity.restrict {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (h_sub : Ω' ⊆ Ω)
    {i : Fin d} {g f : E → ℝ}
    (hf : WeakPartialIdentity i g f Ω) :
    WeakPartialIdentity i g f Ω' := by
  let _ := hΩ'
  intro φ hφ_smooth hφ_compact hφ_supp
  have hφ_supp_Ω : tsupport φ ⊆ Ω := hφ_supp.trans h_sub
  have key := hf φ hφ_smooth hφ_compact hφ_supp_Ω
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun h => hx (hφ_supp h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]
    simp
  have h2 : ∀ x, x ∉ Ω' → g x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))]
  have h3 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (h_sub h))
  have h4 : ∀ x, x ∉ Ω → g x * φ x = 0 :=
    fun x hx => h2 x (fun h => hx (h_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h3,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
    key]

end PDELib.FunctionSpaces.WeakDerivative
