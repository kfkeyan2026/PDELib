import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Fréchet differentiation of L¹-valued kernels

Original PDELib R48 integration proofs by OpenAI Codex (contributor l1_deriv_r48).
The dominated normalized-remainder argument adapts the strategy of Mathlib's
`hasFDerivAt_integral_of_dominated_loc_of_lip'`, copyright (c) 2021 Patrick
Massot, Apache 2.0; its authorship and license are retained. The conclusion here
is the derivative in the full L¹ norm, not just after integration against one
test function. The derivative is built by Mathlib's lifted evaluation CLM.
Only differentiability at the single base parameter is required a.e.; a common
neighbourhood is used for the integrable difference-quotient bound.
Private PDELib research use; all inherited author and source notices retained.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR48.L1Differentiation

variable {α P E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrable fields of bounded derivatives induce a derivative into L¹. -/
def derivative (μ : Measure α) (A : α → P →L[ℝ] E) (hA : Integrable A μ) :
    P →L[ℝ] Lp E 1 μ :=
  ((ContinuousLinearMap.apply ℝ E).compLpL₂ 1 μ).flip (hA.toL1 A)

/-- The lifted derivative agrees almost everywhere with the pointwise action. -/
theorem derivative_apply_ae (μ : Measure α) (A : α → P →L[ℝ] E)
    (hA : Integrable A μ) (v : P) :
    derivative μ A hA v =ᵐ[μ] fun x => A x v := by
  change ((ContinuousLinearMap.apply ℝ E v).compLp (hA.toL1 A)) =ᵐ[μ] _
  filter_upwards [(ContinuousLinearMap.apply ℝ E v).coeFn_compLp (hA.toL1 A),
    hA.coeFn_toL1] with x hx hAx
  simpa only [ContinuousLinearMap.apply_apply,hAx] using hx

/-- A base-point derivative inherits the integrable local Lipschitz bound. -/
theorem integrable_derivative_of_dominated {μ : Measure α} {F : P → α → E}
    {p : P} {s : Set P} {A : α → P →L[ℝ] E} {b : α → ℝ}
    (hs : s∈𝓝 p) (hAm : AEStronglyMeasurable A μ) (hb : Integrable b μ)
    (hlip : ∀ᵐ x ∂μ, ∀ q∈s, ‖F q x-F p x‖≤b x*‖q-p‖)
    (hd : ∀ᵐ x ∂μ, HasFDerivAt (fun q => F q x) (A x) p) : Integrable A μ := by
  apply hb.norm.mono' hAm
  filter_upwards [hlip,hd] with x hxl hxd
  apply hxd.le_of_lip' (abs_nonneg (b x))
  filter_upwards [hs] with q hq
  exact (hxl q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

/-- A genuine L¹ derivative follows from an a.e. pointwise derivative and a
common integrable local Lipschitz bound. `K` need only represent the actual
kernel on the given neighbourhood; its values elsewhere are immaterial. -/
theorem hasFDerivAt_of_dominated {μ : Measure α} (K : P → Lp E 1 μ)
    (F : P → α → E) (p : P) (s : Set P) (A : α → P →L[ℝ] E)
    (hA : Integrable A μ) (b : α → ℝ) (hs : s∈𝓝 p)
    (hrep : ∀ q∈s, (K q) =ᵐ[μ] F q) (hb : Integrable b μ)
    (hlip : ∀ᵐ x ∂μ, ∀ q∈s, ‖F q x-F p x‖≤b x*‖q-p‖)
    (hd : ∀ᵐ x ∂μ, HasFDerivAt (fun q => F q x) (A x) p) :
    HasFDerivAt K (derivative μ A hA) p := by
  have hp : p∈s := mem_of_mem_nhds hs
  have hFm (q : P) (hq : q∈s) : AEStronglyMeasurable (F q) μ :=
    (Lp.aestronglyMeasurable (K q)).congr (hrep q hq)
  have hn (q : P) : 0≤‖q-p‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  let R : P → α → ℝ := fun q x => ‖q-p‖⁻¹*‖F q x-F p x-A x (q-p)‖
  have heq : ∀ᶠ q in 𝓝 p, ‖q-p‖⁻¹*‖K q-K p-derivative μ A hA (q-p)‖ = ∫x, R q x ∂μ := by
    filter_upwards [hs] with q hq
    rw [L1.norm_eq_integral_norm,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (K q-K p) (derivative μ A hA (q-p)),
      Lp.coeFn_sub (K q) (K p),hrep q hq,hrep p hp,
      derivative_apply_ae μ A hA (q-p)] with x hx₁ hx₂ hq' hp' hA'
    simp only [R,hx₁,hx₂,hq',hp',hA',Pi.sub_apply]
  rw [hasFDerivAt_iff_tendsto,tendsto_congr' heq]
  have hz : (∫x : α, (0:ℝ) ∂μ)=0 := integral_zero _ _
  rw [←hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |b x|+‖A x‖)
  · filter_upwards [hs] with q hq
    exact (((hFm q hq).sub (hFm p hp)).sub
      (hA.aestronglyMeasurable.apply_continuousLinearMap (q-p))).norm.const_mul _
  · filter_upwards [hs] with q hq
    filter_upwards [hlip] with x hxl
    have hdiff := (hxl q hq).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    change ‖‖q-p‖⁻¹*‖F q x-F p x-A x (q-p)‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hn q) (norm_nonneg _))]
    calc
      _ ≤ ‖q-p‖⁻¹*(‖F q x-F p x‖+‖A x (q-p)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hn q)
      _ ≤ ‖q-p‖⁻¹*(|b x| *‖q-p‖+‖A x‖*‖q-p‖) := by
        gcongr
        exact (A x).le_opNorm _
      _ ≤ |b x|+‖A x‖ := by
        rw [←add_mul,←div_eq_inv_mul]
        apply div_le_of_le_mul₀ <;> first | rfl | positivity
  · exact hb.norm.add hA.norm
  · filter_upwards [hd] with x hxd
    simpa only [R] using hasFDerivAt_iff_tendsto.mp hxd

omit [NormedSpace ℝ E] in
/-- Dominated a.e. convergence, strengthened to convergence in the L¹ norm.
The representatives may be chosen independently at each parameter. -/
theorem tendsto_L1_of_dominated {μ : Measure α} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (K : ι → Lp E 1 μ) (k : Lp E 1 μ)
    (F : ι → α → E) (f : α → E) (b : α → ℝ)
    (hrep : ∀ᶠ q in l, (K q) =ᵐ[μ] F q) (h0 : k =ᵐ[μ] f)
    (hb : Integrable b μ) (hbound : ∀ᶠ q in l, ∀ᵐ x ∂μ, ‖F q x-f x‖≤b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun q => F q x) l (𝓝 (f x))) :
    Tendsto K l (𝓝 k) := by
  have hfm : AEStronglyMeasurable f μ := (Lp.aestronglyMeasurable k).congr h0
  have heq : ∀ᶠ q in l, ‖K q-k‖ = ∫x, ‖F q x-f x‖ ∂μ := by
    filter_upwards [hrep] with q hq
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (K q) k,hq,h0] with x hx hqx hfx
    simp only [hx,hqx,hfx,Pi.sub_apply]
  rw [tendsto_iff_norm_sub_tendsto_zero,tendsto_congr' heq]
  have hz : (∫x : α, (0:ℝ) ∂μ)=0 := integral_zero _ _
  rw [←hz]
  apply tendsto_integral_filter_of_dominated_convergence b
  · filter_upwards [hrep] with q hq
    exact (((Lp.aestronglyMeasurable (K q)).congr hq).sub hfm).norm
  · filter_upwards [hbound] with q hq
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hq
  · exact hb
  · filter_upwards [hlim] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.mp hx

/-- The fixed bounded lift used to turn L¹ derivative kernels into bounded
parameter derivatives. This map is continuous independently of the kernels. -/
def derivativeOperator (μ : Measure α) :
    Lp (P →L[ℝ] E) 1 μ →L[ℝ] (P →L[ℝ] Lp E 1 μ) :=
  ((ContinuousLinearMap.apply ℝ E).compLpL₂ 1 μ).flip

theorem derivative_eq_operator (μ : Measure α) (A : α → P →L[ℝ] E)
    (hA : Integrable A μ) :
    derivative μ A hA = derivativeOperator μ (hA.toL1 A) := rfl

/-- Dominated a.e. continuity of derivative fields gives operator-norm
continuity of the associated L¹ derivatives. This is the C¹ transfer step. -/
theorem tendsto_derivative_of_dominated {μ : Measure α} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (A : ι → α → P →L[ℝ] E) (A₀ : α → P →L[ℝ] E)
    (hA : ∀ q, Integrable (A q) μ) (hA₀ : Integrable A₀ μ) (b : α → ℝ)
    (hb : Integrable b μ) (hbound : ∀ᶠ q in l, ∀ᵐ x ∂μ, ‖A q x-A₀ x‖≤b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun q => A q x) l (𝓝 (A₀ x))) :
    Tendsto (fun q => derivative μ (A q) (hA q)) l (𝓝 (derivative μ A₀ hA₀)) := by
  have hLp := tendsto_L1_of_dominated (fun q => (hA q).toL1 (A q))
    (hA₀.toL1 A₀) A A₀ b (Eventually.of_forall fun q => (hA q).coeFn_toL1)
    hA₀.coeFn_toL1 hb hbound hlim
  exact (derivativeOperator μ).continuous.tendsto (hA₀.toL1 A₀) |>.comp hLp

end PDELibNextR48.L1Differentiation
