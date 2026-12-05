import PDELibNextR50.Bubble.SameFamilyWeakResponse
import PDELibNextR34.Bubble.MomentRescaling
import PDELibNextR15.Bubble.CenterIntegral

/-!
# Quantitative derivatives of the original moving area moments

Original private PDELib R51 proofs by OpenAI Codex (contributor moment_r51).
The original nonsmooth annular tent is retained. A unit-scale Lipschitz bound,
its exact physical rescaling and the planar area Jacobian give a genuine
inverse-scale estimate for the actual moment derivative. Inherited PDELib,
Mathlib and upstream author/license notices are retained. Personal research
only; no external publication or transmission.
-/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR51.WeightedMomentDerivative
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR28.BubbleMomentModes (weight gram gram_pos weight_outer)
open PDELibNextR48.KernelDerivativeData (Parameter)
open PDELibNextR48.KernelClamp

private def unitParameter : Parameter := (1,0)
private def supportRadius : ℝ := 3*Real.exp 1

private theorem radius_pos : 0<supportRadius := by unfold supportRadius; positivity

private theorem local_scale {q : Parameter} (hq : q∈closedBall unitParameter (1/4)) :
    1/2≤q.1 ∧ q.1≤5/4 ∧ ‖q.2‖≤1/4 := by
  have hn : ‖q-unitParameter‖≤1/4 := by simpa [mem_closedBall,dist_eq_norm] using hq
  have ha := (norm_fst_le (q-unitParameter)).trans hn
  have hb := (norm_snd_le (q-unitParameter)).trans hn
  change ‖q.1-1‖≤1/4 at ha
  rw [Real.norm_eq_abs,abs_le] at ha
  have hc : ‖q.2‖≤1/4 := by simpa [unitParameter] using hb
  exact ⟨by linarith [ha.1],by linarith [ha.2],hc⟩

private theorem weight_zero_outside_unit {q : Parameter}
    (hq : q∈closedBall unitParameter (1/4)) (i : Fin 3) {y : ℂ}
    (hy : y∉closedBall (0:ℂ) supportRadius) : weight q.1 q.2 i y=0 := by
  obtain ⟨hqlo,hqhi,hqc⟩ := local_scale hq
  have he : (1:ℝ)≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have hy' : supportRadius<‖y‖ := by simpa [mem_closedBall,dist_eq_norm] using hy
  have ht := norm_sub_norm_le y q.2
  apply weight_outer (by linarith : 0<q.1)
  have hmul := mul_le_mul_of_nonneg_right hqhi (Real.exp_pos 1).le
  dsimp [supportRadius] at hy'
  linarith

/-- The original tent family has a scale-one common Lipschitz constant on its
actual fixed compact support, obtained without a differentiability assumption. -/
private theorem exists_unit_lipschitz (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ q∈closedBall unitParameter (1/4), ∀ y : ℂ,
      ‖weight q.1 q.2 i y-weight 1 0 i y‖≤
        (closedBall (0:ℂ) supportRadius).indicator (fun _ => C*‖q-unitParameter‖) y := by
  let a : ℝ := 1/2
  let c : ℝ := a*Real.exp (-1)
  have ha : 0<a := by norm_num [a]
  have hc : 0<c := by dsimp [c]; positivity
  have hs : IsCompact (closedBall unitParameter (1/4) ×ˢ closedBall (0:ℂ) supportRadius) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    (PDELibNextR48.KernelLipschitz.clampedWeight_locallyLipschitz ha hc i).locallyLipschitzOn
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro q hq y
  by_cases hy : y∈closedBall (0:ℂ) supportRadius
  · rw [Set.indicator_of_mem hy]
    have hp : unitParameter∈closedBall unitParameter (1/4) := mem_closedBall_self (by norm_num)
    have H := hK.dist_le_mul (q,y) ⟨hq,hy⟩ (unitParameter,y) ⟨hp,hy⟩
    rw [clampedWeight_eq_weight ha hc le_rfl i (local_scale hq).1 y,
      clampedWeight_eq_weight ha hc le_rfl i (local_scale hp).1 y,
      dist_prod_same_right,dist_eq_norm,dist_eq_norm] at H
    exact H
  · have hp0 : weight 1 0 i y=0 := by
      simpa only [unitParameter] using weight_zero_outside_unit
        (mem_closedBall_self (by norm_num : (0:ℝ)≤1/4)) i hy
    rw [Set.indicator_of_notMem hy,weight_zero_outside_unit hq i hy,hp0]
    simp

private def normalized (δ : ℝ) (ξ : ℂ) (q : Parameter) : Parameter :=
  (q.1/δ,δ⁻¹ • (q.2-ξ))

private theorem normalized_sub {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (q : Parameter) :
    normalized δ ξ q-unitParameter = δ⁻¹ • (q-(δ,ξ)) := by
  apply Prod.ext
  · change q.1/δ-1=δ⁻¹*(q.1-δ)
    field_simp
  · simp [normalized,unitParameter]

private theorem normalized_norm {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (q : Parameter) :
    ‖normalized δ ξ q-unitParameter‖=‖q-(δ,ξ)‖/δ := by
  rw [normalized_sub hδ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
  rw [div_eq_mul_inv,mul_comm]

private theorem weight_normalized {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {q : Parameter} (hq : 0<q.1) (i : Fin 3) (x : ℂ) :
    weight q.1 q.2 i x = δ⁻¹^2 *
      weight (normalized δ ξ q).1 (normalized δ ξ q).2 i (δ⁻¹ • (x-ξ)) := by
  simp only [normalized]
  rw [PDELibNextR34.MomentRescaling.weight_scaling hq,
    PDELibNextR34.MomentRescaling.weight_scaling (div_pos hq hδ)]
  have harg : (q.1/δ)⁻¹ • (δ⁻¹ • (x-ξ)-δ⁻¹ • (q.2-ξ))=q.1⁻¹ • (x-q.2) := by
    rw [←smul_sub,sub_sub_sub_cancel_right,smul_smul]
    congr 1
    field_simp
  rw [harg]
  have hc : δ⁻¹^2*(q.1/δ)⁻¹^2=q.1⁻¹^2 := by field_simp
  rw [←mul_assoc,hc]

private theorem weight_difference_integrable {q p : Parameter}
    (hq : 0<q.1) (hp : 0<p.1) (i : Fin 3) :
    Integrable (fun x : ℂ => ‖weight q.1 q.2 i x-weight p.1 p.2 i x‖) :=
  ((PDELibNextR28.BubbleMomentModes.weight_continuous hq q.2 i).sub
    (PDELibNextR28.BubbleMomentModes.weight_continuous hp p.2 i)).norm.integrable_of_hasCompactSupport
      ((PDELibNextR28.BubbleMomentModes.weight_compact hq q.2 i).sub
        (PDELibNextR28.BubbleMomentModes.weight_compact hp p.2 i)).norm

/-- The whole-plane L¹ difference is unchanged by normalization of the base scale. -/
private theorem integral_difference_normalized {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {q : Parameter} (hq : 0<q.1) (i : Fin 3) :
    (∫x : ℂ, ‖weight q.1 q.2 i x-weight δ ξ i x‖) =
      ∫y : ℂ, ‖weight (normalized δ ξ q).1 (normalized δ ξ q).2 i y-weight 1 0 i y‖ := by
  calc
    _ = ∫x : ℂ, δ⁻¹^2 *
        ‖weight (normalized δ ξ q).1 (normalized δ ξ q).2 i (δ⁻¹ • (x-ξ))-
          weight 1 0 i (δ⁻¹ • (x-ξ))‖ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [weight_normalized hδ ξ hq,PDELibNextR34.MomentRescaling.weight_scaling hδ,
        ←mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    _ = _ := PDELibNextR30.EnergyScaling.integral_rescaled_density hδ ξ
      (fun y : ℂ => ‖weight (normalized δ ξ q).1 (normalized δ ξ q).2 i y-weight 1 0 i y‖)

private theorem normalized_mem {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {q : Parameter}
    (hq : q∈ball (δ,ξ) (δ/4)) : normalized δ ξ q∈closedBall unitParameter (1/4) := by
  rw [mem_closedBall,dist_eq_norm,normalized_norm hδ]
  apply (div_le_iff₀ hδ).mpr
  have H : ‖q-(δ,ξ)‖<δ/4 := by simpa only [mem_ball,dist_eq_norm] using hq
  linarith

private theorem near_positive {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {q : Parameter}
    (hq : q∈ball (δ,ξ) (δ/4)) : 0<q.1 := by
  have H := (local_scale (normalized_mem hδ ξ hq)).1
  change (1:ℝ)/2≤q.1/δ at H
  have H' := (le_div_iff₀ hδ).mp H
  linarith

/-- The true L¹ kernels have an inverse-scale local Lipschitz bound,
uniform in the domain and moving centre. -/
theorem exists_kernel_local_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (p : Parameter), 0<p.1 →
      ∀ q∈ball p (p.1/4),
        ‖PDELibNextR48.KernelDerivativeData.kernel D i q-
          PDELibNextR48.KernelDerivativeData.kernel D i p‖≤C/p.1*‖q-p‖ := by
  obtain ⟨L,hL,hbound⟩ := exists_unit_lipschitz i
  refine ⟨Real.pi*supportRadius^2*L,by positivity,?_⟩
  intro D p hp q hq
  have hqpos := near_positive hp p.2 hq
  have hn := normalized_mem hp p.2 hq
  let f : ℂ → ℝ := fun y =>
    ‖weight (normalized p.1 p.2 q).1 (normalized p.1 p.2 q).2 i y-weight 1 0 i y‖
  have hfi : Integrable f := weight_difference_integrable
    (q:=normalized p.1 p.2 q) (p:=(1,0)) (div_pos hqpos hp) (by norm_num : (0:ℝ)<1) i
  have hi : Integrable ((closedBall (0:ℂ) supportRadius).indicator
      (fun _ => L*‖normalized p.1 p.2 q-unitParameter‖)) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (C:=L*‖normalized p.1 p.2 q-unitParameter‖)
        measure_closedBall_lt_top.ne)
  have H : (∫y : ℂ, f y)≤Real.pi*supportRadius^2*(L*‖normalized p.1 p.2 q-unitParameter‖) := by
    calc
      _ ≤ ∫y : ℂ, (closedBall (0:ℂ) supportRadius).indicator
          (fun _ => L*‖normalized p.1 p.2 q-unitParameter‖) y :=
        integral_mono_ae hfi hi (Filter.Eventually.of_forall (hbound _ hn))
      _ = _ := by
        rw [integral_indicator_const _ isClosed_closedBall.measurableSet,
          PDELibNextR15.CenterIntegral.volume_closedBall_real _ radius_pos.le,smul_eq_mul]
  rw [PDELibNextR48.KernelDerivativeData.kernel_eq D i hqpos,
    PDELibNextR48.KernelDerivativeData.kernel_eq D i hp,
    PDELibNextR47.MomentKernelDual.norm_momentKernel_sub_eq_integral]
  calc
    _ ≤ ∫x : ℂ, ‖weight q.1 q.2 i x-weight p.1 p.2 i x‖ :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (weight_difference_integrable (q:=q) (p:=p) hqpos hp i)
    _ = ∫y : ℂ, f y := integral_difference_normalized hp p.2 (q:=q) hqpos i
    _ ≤ Real.pi*supportRadius^2*(L*‖normalized p.1 p.2 q-unitParameter‖) := H
    _ = _ := by rw [normalized_norm hp]; ring

open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR47.MomentKernelDual (Field)
open PDELibNextR48.MomentC1 (moment momentsZeroTrace)

local instance (D : Domain) : NormedAddCommGroup (Field D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (Field D) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Inverse-scale operator-norm control of each actual Gram-normalized moment. -/
theorem exists_single_moment_local_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (p : Parameter), 0<p.1 →
      ∀ q∈ball p (p.1/4), ‖moment D i q-moment D i p‖≤C/p.1*‖q-p‖ := by
  obtain ⟨C,hC,hB⟩ := exists_kernel_local_bound i
  refine ⟨(gram i)⁻¹*C,mul_nonneg (inv_nonneg.mpr (gram_pos i).le) hC,?_⟩
  intro D p hp q hq
  have hg : 0≤(gram i)⁻¹ := inv_nonneg.mpr (gram_pos i).le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖(gram i)⁻¹ * (PDELibNextR47.MomentKernelDual.operator D
      (PDELibNextR48.KernelDerivativeData.kernel D i q) u) -
    (gram i)⁻¹ * (PDELibNextR47.MomentKernelDual.operator D
      (PDELibNextR48.KernelDerivativeData.kernel D i p) u)‖≤_
  rw [←mul_sub,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (gram_pos i).le)]
  have hb := (PDELibNextR47.MomentKernelDual.operator D
      (PDELibNextR48.KernelDerivativeData.kernel D i q)-
    PDELibNextR47.MomentKernelDual.operator D
      (PDELibNextR48.KernelDerivativeData.kernel D i p)).le_of_opNorm_le
        (PDELibNextR47.MomentKernelDual.norm_operator_sub_le D _ _) u
  calc
    _ ≤ (gram i)⁻¹*(‖PDELibNextR48.KernelDerivativeData.kernel D i q-
          PDELibNextR48.KernelDerivativeData.kernel D i p‖*‖u‖) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (gram_pos i).le)
    _ ≤ (gram i)⁻¹*((C/p.1*‖q-p‖)*‖u‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hB D p hp q hq) (norm_nonneg u)) hg
    _ = _ := by ring

/-- All three original zero-trace moments have one common inverse-scale
operator-norm local Lipschitz bound, uniform over domains and centres. -/
theorem exists_moments_local_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (p : Parameter), 0<p.1 →
      ∀ q∈ball p (p.1/4), ‖momentsZeroTrace D q-momentsZeroTrace D p‖≤C/p.1*‖q-p‖ := by
  choose C hC hB using exists_single_moment_local_bound
  let K : ℝ := ∑i : Fin 3, C i
  have hK : 0≤K := Finset.sum_nonneg (fun i _ => hC i)
  have hCK (i : Fin 3) : C i≤K :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  refine ⟨K,hK,?_⟩
  intro D p hp q hq
  have hb : 0≤K/p.1*‖q-p‖ := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg u))).mpr
  intro i
  change ‖(moment D i q-moment D i p) (u:Field D)‖≤_
  have hi : ‖moment D i q-moment D i p‖≤K/p.1*‖q-p‖ := by
    exact (hB i D p hp q hq).trans (by gcongr; exact hCK i)
  exact (moment D i q-moment D i p).le_of_opNorm_le hi (u:Field D)

/-- A proved quantitative bound for the actual Fréchet derivative of the
original three-moment map in its fixed zero-trace Banach space. -/
theorem exists_geometry_moment_fderiv_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (p : Parameter), 0<p.1 →
      ‖fderiv ℝ (momentsZeroTrace D) p‖≤C/p.1 := by
  obtain ⟨C,hC,hB⟩ := exists_moments_local_bound
  refine ⟨C,hC,?_⟩
  intro D p hp
  apply norm_fderiv_le_of_lip' ℝ (div_nonneg hC hp.le)
  filter_upwards [ball_mem_nhds p (show 0<p.1/4 by positivity)] with q hq
  exact hB D p hp q hq

/-- The original moment map has no dependence on the physical load parameter. -/
theorem momentMap_fderiv_geometry (D : Domain)
    {q : PDELibNextR49.ResidualC1.Parameter} (hq : 0<q.1.1)
    (h : PDELibNextR49.ResidualC1.Parameter) :
    fderiv ℝ (PDELibNextR49.ResidualDerivative.momentMap D) q h =
      fderiv ℝ (momentsZeroTrace D) q.1 h.1 := by
  have hd := ((PDELibNextR48.MomentC1.momentsZeroTrace_contDiffAt D hq).differentiableAt
    (by norm_num)).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜:=ℝ))
  exact congrArg (fun T => T h) hd.fderiv

/-- Quantitative original moving moments, including all geometric and load
directions. No derivative bound or moment differentiability is supplied. -/
theorem exists_moment_fderiv_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (q : PDELibNextR49.ResidualC1.Parameter), 0<q.1.1 →
      ∀ (h : PDELibNextR49.ResidualC1.Parameter) (u : zeroTrace D),
        ‖((fderiv ℝ (PDELibNextR49.ResidualDerivative.momentMap D) q) h) u‖≤
          (C/q.1.1)*‖h.1‖*‖u‖ := by
  obtain ⟨C,hC,hB⟩ := exists_geometry_moment_fderiv_bound
  refine ⟨C,hC,?_⟩
  intro D q hq h u
  rw [momentMap_fderiv_geometry D hq]
  calc
    _ ≤ ‖fderiv ℝ (momentsZeroTrace D) q.1 h.1‖*‖u‖ :=
      (fderiv ℝ (momentsZeroTrace D) q.1 h.1).le_opNorm u
    _ ≤ (‖fderiv ℝ (momentsZeroTrace D) q.1‖*‖h.1‖)*‖u‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℝ (momentsZeroTrace D) q.1).le_opNorm h.1) (norm_nonneg u)
    _ ≤ _ := by gcongr; exact hB D q.1 hq

end PDELibNextR51.WeightedMomentDerivative
