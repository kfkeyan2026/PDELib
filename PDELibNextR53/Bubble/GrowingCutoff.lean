import PDELibNextR36.Bubble.MixedGram
import PDELibNextR36.Bubble.LogDefectL1

/-!
# Growing logarithmic Jacobi tests in a fixed physical interior ball

Original private PDELib R53 proofs by OpenAI Codex (contributor cutoff_r53).
The cutoff is exactly the accepted R36 mixed test, with its actual negative
Jacobi residual. Its logarithmic width diverges while its physical support
remains inside a fixed ball. The accepted R36 polar-integral residual estimate
then makes the linear correction pairing o(scale) for actual O(scale) fields.
This does not assert the asymptotics of the nonlinear source pairing or the
vanishing of the three physical multipliers. Inherited Mathlib, PDELib and
DifferentialGeometry author and license notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PDELibNextR53.GrowingCutoff
open PDELibNextR36

/-- Width of the original logarithmic cutoff whose outer physical radius is r. -/
def width (r δ : ℝ) : ℝ := Real.log (r/(2*Real.exp 1*δ))

theorem width_pos {r δ : ℝ} (hδ : 0<δ)
    (hsmall : δ<r/(2*Real.exp 1)) : 0<width r δ := by
  apply Real.log_pos
  apply (one_lt_div (by positivity : 0<2*Real.exp 1*δ)).mpr
  have H := (lt_div_iff₀ (by positivity : 0<2*Real.exp 1)).mp hsmall
  nlinarith

/-- Exact radius equality, not merely a shrinking-support assumption. -/
theorem radius_eq {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) :
    (2*(δ*Real.exp 1))*Real.exp (width r δ)=r := by
  rw [width,Real.exp_log (by positivity : 0<r/(2*Real.exp 1*δ))]
  field_simp

theorem test_tsupport {r δ : ℝ} (hr : 0<r) (hδ : 0<δ)
    (hsmall : δ<r/(2*Real.exp 1)) (ξ : ℂ) (i : Fin 3) :
    tsupport (MixedGram.test δ (width r δ) ξ i) ⊆ closedBall ξ r := by
  have H := MixedGram.test_tsupport hδ (width_pos hδ hsmall) ξ i
  rwa [radius_eq hr hδ] at H

/-- The genuine logarithmic width diverges along positive scales tending to zero. -/
theorem width_tendsto_atTop {r : ℝ} (hr : 0<r) :
    Tendsto (width r) (𝓝[>] (0:ℝ)) atTop := by
  have H := (tendsto_inv_nhdsGT_zero :
    Tendsto (fun δ : ℝ=>δ⁻¹) (𝓝[>] (0:ℝ)) atTop).atTop_mul_const
      (by positivity : 0<r/(2*Real.exp 1))
  convert Real.tendsto_log_atTop.comp H using 1
  ext δ
  simp only [width,Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  congr 1
  ring

theorem inv_width_tendsto_zero {r : ℝ} (hr : 0<r) :
    Tendsto (fun δ=>(width r δ)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (width_tendsto_atTop hr)

/-- The original physical negative-Jacobi defect pairing, with growing width. -/
def pairing (r δ : ℝ) (ξ : ℂ) (i : Fin 3) (u : ℂ → ℝ) : ℝ :=
  ∫z,u z*LogDefectL1.cutDefect δ (2*(δ*Real.exp 1)) (width r δ) ξ i z

theorem innerRadius_le {δ : ℝ} (hδ : 0<δ) : δ≤2*(δ*Real.exp 1) := by
  have he := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
  nlinarith

theorem pairing_integrable {r δ : ℝ} (hδ : 0<δ)
    (hsmall : δ<r/(2*Real.exp 1)) (ξ : ℂ) (i : Fin 3)
    {u : ℂ → ℝ} {B : ℝ} (hu : Continuous u) (hb : ∀z,|u z|≤B) :
    Integrable (fun z=>u z*LogDefectL1.cutDefect δ
      (2*(δ*Real.exp 1)) (width r δ) ξ i z) :=
  LogDefectL1.pairing_integrable hδ (by positivity) (width_pos hδ hsmall) ξ i hu hb

/-- An actual O(scale) sup bound gives the physical O(scale / width) integral. -/
theorem pairing_bound {r δ K : ℝ} (hδ : 0<δ)
    (hsmall : δ<r/(2*Real.exp 1)) (hK : 0≤K) (ξ : ℂ) (i : Fin 3)
    {u : ℂ → ℝ} (hu : Continuous u) (hb : ∀z,|u z|≤K*δ) :
    |pairing r δ ξ i u|≤K*δ*LogDefectL1.defectConstant/(width r δ) :=
  LogDefectL1.pairing_bound hδ (innerRadius_le hδ) (width_pos hδ hsmall)
    (mul_nonneg hK hδ.le) ξ i hu hb

theorem normalized_pairing_bound {r δ K : ℝ} (hδ : 0<δ)
    (hsmall : δ<r/(2*Real.exp 1)) (hK : 0≤K) (ξ : ℂ) (i : Fin 3)
    {u : ℂ → ℝ} (hu : Continuous u) (hb : ∀z,|u z|≤K*δ) :
    |pairing r δ ξ i u/δ|≤K*LogDefectL1.defectConstant/(width r δ) := by
  rw [abs_div,abs_of_pos hδ]
  calc
    _ ≤ (K*δ*LogDefectL1.defectConstant/(width r δ))/δ :=
      div_le_div_of_nonneg_right (pairing_bound hδ hsmall hK ξ i hu hb) hδ.le
    _ = _ := by field_simp

/-- Arbitrary moving centres and actual fields: no target pairing limit is assumed.
The only field estimate is a uniform O(scale) bound. -/
theorem normalized_pairing_tendsto_zero {α : Type*} {l : Filter α}
    {r K : ℝ} (hr : 0<r) (hK : 0≤K) (δ : α → ℝ) (ξ : α → ℂ)
    (u : α → ℂ → ℝ) (i : Fin 3)
    (hδ : Tendsto δ l (𝓝[>] (0:ℝ)))
    (hu : ∀ᶠ x in l,Continuous (u x))
    (hb : ∀ᶠ x in l,∀z,|u x z|≤K*δ x) :
    Tendsto (fun x=>pairing r (δ x) (ξ x) i (u x)/(δ x)) l (𝓝 0) := by
  have H : Tendsto (fun x=>K*LogDefectL1.defectConstant/(width r (δ x))) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      ((inv_width_tendsto_zero hr).comp hδ).const_mul (K*LogDefectL1.defectConstant)
  apply squeeze_zero_norm' _ H
  have hp : ∀ᶠ x in l,0<δ x := hδ.eventually self_mem_nhdsWithin
  have hs : ∀ᶠ x in l,δ x<r/(2*Real.exp 1) :=
    hδ.eventually ((eventually_lt_nhds (by positivity : 0<r/(2*Real.exp 1))).filter_mono
      nhdsWithin_le_nhds)
  filter_upwards [hp,hs,hu,hb] with x hx hsx hux hbx
  simpa only [Real.norm_eq_abs] using normalized_pairing_bound hx hsx hK (ξ x) i hux hbx

end PDELibNextR53.GrowingCutoff
