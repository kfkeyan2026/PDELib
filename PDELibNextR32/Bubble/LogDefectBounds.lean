import PDELibNextR32.Bubble.LogDefect
import PDELibNextR32.Bubble.LogLaplacian
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Uniform critical quadratic-weight bounds for actual logarithmic Jacobi errors

Original private PDELib R32 proofs by OpenAI Codex (contributor log_defect_r32).
The first and second derivative constants are established for Mathlib's fixed
smooth transition in LogLaplacian. Both differentiated product terms are
estimated for the actual Liouville modes; no defect estimate is supplied as
an input. The positive weight is δ²+|z−ξ|², and the norm is the genuine supremum
norm of an actual bounded continuous function on the whole plane. This is a
critical quadratic weight. It is not asserted to be any stronger weighted
source space required by a future uniform inverse theorem.
Preserve Mathlib, PDELib and DifferentialGeometry authors/license notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology BoundedContinuousFunction
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR32.LogDefectBounds
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR31.LogJacobi (cutoff)
open LogDefect (defect)
open LogLaplacian (firstBound secondBound firstBound_nonneg secondBound_nonneg)

/-- One actual profile constant bound, independent of bubble scale and centre. -/
def errorBound (T : ℝ) : ℝ := 2*secondBound/T^2+40*firstBound/T

theorem errorBound_nonneg {T : ℝ} (hT : 0<T) : 0≤errorBound T := by
  have h1 := firstBound_nonneg
  have h2 := secondBound_nonneg
  unfold errorBound
  positivity

/-- The positive critical quadratic weight controls the actual PDE defect
uniformly over the whole plane, for every physical scale and centre. -/
theorem critical_weight_bound {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ z : ℂ) (i : Fin 3) :
    (δ^2+‖z-ξ‖^2)*|defect δ T ξ i z|≤errorBound T := by
  by_cases hz : ‖z-ξ‖<δ*Real.exp 1
  · rw [LogDefect.defect_zero_inner hδ hT ξ i hz,abs_zero,mul_zero]
    exact errorBound_nonneg hT
  · have hr : δ≤‖z-ξ‖ := by
      have he : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
      have hlarge : δ*Real.exp 1≤‖z-ξ‖ := le_of_not_gt hz
      nlinarith
    have hp : 0<‖z-ξ‖ := hδ.trans_le hr
    have hn : z≠ξ := sub_ne_zero.mp (norm_ne_zero_iff.mp hp.ne')
    have hfirst := firstBound_nonneg
    have hc : ‖fderiv ℝ (cutoff δ T ξ) z‖≤firstBound/(T*‖z-ξ‖) :=
      LogLaplacian.cutoff_fderiv_norm_bound (by positivity) hT ξ z hn
    have hl : |Laplacian.laplacian (cutoff δ T ξ) z|≤secondBound/(T^2*‖z-ξ‖^2) :=
      LogLaplacian.cutoff_laplacian_bound (by positivity) hT ξ z hn
    have hj := LogDefect.jacobi_gradient_tail hδ ξ z i hr
    have hd : |defect δ T ξ i z|≤secondBound/(T^2*‖z-ξ‖^2)+
        2*(firstBound/(T*‖z-ξ‖))*(10/‖z-ξ‖) := by
      apply (LogDefect.defect_abs_le_derivatives hδ hT ξ z i).trans
      have hmul := mul_le_mul hc hj (norm_nonneg _) (by positivity : 0≤firstBound/(T*‖z-ξ‖))
      nlinarith
    have hs : δ^2+‖z-ξ‖^2≤2*‖z-ξ‖^2 := by
      have hh := (sq_le_sq₀ hδ.le hp.le).mpr hr
      linarith
    calc
      _ ≤ (2*‖z-ξ‖^2)*|defect δ T ξ i z| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ (2*‖z-ξ‖^2)*(secondBound/(T^2*‖z-ξ‖^2)+
          2*(firstBound/(T*‖z-ξ‖))*(10/‖z-ξ‖)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = errorBound T := by
        unfold errorBound
        field_simp; ring

/-- The critical weighted error is a real continuous, bounded physical field. -/
def weightedDefect {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => (δ^2+‖z-ξ‖^2)*defect δ T ξ i z)
    ((continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)).mul
      (LogDefect.defect_smooth hδ hT ξ i).continuous)
    (errorBound T) (fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤δ^2+‖z-ξ‖^2)]
      exact critical_weight_bound hδ hT ξ z i)

@[simp] theorem weightedDefect_apply {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ z : ℂ) (i : Fin 3) :
    weightedDefect hδ hT ξ i z=(δ^2+‖z-ξ‖^2)*defect δ T ξ i z := rfl

theorem weightedDefect_norm_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) : ‖weightedDefect hδ hT ξ i‖≤errorBound T := by
  apply (BoundedContinuousFunction.norm_le (errorBound_nonneg hT)).mpr
  intro z
  rw [weightedDefect_apply,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0≤δ^2+‖z-ξ‖^2)]
  exact critical_weight_bound hδ hT ξ z i

/-- Uniform-in-space error control along arbitrary diverging logarithmic widths. -/
theorem errorBound_tendsto_zero {α : Type*} {l : Filter α} (T : α→ℝ)
    (hlim : Tendsto T l atTop) : Tendsto (fun a => errorBound (T a)) l (𝓝 0) := by
  have h : Tendsto (fun a => (T a)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hlim
  have h1 := h.pow 2
  have hh : Tendsto (fun a => (2*secondBound)*((T a)⁻¹)^2+(40*firstBound)*(T a)⁻¹)
      l (𝓝 ((2*secondBound)*(0:ℝ)^2+(40*firstBound)*0)) :=
    (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h)
  convert hh using 1
  · ext a
    simp only [errorBound,div_eq_mul_inv,inv_pow]
  · simp

/-- The actual bounded-continuous weighted PDE defects tend to zero in norm,
allowing an arbitrary positive scale path and arbitrary moving centres. -/
theorem weightedDefect_tendsto_zero {α : Type*} {l : Filter α}
    (δ T : α→ℝ) (ξ : α→ℂ) (hδ : ∀ a,0<δ a) (hT : ∀ a,0<T a)
    (hlim : Tendsto T l atTop) (i : Fin 3) :
    Tendsto (fun a => weightedDefect (hδ a) (hT a) (ξ a) i) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun a => norm_nonneg _) (fun a => weightedDefect_norm_le (hδ a) (hT a) (ξ a) i)
    (errorBound_tendsto_zero T hlim)

end PDELibNextR32.LogDefectBounds
