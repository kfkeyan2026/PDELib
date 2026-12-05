import PDELibNextR9.Coupled.IntervalGreen
import Mathlib.Topology.Piecewise

/-!
# Actual Dirichlet inversion of boundary-weighted sources

Original private PDELib R9 proofs, 2026. Mathlib's contributors and R8's
background-relative spaces are gratefully acknowledged. A source with bounded
continuous quotient by U^q, U=x(1-x), q>0, is extended continuously by zero.
The actual Green operator then maps it into the U-weighted solution space.
This includes sublinear 0<q<1 without a uniform lower bound for U. It is a
one-dimensional PDE bridge, not a concentrating system existence theorem.
-/
noncomputable section
open Real Set Filter BoundedContinuousFunction
open scoped Topology
namespace PDELibNextR9.Coupled.WeightedDirichlet
open PDELibNextR8.Coupled.SpatialWeight
open PDELibNextR9.Coupled.IntervalGreen

/-- Zero extension of an actual source field. -/
def extension {q : ℝ} (f : Space (power background q)) (x : ℝ) : ℝ :=
  if h : x∈Interval then value f ⟨x,h⟩ else 0

theorem extension_interior {q : ℝ} (f : Space (power background q)) (x : Interval) :
    extension f x=value f x := by simp [extension,x.property]

theorem extension_exterior {q : ℝ} (f : Space (power background q)) {x : ℝ}
    (hx : x∉Interval) : extension f x=0 := by simp [extension,hx]

/-- A continuous majorant also controls the values at the two endpoints. -/
def envelope (q x : ℝ) : ℝ := (max 0 (x*(1-x)))^q

theorem envelope_continuous {q : ℝ} (hq : 0<q) : Continuous (envelope q) :=
  (Real.continuous_rpow_const hq.le).comp
    (continuous_const.max (continuous_id.mul (continuous_const.sub continuous_id)))

theorem extension_bound {q : ℝ} (f : Space (power background q)) (x : ℝ) :
    ‖extension f x‖≤envelope q x*‖f‖ := by
  by_cases hx : x∈Interval
  · rw [extension_interior f ⟨x,hx⟩,Real.norm_eq_abs]
    simpa only [power,background,envelope,max_eq_right (mul_pos hx.1 (sub_pos.mpr hx.2)).le]
      using pointwise_bound f ⟨x,hx⟩
  · rw [extension_exterior f hx,norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (norm_nonneg _)

theorem extension_tendsto_endpoint {q : ℝ} (hq : 0<q)
    (f : Space (power background q)) {a : ℝ} (ha : a=0 ∨ a=1) :
    Tendsto (extension f) (𝓝 a) (𝓝 0) := by
  apply squeeze_zero_norm (extension_bound f)
  have hc : Continuous (fun x => envelope q x*‖f‖) := (envelope_continuous hq).mul continuous_const
  have H := hc.tendsto a
  rcases ha with rfl | rfl <;> simpa [Pi.mul_apply,envelope,Real.zero_rpow hq.ne'] using H

theorem extension_continuous {q : ℝ} (hq : 0<q)
    (f : Space (power background q)) : Continuous (extension f) := by
  have hf : ContinuousOn (extension f) Interval := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Interval.domRestrict (extension f)=value f := funext (extension_interior f)
    rw [heq]
    exact continuous_value f
  have he : Continuous (fun x : ℝ => if x∈Interval then extension f x else 0) := by
    apply continuous_if'
    · intro a ha
      have ha' : a=0 ∨ a=1 := by
        change a∈frontier (Ioo (0:ℝ) 1) at ha
        simpa only [frontier_Ioo (show (0:ℝ)<1 by norm_num),mem_insert_iff,mem_singleton_iff] using ha
      have han : a∉Interval := by rcases ha' with rfl | rfl <;> simp [Interval]
      simp only [ite_eq_right han]
      exact (extension_tendsto_endpoint hq f ha').mono_left nhdsWithin_le_nhds
    · intro a ha
      have han : a∉Interval := by
        have ha' : a=0 ∨ a=1 := by
          change a∈frontier (Ioo (0:ℝ) 1) at ha
          simpa only [frontier_Ioo (show (0:ℝ)<1 by norm_num),mem_insert_iff,mem_singleton_iff] using ha
        rcases ha' with rfl | rfl <;> simp [Interval]
      simp only [ite_eq_right han]
      exact tendsto_const_nhds
    · exact hf
    · exact continuousOn_const
  convert he using 1
  funext x
  by_cases hx : x∈Interval <;> simp [hx,extension_exterior f]

theorem envelope_le_one {q : ℝ} (hq : 0<q) (x : ℝ) : envelope q x≤1 := by
  apply Real.rpow_le_one (le_max_left _ _)
  · apply max_le (by norm_num)
    nlinarith [sq_nonneg (x-1/2)]
  · exact hq.le

def boundedExtension {q : ℝ} (hq : 0<q) (f : Space (power background q)) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (extension f)
    (extension_continuous hq f) ‖f‖ (fun x => (extension_bound f x).trans
      (by simpa using mul_le_mul_of_nonneg_right (envelope_le_one hq x) (norm_nonneg f)))

theorem boundedExtension_norm {q : ℝ} (hq : 0<q) (f : Space (power background q)) :
    ‖boundedExtension hq f‖≤‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  exact (extension_bound f x).trans
    (by simpa using mul_le_mul_of_nonneg_right (envelope_le_one hq x) (norm_nonneg f))

/-- Continuous zero extension is constructed, rather than assumed. -/
def extensionMap {q : ℝ} (hq : 0<q) : Space (power background q) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := boundedExtension hq
      map_add' := fun f g => by
        apply BoundedContinuousFunction.ext
        intro x
        change extension (f+g) x=extension f x+extension g x
        by_cases hx : x∈Interval
        · simp [extension,hx,value]; rfl
        · simp [extension,hx]
      map_smul' := fun c f => by
        apply BoundedContinuousFunction.ext
        intro x
        change extension (c • f) x=c*extension f x
        by_cases hx : x∈Interval
        · simp [extension,hx,value]; rfl
        · simp [extension,hx] }
    1 (fun f => by
      change ‖boundedExtension hq f‖≤1*‖f‖
      simpa using boundedExtension_norm hq f)

/-- The Green solution as a global classical function, restricted to the
interval when interpreting its physical Dirichlet equation. -/
def solution {q : ℝ} (hq : 0<q) (f : Space (power background q)) : ℝ → ℝ :=
  green (boundedExtension hq f)

/-- An actual elliptic inverse from U^q-weighted residuals into U-weighted
solutions. In particular the construction applies when 0<q<1. -/
def inverse {q : ℝ} (hq : 0<q) : Space (power background q) →L[ℝ] Space background :=
  IntervalGreen.inverse.comp (extensionMap hq)

theorem inverse_bound {q : ℝ} (hq : 0<q) (f : Space (power background q)) :
    ‖inverse hq f‖≤‖f‖/2 :=
  (norm_weightedSolution (boundedExtension hq f)).trans
    (div_le_div_of_nonneg_right (boundedExtension_norm hq f) (by norm_num))

theorem inverse_norm {q : ℝ} (hq : 0<q) : ‖inverse hq‖≤1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa [div_eq_mul_inv,mul_comm] using inverse_bound hq f

theorem physical_solution {q : ℝ} (hq : 0<q) (f : Space (power background q)) (x : Interval) :
    value (inverse hq f) x=solution hq f x := IntervalGreen.physical_solution _ x

theorem equation {q : ℝ} (hq : 0<q) (f : Space (power background q)) (x : Interval) :
    -deriv (deriv (solution hq f)) x=value f x := by
  rw [solution,IntervalGreen.equation (boundedExtension hq f).continuous]
  exact extension_interior f x

@[simp] theorem trace_zero {q : ℝ} (hq : 0<q) (f : Space (power background q)) :
    solution hq f 0=0 := IntervalGreen.trace_zero _

@[simp] theorem trace_one {q : ℝ} (hq : 0<q) (f : Space (power background q)) :
    solution hq f 1=0 := IntervalGreen.trace_one _

end PDELibNextR9.Coupled.WeightedDirichlet
