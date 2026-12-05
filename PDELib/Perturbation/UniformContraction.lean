module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuity of fixed points with a uniform contraction constant

Independently authored from Mathlib's metric contraction estimates. The interface
topic was suggested by HolomorphicAnosov's continuous-fixed-point development;
no code or proof from that repository is copied.

The fixed points are explicit inputs. These results prove stability and continuity,
not existence. Completeness is unnecessary once the fixed points are supplied.
A common invariant closed ball may be used as the metric subtype.
-/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace PDELib.Perturbation.UniformContraction

variable {P E : Type*} [TopologicalSpace P] [MetricSpace E] {K : ℝ≥0}

/-- Pointwise perturbation bound: only the perturbation at the second fixed point
is needed. The second map does not itself need to be contracting. -/
theorem fixedPoint_dist_le {T S : E → E} {u v : E}
    (hT : ContractingWith K T) (hu : Function.IsFixedPt T u)
    (hv : Function.IsFixedPt S v) :
    dist u v ≤ dist (T v) (S v) / (1 - (K : ℝ)) := by
  calc
    dist u v = dist v u := dist_comm _ _
    _ ≤ dist v (T v) / (1 - (K : ℝ)) := hT.dist_le_of_fixedPoint v hu
    _ = dist (T v) (S v) / (1 - (K : ℝ)) := by rw [hv.eq, dist_comm]

/-- Equivalent denominator-free stability estimate. -/
theorem one_sub_mul_fixedPoint_dist_le {T S : E → E} {u v : E}
    (hT : ContractingWith K T) (hu : Function.IsFixedPt T u)
    (hv : Function.IsFixedPt S v) :
    (1 - (K : ℝ)) * dist u v ≤ dist (T v) (S v) := by
  have h := (le_div_iff₀ hT.one_sub_K_pos).mp (fixedPoint_dist_le hT hu hv)
  simpa only [mul_comm] using h

/-- Uniform contraction and parameter continuity at the base fixed point imply
continuity of the supplied family of fixed points. -/
theorem fixedPoints_continuousAt {T : P → E → E} {u : P → E} {p : P}
    (hT : ∀ q, ContractingWith K (T q))
    (hfix : ∀ q, Function.IsFixedPt (T q) (u q))
    (hparam : ContinuousAt (fun q => T q (u p)) p) : ContinuousAt u p := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun q => dist (T q (u p)) (T p (u p)) / (1 - (K : ℝ)))
      (𝓝 p) (𝓝 0) := by
    simpa only [dist_self, zero_div] using
      (hparam.tendsto.dist (tendsto_const_nhds (x := T p (u p)))).div_const (1 - (K : ℝ))
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun q => fixedPoint_dist_le (hT q) (hfix q) (hfix p)) hlim

theorem fixedPoints_continuous {T : P → E → E} {u : P → E}
    (hT : ∀ q, ContractingWith K (T q))
    (hfix : ∀ q, Function.IsFixedPt (T q) (u q))
    (hparam : ∀ p, ContinuousAt (fun q => T q (u p)) p) : Continuous u :=
  continuous_iff_continuousAt.mpr fun p => fixedPoints_continuousAt hT hfix (hparam p)

/-- An interface with the uniform Lipschitz bound and `K < 1` displayed separately. -/
theorem fixedPoints_continuousAt_of_lipschitz {T : P → E → E} {u : P → E} {p : P}
    (hK : K < 1) (hT : ∀ q, LipschitzWith K (T q))
    (hfix : ∀ q, Function.IsFixedPt (T q) (u q))
    (hparam : ContinuousAt (fun q => T q (u p)) p) : ContinuousAt u p :=
  fixedPoints_continuousAt (fun q => ⟨hK, hT q⟩) hfix hparam

end PDELib.Perturbation.UniformContraction
