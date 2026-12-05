module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Order.Compact

/-!
# Uniform quadratic coercivity on a compact parameter set

Pointwise positivity and quadratic homogeneity give a uniform positive lower
bound in finite dimension. The parameter set may be empty and the vector space
may have dimension zero. No completeness or positivity outside the parameter
set is assumed. The bilinear-form corollary uses the actual evaluation `B p v v`.

The interface was motivated by the positive homogeneous-family bounds in
`frenzymath/HolomorphicAnosov`, `Analysis/CompactPositiveLowerBound.lean`, at
commit `65f2b33a7309de661a8500e4642e5609a537a8ff`. This file is a new proof from
Mathlib APIs; it does not copy that repository's source. The present result uses
degree-two homogeneity and an arbitrary compact parameter set.
-/

public section

namespace PDELib.Analysis.CompactCoercivity

variable {P V : Type*} [TopologicalSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous positive quadratic-homogeneous family on a compact parameter
set has a uniform coercivity constant. No bilinear representation is required. -/
theorem exists_uniform_quadratic_lower_bound
    {K : Set P} (hK : IsCompact K) (q : P → V → ℝ)
    (hq : ContinuousOn (Function.uncurry q) (K ×ˢ Set.univ))
    (hpos : ∀ p ∈ K, ∀ v : V, v ≠ 0 → 0 < q p v)
    (hhom : ∀ p ∈ K, ∀ (c : ℝ) (v : V), q p (c • v) = c ^ 2 * q p v) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, ∀ v : V, m * ‖v‖ ^ 2 ≤ q p v := by
  have hcompact : IsCompact (K ×ˢ Metric.sphere (0 : V) 1) :=
    hK.prod (isCompact_sphere (0 : V) 1)
  have hcontinuous : ContinuousOn (Function.uncurry q)
      (K ×ˢ Metric.sphere (0 : V) 1) :=
    hq.mono (by intro z hz; exact ⟨hz.1, Set.mem_univ _⟩)
  obtain ⟨m, hm, hmin⟩ := hcompact.exists_forall_le' hcontinuous
    (fun z hz => hpos z.1 hz.1 z.2 (by
      intro he
      simpa [he] using hz.2))
  refine ⟨m, hm, ?_⟩
  intro p hp v
  by_cases hv : v = 0
  · have hzero : q p 0 = 0 := by simpa using hhom p hp 0 0
    simp [hv, hzero]
  · have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
      simp [norm_smul, hv]
    have hnormalized := hmin (p, ‖v‖⁻¹ • v) ⟨hp, hunit⟩
    change m ≤ q p (‖v‖⁻¹ • v) at hnormalized
    rw [hhom p hp, inv_pow, mul_comm, ← div_eq_mul_inv] at hnormalized
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)).mp hnormalized

/-- Pointwise positive continuous bilinear forms have one uniform ellipticity
constant on a compact parameter set. Symmetry is not needed for this bound. -/
theorem exists_uniform_bilinear_coercivity
    {K : Set P} (hK : IsCompact K) (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ContinuousOn B K)
    (hpos : ∀ p ∈ K, ∀ v : V, v ≠ 0 → 0 < B p v v) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, ∀ v : V, m * ‖v‖ ^ 2 ≤ B p v v := by
  have hparameter : ContinuousOn (fun z : P × V => B z.1) (K ×ˢ Set.univ) :=
    hB.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  apply exists_uniform_quadratic_lower_bound hK (fun p v => B p v v)
    ((hparameter.clm_apply continuous_snd.continuousOn).clm_apply
      continuous_snd.continuousOn) hpos
  intro p _ c v
  simp [map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]

end PDELib.Analysis.CompactCoercivity
