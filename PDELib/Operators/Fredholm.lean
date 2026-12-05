module

/-
Extracted for PDELib from MultiPeak/Prior/Planar1011/CompactInverse.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/- Original theorem and proof extracted unchanged from Planar1011
LinearBorderedFredholm.lean. See inventory/sources.tsv. -/
set_option autoImplicit false
noncomputable section
namespace PDELib.Operators.Fredholm
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem compact_fixed_point_inverse [CompleteSpace X] (T : X →L[ℝ] X)
    (hT : IsCompactOperator T) (hker : ∀x,T x=x → x=0) :
    Function.Bijective (fun x => x-T x) := by
  rcases hT.hasEigenvalue_or_mem_resolventSet (by norm_num : (1:ℝ)≠0) with he | hr
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have hh : T x=x := by simpa using hx.apply_eq_smul
    exact False.elim (hx.2 (hker x hh))
  · rw [spectrum.mem_resolventSet_iff,ContinuousLinearMap.isUnit_iff_bijective] at hr
    rw [map_one] at hr
    exact hr


end PDELib.Operators.Fredholm
