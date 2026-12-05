module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import PDELib.External.HolomorphicAnosov.Analysis.Distribution.MollifierWeakConvergence

/-! # Local mollification of distributions / 分布的局部磨光

A prescribed unit-mass test kernel determines both the translated local tests
and the regularized distribution values. Weak convergence is tested against
each smooth compactly supported test on the open domain.
给定单位质量核后，局部核和磨光后的分布值均由库构造。 -/
@[expose] public noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

namespace PDELib.FunctionSpaces.DistributionMollification
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Centered smooth bump used for the canonical normalized kernel. -/
def unitBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

/-- The smooth bump with radii 1/2 and 1, normalized by its integral. -/
def unitKernel (m : ℕ) : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin m))) ℝ ⊤ :=
  ⟨(unitBump m).normed volume, (unitBump m).contDiff_normed, (unitBump m).hasCompactSupport_normed,
    Set.subset_univ _⟩

theorem unitKernel_nonneg (x : E) : 0 ≤ unitKernel m x := (unitBump m).nonneg_normed (μ := volume) x

theorem unitKernel_support :
    tsupport (unitKernel m : E → ℝ) ⊆ Metric.closedBall 0 1 := by
  change tsupport ((unitBump m).normed volume) ⊆ _
  rw [(unitBump m).tsupport_normed_eq]
  exact Set.Subset.rfl

theorem integral_unitKernel (m : ℕ) : ∫ x, unitKernel m x = 1 :=
  (unitBump m).integral_normed (μ := volume)

/-- Points where the translated ε-kernel stays inside the domain. -/
def interiorAt (U : Opens E) (ε : ℝ) : Set E :=
  {x | x ∈ U ∧ ENNReal.ofReal ε < Metric.infEDist x ((U : Set E)ᶜ)}

/-- A translated and scaled smooth kernel, bundled as a test on U. -/
def translatedTest (U : Opens E) (ρ : TestFunction (⊤ : Opens E) ℝ ⊤)
    (hsupp : tsupport (ρ : E → ℝ) ⊆ Metric.closedBall 0 1)
    (ε : ℝ) (hε : 0 < ε) (x : E) (hx : x ∈ interiorAt U ε) : TestFunction U ℂ ⊤ := by
  let f (y : E) : ℂ := (((ε⁻¹)^m : ℝ) : ℂ) * ((ρ (ε⁻¹ • (x-y)) : ℝ) : ℂ)
  have hball : tsupport f ⊆ Metric.closedBall x ε := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hρ : ρ (ε⁻¹ • (x-y)) ≠ 0 := by
      intro hz
      exact hy (by simp [f,hz])
    have h := hsupp (subset_tsupport _ hρ)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε)] at h
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hh : ‖x-y‖ / ε ≤ (1 : ℝ) := by simpa [div_eq_inv_mul] using h
    simpa using (div_le_iff₀ hε).mp hh
  refine ⟨f, contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (ρ.contDiff.comp ((contDiff_const.sub contDiff_id).const_smul ε⁻¹))), ?_, ?_⟩
  · exact (isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _) hball
  · intro y hy
    by_contra h
    have hd : edist x y ≤ ENNReal.ofReal ε := by
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (hball hy)
    exact hx.2.not_ge ((Metric.infEDist_le_edist_of_mem h).trans hd)

/-- Evaluation against a translated local test, extended by zero away from
the admissible region. -/
def value (U : Opens E) (T : TestFunction U ℂ ⊤ →L[ℂ] ℂ)
    (ρ : TestFunction (⊤ : Opens E) ℝ ⊤) (hsupp : tsupport (ρ : E → ℝ) ⊆ Metric.closedBall 0 1)
    (ε : ℝ) (hε : 0 < ε) (x : E) : ℂ := by
  classical
  exact if hx : x ∈ interiorAt U ε then T (translatedTest U ρ hsupp ε hε x hx) else 0

/-- Local mollification converges weakly to the original distribution, with no
symmetry assumption on the nonnegative kernel. 非负核无需关于原点对称。 -/
theorem tendsto_pairing (hm : 1 ≤ m) (U : Opens E) (T : TestFunction U ℂ ⊤ →L[ℂ] ℂ)
    (ρ : TestFunction (⊤ : Opens E) ℝ ⊤) (hρ : ∀ x, 0 ≤ ρ x)
    (hsupp : tsupport (ρ : E → ℝ) ⊆ Metric.closedBall 0 1) (hmass : ∫ x, ρ x = 1)
    (φ : TestFunction U ℂ ⊤) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      ∫ x in interiorAt U ε, value U T ρ hsupp ε hε x * φ x else 0) (𝓝[>] 0) (𝓝 (T φ)) := by
  apply PDELib.External.HolomorphicAnosov.Analysis.Distribution.distribution_mollifier_weak_convergence
    hm U T ρ hρ hsupp hmass (translatedTest U ρ hsupp) (value U T ρ hsupp) _ _ φ
  · intros
    rfl
  · intro ε hε x hx
    simp only [value, dite_eq_left (show x ∈ interiorAt U ε from hx)]

/-- The canonical local mollification converges on every test on every open
domain. 默认单位质量光滑核给出无需额外选择的分布逼近。 -/
theorem tendsto_unitKernel_pairing (hm : 1 ≤ m) (U : Opens E)
    (T : TestFunction U ℂ ⊤ →L[ℂ] ℂ) (φ : TestFunction U ℂ ⊤) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      ∫ x in interiorAt U ε, value U T (unitKernel m) unitKernel_support ε hε x * φ x else 0)
      (𝓝[>] 0) (𝓝 (T φ)) :=
  tendsto_pairing hm U T (unitKernel m) unitKernel_nonneg unitKernel_support (integral_unitKernel m) φ

end PDELib.FunctionSpaces.DistributionMollification
