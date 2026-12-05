module

public import PDELib.FunctionSpaces.WeakDerivative.Identity
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration by parts for two bounded, integrable weak representatives with
integrable first derivatives, on all of Euclidean space. A common symmetric
smooth kernel gives an exact double-integral identity. Almost-everywhere
mollifier convergence passes the identity to the original representatives. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology Convolution
namespace PDELib.FunctionSpaces.Sobolev.BoundedWeakPairing
open PDELib.FunctionSpaces.WeakDerivative
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "conv" => ContinuousLinearMap.lsmul ℝ ℝ

private theorem swap_kernel {f g K : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous K) (hK : HasCompactSupport K) :
    (∫ x, f x * ∫ y, g y * K (x-y)) = ∫ y, g y * ∫ x, f x * K (x-y) := by
  obtain ⟨M,hM⟩ := hc.bounded_above_of_compact_support hK
  have hI : Integrable (Function.uncurry (fun x y => f x * (g y * K (x-y)))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun z : E × E => K (z.1-z.2)) (volume.prod volume) :=
      (hc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    change Integrable (fun z : E × E => f z.1 * (g z.2 * K (z.1-z.2))) _
    simpa only [mul_assoc] using (hf.mul_prod hg).mul_bdd hmeas
      (Eventually.of_forall (fun z : E × E => hM (z.1-z.2)))
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hI]
  exact integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae
    (Eventually.of_forall fun x => by ring))

private def bump (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨(1 / ((n:ℝ)+1))/2, 1 / ((n:ℝ)+1), by positivity, half_lt_self (by positivity)⟩

private def moll (n : ℕ) (g : E → ℝ) : E → ℝ := ((bump n).normed volume ⋆[conv,volume] g)

private theorem moll_eq (n : ℕ) (g : E → ℝ) (x : E) :
    moll n g x = ∫ y, g y * (bump n).normed volume (x-y) := by
  simp only [moll, convolution_eq_swap, lsmul_apply, smul_eq_mul, mul_comm]

private theorem moll_bound {g : E → ℝ} {B : ℝ}
    (hB : ∀ᵐ y, |g y| ≤ B) (n : ℕ) (x : E) : |moll n g x| ≤ B := by
  let K := (bump n : ContDiffBump (0:E)).normed volume
  have hnn (z : E) : 0 ≤ K z := (bump n).nonneg_normed _
  have hki : Integrable (fun y : E => K (x-y)) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable (bump n).integrable_normed
  have hkone : (∫ y, K (x-y)) = 1 := by
    rw [integral_sub_left_eq_self]
    exact (bump n).integral_normed
  rw [moll_eq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, B * K (x-y) := norm_integral_le_of_norm_le (hki.const_mul _) (by
      filter_upwards [hB] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hnn _)]
      exact mul_le_mul_of_nonneg_right hy (hnn _))
    _ = B := by rw [integral_const_mul,hkone,mul_one]

private theorem moll_test_limit {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    {B : ℝ} (hB : ∀ᵐ x, |g x| ≤ B) :
    Tendsto (fun n => ∫ x, f x * moll n g x) atTop (𝓝 (∫ x, f x * g x)) := by
  have ha : ∀ᵐ x, Tendsto (fun n => moll n g x) atTop (𝓝 (g x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n => by dsimp [bump]; linarith
    · exact hg.locallyIntegrable
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * B)
  · intro n
    have hc : Continuous (moll n g) := HasCompactSupport.continuous_convolution_left conv
      (bump n).hasCompactSupport_normed ((bump n).contDiff_normed (n := (⊤ : ℕ∞))).continuous hg.locallyIntegrable
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · exact hf.norm.mul_const B
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (moll_bound hB n x) (norm_nonneg _)
  · filter_upwards [ha] with x hx using tendsto_const_nhds.mul hx

private theorem moll_pair {i : Fin d} {f g F G : E → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hF : Integrable F) (hG : Integrable G)
    (hf' : WeakPartialIdentity i F f univ) (hg' : WeakPartialIdentity i G g univ) (n : ℕ) :
    (∫ x, F x * moll n g x) = -(∫ y, G y * moll n f y) := by
  let K := (bump n : ContDiffBump (0:E)).normed volume
  let v := EuclideanSpace.single i (1:ℝ)
  let D (z : E) : ℝ := fderiv ℝ K z v
  have hKS : ContDiff ℝ (⊤ : ℕ∞) K := (bump n).contDiff_normed
  have hKC : HasCompactSupport K := (bump n).hasCompactSupport_normed
  have hD : Continuous D := (hKS.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDC : HasCompactSupport D := (hKC.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    apply subset_tsupport
    intro hzero
    exact hz (by simp [D,hzero]))
  have left (y : E) : (∫ x, F x * K (x-y)) = -(∫ x, f x * D (x-y)) := by
    have hc : HasCompactSupport (fun x => K (x-y)) := hKC.comp_homeomorph (Homeomorph.subRight y)
    have hh := hf' (fun x => K (x-y)) (hKS.comp (contDiff_id.sub contDiff_const)) hc (subset_univ _)
    simp only [setIntegral_univ, fderiv_comp_sub] at hh
    linarith
  have right (x : E) : (∫ y, g y * D (x-y)) = ∫ y, G y * K (x-y) := by
    have hc : HasCompactSupport (fun y => K (x-y)) := hKC.comp_homeomorph (Homeomorph.subLeft x)
    have hh := hg' (fun y => K (x-y)) (hKS.comp (contDiff_const.sub contDiff_id)) hc (subset_univ _)
    have he (y : E) : fderiv ℝ (fun t => K (x-t)) y v = -D (x-y) := by
      have ht : HasFDerivAt (fun t : E => x-t) (-(ContinuousLinearMap.id ℝ E)) y := by
        simpa using (hasFDerivAt_id y).const_sub x
      have hh := (hKS.differentiable (by simp) (x-y)).hasFDerivAt.comp y ht
      change fderiv ℝ (K ∘ (fun t : E => x-t)) y v = _
      rw [hh.fderiv]; simp [D]
    simp only [setIntegral_univ] at hh
    change (∫ y, g y * fderiv ℝ (fun t => K (x-t)) y v) = _ at hh
    simpa only [he, mul_neg, integral_neg, neg_inj] using hh
  have Keven (y x : E) : K (x-y) = K (y-x) := by
    simpa only [neg_sub] using ((bump n : ContDiffBump (0:E)).normed_neg (μ := volume) (y-x))
  calc
    _ = ∫ y, g y * ∫ x, F x * K (x-y) := by
      simp_rw [moll_eq]; exact swap_kernel hF hg hKS.continuous hKC
    _ = -(∫ y, g y * ∫ x, f x * D (x-y)) := by simp_rw [left,mul_neg,integral_neg]
    _ = -(∫ x, f x * ∫ y, g y * D (x-y)) := congrArg Neg.neg (swap_kernel hf hg hD hDC).symm
    _ = -(∫ x, f x * ∫ y, G y * K (x-y)) := by simp_rw [right]
    _ = -(∫ y, G y * ∫ x, f x * K (x-y)) := congrArg Neg.neg (swap_kernel hf hG hKS.continuous hKC)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [moll_eq]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => congrArg (fun z => f x * z) (Keven y x))

/-- Integration by parts for two (not necessarily smooth) bounded weak
representatives whose values and indicated partial derivatives are integrable. -/
theorem integral_by_parts {i : Fin d} {f g F G : E → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hF : Integrable F) (hG : Integrable G)
    {A B : ℝ} (hfB : ∀ᵐ x, |f x| ≤ A) (hgB : ∀ᵐ x, |g x| ≤ B)
    (hf' : WeakPartialIdentity i F f univ) (hg' : WeakPartialIdentity i G g univ) :
    (∫ x, F x * g x) = -(∫ x, G x * f x) := by
  apply tendsto_nhds_unique (moll_test_limit hF hg hgB)
  exact ((moll_test_limit hG hf hfB).neg).congr (fun n => (moll_pair hf hg hF hG hf' hg' n).symm)

end PDELib.FunctionSpaces.Sobolev.BoundedWeakPairing
