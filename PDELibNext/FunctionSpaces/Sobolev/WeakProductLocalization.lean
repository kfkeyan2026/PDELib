module

public import PDELib.FunctionSpaces.Sobolev.Local
public import PDELib.External.DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Compact localization of weak partial derivatives, extended to the full
Euclidean space. The multiplier is smooth; the function being localized
only has its stated weak regularity. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PDELib.FunctionSpaces.Sobolev.WeakProductLocalization
open PDELib.FunctionSpaces.WeakDerivative
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An interior compactly supported pair of representatives and weak partial
derivatives already satisfies the same weak identity on all of Euclidean space. -/
theorem extend_identity {i : Fin d} {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hsub : K ⊆ Ω) {f F : E → ℝ}
    (hf : ∀ x ∉ K, f x = 0) (hF : ∀ x ∉ K, F x = 0)
    (hw : WeakPartialIdentity i F f Ω) : WeakPartialIdentity i F f univ := by
  obtain ⟨χ,hχ,hc,h1,hχΩ,_⟩ :=
    PDELib.External.DifferentialGeometry.Analysis.exists_bump_compact hK hΩ hsub
  intro ψ hψ _ _
  let η (x : E) := χ x * ψ x
  have hχnear (x : E) (hx : x ∈ K) : η =ᶠ[𝓝 x] ψ := by
    have hlocal : χ =ᶠ[𝓝 x] 1 := h1.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [hlocal] with y hy
    simp [η,hy]
  have hs : tsupport η ⊆ Ω := (tsupport_mul_subset_left (f := χ) (g := ψ)).trans hχΩ
  have h := hw η (hχ.mul hψ) (hc.mul_right) hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ω) (fun x hx => by rw [hf x (fun h => hx (hsub h)),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ω) (fun x hx => by rw [hF x (fun h => hx (hsub h)),zero_mul])] at h
  simp only [setIntegral_univ]
  calc
    _ = ∫ x, f x * fderiv ℝ η x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [(hχnear x hx).fderiv_eq]
      · simp [hf x hx]
    _ = _ := h
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [(hχnear x hx).eq_of_nhds]
      · simp [hF x hx]

/-- Multiplication by an interior compact test gives an integrable global
function even when its representative is only locally integrable in Ω. -/
theorem integrable_test {Ω : Set E} {f η : E → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hη : Continuous η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    Integrable (fun x => η x * f x) := by
  have hi := (hf.integrableOn_compact_subset hs hc).continuousOn_mul hη.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).mp hi
  intro x hx
  apply subset_tsupport
  intro hz
  exact hx (by simp [hz])

/-- Localize a bounded Sobolev representative, obtaining a global integrable
weak pair and a global essential bound on the value. -/
theorem compact_pair {i : Fin d} {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} {f : E → ℝ}
    (w : W1pWitness p f Ω) {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ᵐ x ∂volume.restrict Ω, |f x| ≤ A) :
    let g := fun x => η x * f x
    let G := fun x => η x * w.weakGrad x i + fderiv ℝ η x (EuclideanSpace.single i 1) * f x
    Integrable g ∧ Integrable G ∧ (∃ B : ℝ, ∀ᵐ x, |g x| ≤ B) ∧ WeakPartialIdentity i G g univ := by
  let D (x : E) := fderiv ℝ η x (EuclideanSpace.single i 1)
  have hd : tsupport D ⊆ tsupport η := tsupport_fderiv_apply_subset ℝ _
  have hdc : HasCompactSupport D := hc.of_isClosed_subset (isClosed_tsupport _) hd
  have hdcont : Continuous D := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have wf := w.hasWeakPartialOn i
  refine ⟨integrable_test wf.function_locallyIntegrableOn hη.continuous hc hs, ?_, ?_, ?_⟩
  · exact (integrable_test wf.derivative_locallyIntegrableOn hη.continuous hc hs).add
      (integrable_test wf.function_locallyIntegrableOn hdcont hdc (hd.trans hs))
  · obtain ⟨M,hM⟩ := hη.continuous.bounded_above_of_compact_support hc
    refine ⟨M*A,?_⟩
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hf] with x hx
    by_cases h : x ∈ Ω
    · rw [abs_mul]
      exact mul_le_mul (hM _) (hx h) (abs_nonneg _) ((norm_nonneg (η 0)).trans (hM 0))
    · have hz := image_eq_zero_of_notMem_tsupport (f := η) (fun hx => h (hs hx))
      simp only [hz,zero_mul,abs_zero]
      exact mul_nonneg ((norm_nonneg (η 0)).trans (hM 0)) hA
  · apply extend_identity hΩ hc hs
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
      simp
    · exact (w.isWeakGrad i).mul_smooth hΩ hη (w.memLp.locallyIntegrable w.one_le)
        ((w.weakGrad_component_memLp i).locallyIntegrable w.one_le)

end PDELib.FunctionSpaces.Sobolev.WeakProductLocalization
