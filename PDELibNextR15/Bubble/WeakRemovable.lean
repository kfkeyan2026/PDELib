import PDELibNextR15.Bubble.WeakRemovableEstimate

/-!
# Removal of a zero-valued continuous center in a planar weak PDE

Original private PDELib R15 proofs by OpenAI Codex, 2026. The missing test at
the center is recovered from actual constructed cutoffs and actual integral
estimates. Two genuine scalar limits first shrink the cutoff disk and then
the center amplitude. No removable-singularity assertion is an assumption.
The coefficients need only be continuous on the open physical set. Preserve
all inherited author notices and the commissioning researcher's private scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.WeakRemovable
open WeakRemovableBasic WeakRemovableEstimate CenterCutoff

/-- The true compact-test residual vanishes even when the test contains the
center. Only the already known punctured weak equation is supplied. -/
theorem residual_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {ξ : ℂ} (hξ : ξ∈Ω)
    {u V g : ℂ → ℝ} (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω)
    (hg : ContinuousOn g Ω) (hu0 : u ξ=0)
    (hw : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Ω →
      ξ∉tsupport f → (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    WeakRemovableBasic.residual u V g f=0 := by
  obtain ⟨K₀,hK₀⟩ := (density_compact u V g hc).exists_bound_of_continuous
    (density_continuous hΩ hu hV hg hf hs)
  let K := max 0 K₀
  have hK : 0≤K := le_max_left _ _
  have hq (x : ℂ) : |density u V g f x|≤K := by
    have HB : |density u V g f x|≤K₀ := by simpa only [Real.norm_eq_abs] using hK₀ x
    exact HB.trans (le_max_right _ _)
  obtain ⟨A,hA,hAf⟩ := test_bounds hf hc
  have Hη (η : ℝ) (hη : 0<η) :
      |WeakRemovableBasic.residual u V g f|≤8*Real.pi*η*A*derivativeBound := by
    obtain ⟨r,hr,hru⟩ := Metric.continuousAt_iff.mp
      (hu.continuousAt (hΩ.mem_nhds hξ)) η hη
    have HE : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
        |WeakRemovableBasic.residual u V g f|≤
          4*Real.pi*K*ε^2+8*Real.pi*η*A*derivativeBound+
            16*Real.pi*η*A*derivativeBound*ε := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0:ℝ)<r/2 by linarith)).filter_mono nhdsWithin_le_nhds]
        with ε hε hεr
      have hsmall : ∀x∈Metric.closedBall ξ (2*ε), |u x|≤η := by
        intro x hx
        have hdist : dist x ξ<r := lt_of_le_of_lt hx (by linarith)
        have H := hru hdist
        simpa only [hu0,dist_zero_right,Real.norm_eq_abs] using H.le
      rw [residual_localizes hΩ hu hV hg hw hf hc hs hε]
      exact cutoff_residual_bound hΩ hu hV hg hf hc hs hK hη.le hA hε hq hsmall hAf
    have hF : Continuous (fun ε : ℝ =>
        4*Real.pi*K*ε^2+8*Real.pi*η*A*derivativeBound+
          16*Real.pi*η*A*derivativeBound*ε) := by fun_prop
    have HL : Tendsto (fun ε : ℝ =>
        4*Real.pi*K*ε^2+8*Real.pi*η*A*derivativeBound+
          16*Real.pi*η*A*derivativeBound*ε) (𝓝[>] (0:ℝ))
        (𝓝 (8*Real.pi*η*A*derivativeBound)) := by
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_add,add_zero] using
        (hF.continuousAt (x:=0)).tendsto.mono_left (y:=(𝓝[>] (0:ℝ))) nhdsWithin_le_nhds
    exact ge_of_tendsto HL HE
  have hF : Continuous (fun η : ℝ => 8*Real.pi*η*A*derivativeBound) := by fun_prop
  have HL : Tendsto (fun η : ℝ => 8*Real.pi*η*A*derivativeBound)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (hF.continuousAt (x:=0)).tendsto.mono_left (y:=(𝓝[>] (0:ℝ))) nhdsWithin_le_nhds
  have H : |WeakRemovableBasic.residual u V g f|≤0 := ge_of_tendsto HL (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact Hη η hη)
  exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))

/-- Full planar weak equation across the formerly excluded zero-valued
continuous center. The test support is allowed to contain that center. -/
theorem weak_eq {Ω : Set ℂ} (hΩ : IsOpen Ω) {ξ : ℂ} (hξ : ξ∈Ω)
    {u V g : ℂ → ℝ} (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω)
    (hg : ContinuousOn g Ω) (hu0 : u ξ=0)
    (hw : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Ω →
      ξ∉tsupport f → (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x := by
  have H := residual_zero hΩ hξ hu hV hg hu0 hw hf hc hs
  rw [residual_eq_sub hΩ hu hV hg hf hc hs] at H
  exact sub_eq_zero.mp H

end PDELibNextR15.WeakRemovable
