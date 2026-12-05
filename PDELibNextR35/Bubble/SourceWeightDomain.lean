import PDELibNextR35.Bubble.SourceWeightBlowup

/-!
# Domain-only physical source bounds give the full blow-up source hypotheses

Original private PDELib R35 proofs by OpenAI Codex (contributor barrier_r35).
The original weighted bound is required only where the physical PDE is posed.
Actual exhaustion controls all sufficiently late source fields on each compact
set; continuity bounds the finitely many earlier source fields there. Thus no
weighted estimate outside the physical domains, artificial extension, or
supplied local source bound is needed. Retain all inherited PDELib, Mathlib and
DifferentialGeometry author notices. Personal research use only.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace PDELibNextR35.SourceWeightDomain
open PDELibNextR7.MovingProjection (sourceWeight)
open PDELibNextR34.WeakRescaling (affine blowup blowup_continuous)
open PDELibNextR34.WeakLimit (LocallyBounded Exhausts)
open SourceWeightBlowup (source_bound)

private theorem finite_source_bounds {f : ℕ → ℂ → ℝ}
    (hf : ∀ n,Continuous (f n)) {K : Set ℂ} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ n,n<N→∀ x∈K,|f n x|≤C := by
  induction N with
  | zero => exact ⟨0,le_refl _,fun n hn => by omega⟩
  | succ N ih =>
    obtain ⟨B,hB0,hB⟩ := ih
    obtain ⟨C,hC⟩ := hK.bddAbove_image (hf N).abs.continuousOn
    refine ⟨max B (max C 0),hB0.trans (le_max_left _ _),?_⟩
    intro n hn x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn|rfl
    · exact (hB n hn x hx).trans (le_max_left _ _)
    · exact (hC ⟨x,hx,rfl⟩).trans ((le_max_left C 0).trans (le_max_right _ _))

/-- Only the original-domain weighted source estimate is assumed. Local bounds
for every sequence index are proved using actual compact exhaustion. -/
theorem locallyBounded_source_on {δ M : ℕ → ℝ} {ξ : ℕ → ℂ}
    {F : ℕ → ℂ → ℝ} {Ω : ℕ → Set ℂ}
    (hδ : ∀ n,0<δ n) (hF : ∀ n,Continuous (F n)) (hM : ∀ n,M n≤1)
    (he : Exhausts (fun n => (affine (δ n) (ξ n)) ⁻¹' Ω n))
    (hs : ∀ n x,x∈Ω n→sourceWeight (δ n^2) (ξ n) x*|F n x|≤M n) :
    LocallyBounded (fun n y => δ n^2*blowup (δ n) (ξ n) (F n) y) := by
  intro K hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he K hK)
  have hf (n : ℕ) : Continuous (fun y => δ n^2*blowup (δ n) (ξ n) (F n) y) :=
    continuous_const.mul (blowup_continuous (hF n) _ _)
  obtain ⟨C,hC0,hC⟩ := finite_source_bounds hf hK N
  refine ⟨max C 1,hC0.trans (le_max_left _ _),?_⟩
  intro n y hy
  rcases lt_or_ge n N with hn|hn
  · exact (hC n hn y hy).trans (le_max_left _ _)
  · exact ((source_bound (hδ n) (ξ n) (F n) y
      (hs n _ (hN n hn hy))).trans (hM n)).trans (le_max_right _ _)

/-- A vanishing original-domain weighted bound gives pointwise vanishing of
the genuine rescaled source once each fixed blow-up point enters the domain. -/
theorem source_tendsto_zero_on {δ M : ℕ → ℝ} {ξ : ℕ → ℂ}
    {F : ℕ → ℂ → ℝ} {Ω : ℕ → Set ℂ}
    (hδ : ∀ n,0<δ n) (tM : Tendsto M atTop (𝓝 0))
    (he : Exhausts (fun n => (affine (δ n) (ξ n)) ⁻¹' Ω n))
    (hs : ∀ n x,x∈Ω n→sourceWeight (δ n^2) (ξ n) x*|F n x|≤M n) (y : ℂ) :
    Tendsto (fun n => δ n^2*blowup (δ n) (ξ n) (F n) y) atTop (𝓝 0) := by
  have hdom : ∀ᶠ n in atTop,affine (δ n) (ξ n) y∈Ω n :=
    (he {y} isCompact_singleton).mono (fun _ hn => hn (by simp))
  apply squeeze_zero_norm' _ tM
  filter_upwards [hdom] with n hn
  simpa only [Real.norm_eq_abs] using source_bound (hδ n) (ξ n) (F n) y (hs n _ hn)

end PDELibNextR35.SourceWeightDomain
