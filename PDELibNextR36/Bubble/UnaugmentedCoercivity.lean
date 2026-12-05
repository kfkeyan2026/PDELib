import PDELibNextR35.Bubble.GlobalVanishingSubsequence

/-!
# Uniform positive source gap for normalized actual zero-moment Jacobi fields

Original private PDELib R36 proof by OpenAI Codex (contributor unaugmented_r36).
A contradiction sequence is selected from failure of a single uniform estimate.
The accepted actual PDE compactness, moment classification and exterior bound
then exclude it. No estimate, right inverse, compactness or limiting field is
assumed. All inherited author and license notices remain. Private research only.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PDELibNextR36.UnaugmentedCoercivity
open PDELibNextR7.MovingProjection (sourceWeight)
open PDELibNextR28.BubbleMomentModes (weight)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)

/-- A genuine parameter-uniform positive lower bound for the original weighted
source of a unit-amplitude, zero-Dirichlet, zero-moment physical Jacobi state. -/
theorem normalized_source_lower_bound {Ω : Set ℂ} {r : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hr : 0<r) :
    ∃ c δ₀ : ℝ,0<c ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (ξ : ℂ) (u F : ℂ → ℝ) (M : ℝ),
      0<δ → δ<δ₀ → ball ξ r⊆Ω → Continuous u → Continuous F →
      (∀x,|u x|≤1) → (∀x,x∉Ω→u x=0) → (∃x,|u x|=1) →
      0≤M → (∀x,x∈Ω→sourceWeight (δ^2) ξ x*|F x|≤M) →
      C2WeakOn Ω u (coefficient δ ξ) F →
      (∀i : Fin 3,(∫x,weight δ ξ i x*u x)=0) → c≤M := by
  by_contra h
  push Not at h
  let t : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have htpos (n : ℕ) : 0<t n := by dsimp [t]; positivity
  have htone (n : ℕ) : t n≤1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).mpr (by have H := Nat.cast_nonneg (α:=ℝ) n; linarith)
  have htzero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ ξ u F M hd hdsmall hball hu hF hb hz hp hM0 hs hw hm hMsmall
    using fun n => h (t n) (t n) (htpos n) (htpos n)
  have td : Tendsto δ atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n=>?_) htzero
    simpa only [Real.norm_eq_abs,abs_of_pos (hd n)] using (hdsmall n).le
  have tM : Tendsto M atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n=>?_) htzero
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hM0 n)] using (hMsmall n).le
  have H := PDELibNextR35.GlobalVanishingSubsequence.no_normalized_points
    ho hc hd hr td hball hu hF hb hz hM0 (fun n=>(hMsmall n).le.trans (htone n)) tM hs hw
    (fun i=>by simpa only [hm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)))
  exact H ⟨fun n=>Classical.choose (hp n),fun n=>Classical.choose_spec (hp n)⟩

end PDELibNextR36.UnaugmentedCoercivity
