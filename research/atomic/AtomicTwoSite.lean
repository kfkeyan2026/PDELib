import AtomicPowerSource

/-!
# Two distinct source limits on the compact unit interval

Original PDELib research client for the atomic-source theorem. Continuous affine profiles
select opposite endpoints. The underlying finite measure assigns mass one to each endpoint.
This tests the shared subsequence and all continuous pairings with explicit nonzero masses.
-/

open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PlanarLE.Prop28.TwoSite

abbrev Domain := Set.Icc (0 : ℝ) 1

def endpoint (i : Fin 2) : Domain :=
  if i = 0 then ⟨0, by constructor <;> norm_num⟩ else ⟨1, by constructor <;> norm_num⟩

theorem endpoint_injective : Function.Injective endpoint := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simpa [endpoint] using congrArg Subtype.val e)

def profile (i : Fin 2) : ContinuousMap Domain ℝ :=
  if i = 0 then ⟨fun x => 1 - x.val, continuous_const.sub continuous_subtype_val⟩
  else ⟨Subtype.val, continuous_subtype_val⟩

theorem profile_nonneg (i : Fin 2) (x : Domain) : 0 ≤ profile i x := by
  by_cases hi : i = 0
  · simpa [profile, hi] using sub_nonneg.mpr x.property.2
  · simpa [profile, hi] using x.property.1

theorem pairing (c : Fin 2) (f : ContinuousMap Domain ℝ) {q : ℝ} (hq : q ≠ 0) :
    (∫ x, f x * profile c x ^ q ∂(Measure.dirac (endpoint 0) + Measure.dirac (endpoint 1)))
      = f (endpoint c) := by
  rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  fin_cases c <;> simp [profile, endpoint, Real.zero_rpow hq]

/-- The same subsequence works for both affine profiles and every continuous test.
The two limiting pairings evaluate at opposite endpoints. -/
theorem common_subsequence :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ c : Fin 2, ∀ f : ContinuousMap Domain ℝ,
      Tendsto (fun n => ∫ x, f x * profile c x ^ ((σ n : ℝ) + 1)
        ∂(Measure.dirac (endpoint 0) + Measure.dirac (endpoint 1)))
        atTop (𝓝 (f (endpoint c))) := by
  let μ := Measure.dirac (endpoint 0) + Measure.dirac (endpoint 1)
  let θ (c i : Fin 2) : ℝ := if i = c then 1 else 0
  have hθ (c : Fin 2) (f : ContinuousMap Domain ℝ) :
      (∑ i, θ c i * f (endpoint i)) = f (endpoint c) := by
    simp [θ, ite_mul]
  have he (c : Fin 2) (f : ContinuousMap Domain ℝ) :
      Tendsto (fun n : ℕ => ∫ x, f x * (1 * profile c x ^ ((n : ℝ) + 1 + 1)) ∂μ)
        atTop (𝓝 (∑ i, θ c i * f (endpoint i))) := by
    rw [hθ]
    apply Tendsto.congr (f₁ := fun _ : ℕ => f (endpoint c)) _ tendsto_const_nhds
    intro n
    simpa only [one_mul, μ] using (pairing c f (show (n : ℝ) + 1 + 1 ≠ 0 by positivity)).symm
  obtain ⟨σ, b, hσ, _, hb⟩ :=
    exists_atomic_power_source_subsequence μ endpoint endpoint_injective (fun c _ => profile c)
      (fun _ n => (n : ℝ) + 1) (fun _ => (1 : ℝ))
      (fun _ => tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      (fun _ _ => by positivity) (fun _ => zero_le_one)
      (fun _ n => by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      (fun c _ => profile_nonneg c) θ he
  refine ⟨σ, hσ, ?_⟩
  intro c f
  have hlim := hb c f
  have hx (n : ℕ) : (∫ x, f x * (1 * profile c x ^ ((σ n : ℝ) + 1)) ∂μ) = f (endpoint c) := by
    simpa [μ] using pairing c f (show (σ n : ℝ) + 1 ≠ 0 by positivity)
  simp only [hx] at hlim
  have hval := tendsto_nhds_unique hlim tendsto_const_nhds
  simpa only [one_mul, hval] using hb c f

end PlanarLE.Prop28.TwoSite

#print axioms PlanarLE.Prop28.TwoSite.endpoint_injective
#print axioms PlanarLE.Prop28.TwoSite.profile_nonneg
#print axioms PlanarLE.Prop28.TwoSite.pairing
#print axioms PlanarLE.Prop28.TwoSite.common_subsequence
