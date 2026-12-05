module

public import PDELib.Variational.Ekeland
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Ekeland paths at a mountain-pass level

The competitors are all continuous paths between two fixed endpoints. Their
metric is uniform distance. The path maximum is continuous even if the energy
is unbounded and fails to be uniformly continuous on bounded sets. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace PDELib.Variational.MountainPassPaths

variable {H : Type*}

section Topology
variable [TopologicalSpace H]

/-- The closed subspace of continuous paths with fixed endpoints. -/
abbrev Paths (a b : H) := {γ : C(unitInterval,H) // γ 0 = a ∧ γ 1 = b}

/-- Largest energy along a path. -/
def height (J : H → ℝ) {a b : H} (γ : Paths a b) : ℝ :=
  sSup (range (fun t => J (γ.val t)))

/-- Infimum over all paths with the prescribed endpoints. -/
def level (J : H → ℝ) (a b : H) : ℝ := sInf (range (height J : Paths a b → ℝ))

theorem le_height (J : H → ℝ) (hJ : Continuous J) {a b : H} (γ : Paths a b) (t : unitInterval) :
    J (γ.val t) ≤ height J γ :=
  le_csSup (isCompact_range (hJ.comp γ.val.continuous)).bddAbove (mem_range_self t)

/-- Each continuous path attains its energy height. -/
theorem exists_height (J : H → ℝ) (hJ : Continuous J) {a b : H} (γ : Paths a b) :
    ∃ t : unitInterval, J (γ.val t) = height J γ := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_sSup_image_eq univ_nonempty (hJ.comp γ.val.continuous).continuousOn
  exact ⟨t,by simpa only [height,image_univ,Function.comp_def] using ht.symm⟩

/-- The maximum over the compact parameter interval varies continuously with
the path in the compact-open topology. -/
theorem continuous_height (J : H → ℝ) (hJ : Continuous J) (a b : H) :
    Continuous (height J : Paths a b → ℝ) := by
  have he : Continuous (fun p : Paths a b × unitInterval => J (p.1.val p.2)) :=
    hJ.comp (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  change Continuous (fun γ : Paths a b => sSup (range (fun t => J (γ.val t))))
  simpa only [image_univ] using
    (isCompact_univ.continuous_sSup (f := fun (γ : Paths a b) (t : unitInterval) => J (γ.val t)) he)

theorem bounded_heights (J : H → ℝ) (hJ : Continuous J) (a b : H) :
    BddBelow (range (height J : Paths a b → ℝ)) := by
  refine ⟨max (J a) (J b),?_⟩
  rintro _ ⟨γ,rfl⟩
  apply max_le
  · simpa only [γ.property.1] using le_height J hJ γ 0
  · simpa only [γ.property.2] using le_height J hJ γ 1

theorem level_le_height (J : H → ℝ) (hJ : Continuous J) {a b : H} (γ : Paths a b) :
    level J a b ≤ height J γ := csInf_le (bounded_heights J hJ a b) (mem_range_self γ)

end Topology

section Metric
variable [MetricSpace H]

theorem isClosed_paths (a b : H) : IsClosed {γ : C(unitInterval,H) | γ 0 = a ∧ γ 1 = b} :=
  (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    (isClosed_eq (continuous_eval_const 1) continuous_const)

instance completePaths [CompleteSpace H] (a b : H) : CompleteSpace (Paths a b) :=
  (isClosed_paths a b).completeSpace_coe

theorem dist_le_iff {a b : H} (γ η : Paths a b) {r : ℝ} :
    dist γ η ≤ r ↔ ∀ t : unitInterval, dist (γ.val t) (η.val t) ≤ r :=
  ContinuousMap.dist_le_iff_of_nonempty (f := γ.val) (g := η.val)

end Metric

section Normed
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A straight segment supplies a path, including when the endpoints coincide. -/
def segment (a b : H) : Paths a b :=
  ⟨(Path.segment a b).toContinuousMap, (Path.segment a b).source, (Path.segment a b).target⟩

/-- Every path leaving the sphere about its first endpoint must meet the
geometric energy barrier. This supplies the usual strict endpoint gap. -/
theorem barrier_le_level (J : H → ℝ) (hJ : Continuous J) (a b : H) {r m : ℝ}
    (hr : 0 ≤ r) (hb : r ≤ ‖b-a‖) (hbar : ∀ x, ‖x-a‖ = r → m ≤ J x) :
    m ≤ level J a b := by
  apply le_csInf ⟨_,mem_range_self (segment a b)⟩
  rintro _ ⟨γ,rfl⟩
  have hc : Continuous (fun t : unitInterval => ‖γ.val t - a‖) := (γ.val.continuous.sub continuous_const).norm
  obtain ⟨t,ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
    (show r ∈ Icc ‖γ.val 0 - a‖ ‖γ.val 1 - a‖ by simpa [γ.property.1,γ.property.2] using And.intro hr hb)
  exact (hbar _ ht).trans (le_height J hJ γ t)

omit [NormedSpace ℝ H] in
/-- Starting from a given near-minimizing path, the Ekeland path remains
within δ/slope in uniform distance, with energy decreasing by at least
slope times the distance traveled. -/
theorem ekeland_from [CompleteSpace H] (J : H → ℝ) (hJ : Continuous J) {a b : H}
    (γ₀ : Paths a b) {δ slope : ℝ} (hs : 0 < slope)
    (h₀ : height J γ₀ ≤ level J a b + δ) :
    ∃ γ : Paths a b, height J γ + slope * dist γ₀ γ ≤ height J γ₀ ∧
      dist γ₀ γ ≤ δ/slope ∧
      ∀ η : Paths a b, η ≠ γ → height J γ < height J η + slope * dist γ η :=
  Ekeland.exists_variational_point (height J : Paths a b → ℝ) (continuous_height J hJ a b).lowerSemicontinuous
    γ₀ hs (fun η => h₀.trans (add_le_add_left (level_le_height J hJ η) δ))

/-- Ekeland gives a near-minimax path whose global variational inequality
holds against every distinct path with the same endpoints. -/
theorem ekeland [CompleteSpace H] (J : H → ℝ) (hJ : Continuous J) (a b : H)
    {δ slope : ℝ} (hδ : 0 < δ) (hs : 0 < slope) :
    ∃ γ : Paths a b, level J a b ≤ height J γ ∧ height J γ < level J a b + δ ∧
      ∀ η : Paths a b, η ≠ γ → height J γ < height J η + slope * dist γ η := by
  have hnon : (range (height J : Paths a b → ℝ)).Nonempty := ⟨_,mem_range_self (segment a b)⟩
  obtain ⟨_,⟨γ₀,rfl⟩,h₀⟩ := exists_lt_of_csInf_lt hnon (show level J a b < level J a b + δ from
    lt_add_of_pos_right _ hδ)
  obtain ⟨γ,hg,_,hvar⟩ := ekeland_from J hJ γ₀ hs h₀.le
  refine ⟨γ,level_le_height J hJ γ,?_,hvar⟩
  linarith [mul_nonneg hs.le (dist_nonneg (x := γ₀) (y := γ))]

/-- A sequence of Ekeland paths with heights converging to the fixed-endpoint
minimax value and variational slopes tending to zero. -/
theorem ekeland_sequence [CompleteSpace H] (J : H → ℝ) (hJ : Continuous J) (a b : H) :
    ∃ γ : ℕ → Paths a b, Tendsto (fun n => height J (γ n)) atTop (𝓝 (level J a b)) ∧
      ∀ n (η : Paths a b), η ≠ γ n → height J (γ n) < height J η + (1/(n+1:ℝ)) * dist (γ n) η := by
  have hp (n : ℕ) : 0 < 1/(n+1:ℝ) := by positivity
  choose γ hlo hhi hvar using fun n : ℕ => ekeland J hJ a b (hp n) (hp n)
  refine ⟨γ,?_,hvar⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := level J a b)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    hlo (fun n => (hhi n).le)

/-- The Palais–Smale compactness condition at one level, formulated with the
operator norm of the Fréchet derivative. -/
def PalaisSmaleAt (J : H → ℝ) (c : ℝ) : Prop :=
  ∀ x : ℕ → H, Tendsto (fun n => J (x n)) atTop (𝓝 c) →
    Tendsto (fun n => ‖fderiv ℝ J (x n)‖) atTop (𝓝 0) →
    ∃ z : H, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 z)

/-- A Palais–Smale sequence at a compact level gives an actual critical point
at that energy. -/
theorem critical_of_ps (J : H → ℝ) (hJ : ContDiff ℝ 1 J) {c : ℝ} (hps : PalaisSmaleAt J c)
    (x : ℕ → H) (he : Tendsto (fun n => J (x n)) atTop (𝓝 c))
    (hd : Tendsto (fun n => ‖fderiv ℝ J (x n)‖) atTop (𝓝 0)) :
    ∃ z : H, J z = c ∧ fderiv ℝ J z = 0 := by
  obtain ⟨z,k,hk,hz⟩ := hps x he hd
  refine ⟨z,tendsto_nhds_unique ((hJ.continuous.tendsto z).comp hz) (he.comp hk.tendsto_atTop),?_⟩
  exact norm_eq_zero.mp (tendsto_nhds_unique (((hJ.continuous_fderiv one_ne_zero).norm.tendsto z).comp hz)
    (hd.comp hk.tendsto_atTop))

/-- Convert the finite-path variational inequality into a Palais–Smale
sequence when a descent argument supplies a small derivative at a maximizer.
The coefficient C is uniform over paths and Ekeland slopes. -/
theorem ps_sequence_of_peak [CompleteSpace H] (J : H → ℝ) (hJ : Continuous J) (a b : H) (C : ℝ)
    (hgap : max (J a) (J b) < level J a b)
    (hpeak : ∀ (γ : Paths a b) (s : ℝ), 0 < s → max (J a) (J b) < height J γ →
      (∀ η : Paths a b, η ≠ γ → height J γ < height J η + s * dist γ η) →
      ∃ t : unitInterval, J (γ.val t) = height J γ ∧ ‖fderiv ℝ J (γ.val t)‖ ≤ C*s) :
    ∃ x : ℕ → H, Tendsto (fun n => J (x n)) atTop (𝓝 (level J a b)) ∧
      Tendsto (fun n => ‖fderiv ℝ J (x n)‖) atTop (𝓝 0) := by
  obtain ⟨γ,he,hvar⟩ := ekeland_sequence J hJ a b
  choose t ht hd using fun n : ℕ => hpeak (γ n) (1/(n+1:ℝ)) (by positivity)
    (hgap.trans_le (level_le_height J hJ (γ n))) (hvar n)
  refine ⟨fun n => (γ n).val (t n),he.congr' (Eventually.of_forall fun n => (ht n).symm),?_⟩
  exact squeeze_zero (fun n => norm_nonneg _) hd
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)

end Normed
end PDELib.Variational.MountainPassPaths
