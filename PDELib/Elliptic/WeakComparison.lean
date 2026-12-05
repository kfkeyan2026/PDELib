module

public import PDELib.FunctionSpaces.Sobolev.DirichletGradient
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Tactic

/-! Weak comparison for finite-energy Dirichlet functions on bounded Euclidean
open sets. Smooth nonnegative tests suffice. Smooth truncations are applied to
dense smooth representatives; the original Sobolev functions need no pointwise
regularity. 
以非负光滑测试函数的弱不等式推出零迹函数之间的几乎处处比较。
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology
namespace PDELib.Elliptic.WeakComparison
open PDELib.FunctionSpaces.Sobolev
open DirichletGradient
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private def cut (s : ℝ) := ∫ t in 0..s, Real.smoothTransition t

private theorem cut_deriv (s : ℝ) : HasDerivAt cut (Real.smoothTransition s) s :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem cut_smooth : ContDiff ℝ (⊤ : ℕ∞) cut := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun x => (cut_deriv x).differentiableAt,
    (show deriv cut = _ from funext fun x => (cut_deriv x).deriv) ▸ Real.smoothTransition.contDiff⟩

private theorem cut_zero : cut 0 = 0 := by simp [cut]

private theorem cut_zero_iff (s : ℝ) : cut s = 0 ↔ s ≤ 0 := by
  constructor
  · intro h
    by_contra! hpos
    exact (intervalIntegral.intervalIntegral_pos_of_pos_on
      (Real.smoothTransition.continuous.intervalIntegrable 0 s)
      (fun x hx => Real.smoothTransition.pos_of_pos hx.1) hpos).ne' h
  · intro hs
    change (∫ t in 0..s, Real.smoothTransition t) = 0
    rw [intervalIntegral.integral_symm]
    have hz : (∫ t in s..0, Real.smoothTransition t) = ∫ _ in s..0, (0:ℝ) :=
      intervalIntegral.integral_congr (by
        intro x hx
        rw [uIcc_of_le hs] at hx
        exact Real.smoothTransition.zero_of_nonpos hx.2)
    simp [hz]

private theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := by
  by_cases hs : s ≤ 0
  · exact ((cut_zero_iff s).mpr hs).ge
  · exact intervalIntegral.integral_nonneg_of_forall (le_of_not_ge hs) Real.smoothTransition.nonneg

private theorem cut_lipschitz : LipschitzWith 1 cut := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (cut_deriv x).differentiableAt)
  intro x
  rw [(cut_deriv x).deriv]
  exact_mod_cast (show ‖Real.smoothTransition x‖ ≤ 1 from by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _)

private def cutTest (φ : H1Test Ω) : H1Test Ω where
  toFun := cut ∘ φ.toFun
  smooth := cut_smooth.comp φ.smooth
  compact := φ.compact.comp_left cut_zero
  support_subset := (tsupport_comp_subset cut_zero _).trans φ.support_subset

/-- Inclusion of compact smooth test functions into the zero-trace graph space. -/
def test (hΩ : IsOpen Ω) (φ : H1Test Ω) : H10 hΩ :=
  ⟨φ.toH1 hΩ, subset_closure ⟨φ,rfl⟩⟩

private theorem cut_partial (φ : H1Test Ω) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (cutTest φ).toFun x (EuclideanSpace.single i 1) =
      Real.smoothTransition (φ.toFun x) * fderiv ℝ φ.toFun x (EuclideanSpace.single i 1) := by
  change fderiv ℝ (cut ∘ φ.toFun) x _ = _
  rw [((cut_deriv _).comp_hasFDerivAt x (φ.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

private theorem cut_energy (hΩ : IsOpen Ω) (φ : H1Test Ω) :
    ‖gradient hΩ (test hΩ (cutTest φ))‖^2 ≤
      inner ℝ (gradient hΩ (test hΩ φ)) (gradient hΩ (test hΩ (cutTest φ))) := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_le_sum
  intro i _
  change inner ℝ (H1.partialL2 i ((cutTest φ).toH1 hΩ)) (H1.partialL2 i ((cutTest φ).toH1 hΩ)) ≤
    inner ℝ (H1.partialL2 i (φ.toH1 hΩ)) (H1.partialL2 i ((cutTest φ).toH1 hΩ))
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner ..) (L2.integrable_inner ..)
  filter_upwards [H1Test.toH1_partialL2_ae hΩ (cutTest φ) i,
    H1Test.toH1_partialL2_ae hΩ φ i] with x hψ hφ
  rw [hψ,hφ,cut_partial]
  simp only [Real.inner_apply]
  have h := mul_nonneg (Real.smoothTransition.nonneg (φ.toFun x))
    (sub_nonneg.mpr (Real.smoothTransition.le_one (φ.toFun x)))
  nlinarith [mul_nonneg h (sq_nonneg (fderiv ℝ φ.toFun x (EuclideanSpace.single i 1)))]

/-- A distributional subharmonic H¹₀ function is nonpositive almost everywhere.
The inequality is required only against nonnegative compact smooth tests. -/
theorem nonpos_of_subharmonic (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    (w : H10 hΩ) (hweak : ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
      inner ℝ (gradient hΩ w) (gradient hΩ (test hΩ φ)) ≤ 0) :
    ∀ᵐ x ∂volume.restrict Ω, H10.toL2 hΩ w x ≤ 0 := by
  obtain ⟨φ,hφ⟩ := H10.exists_smooth_approx hΩ w
  have hconv : Tendsto (fun n => test hΩ (φ n)) atTop (𝓝 w) :=
    tendsto_subtype_rng.mpr hφ
  let G := gradient hΩ
  obtain ⟨C,hC⟩ := graph_bound hΩ hb hd
  have bound (n : ℕ) : ‖G (test hΩ (cutTest (φ n)))‖ ≤ ‖G (test hΩ (φ n)) - G w‖ := by
    let z := G (test hΩ (cutTest (φ n)))
    have he := cut_energy hΩ (φ n)
    have hw := hweak (cutTest (φ n)) (fun x => cut_nonneg _)
    have hi := real_inner_le_norm (G (test hΩ (φ n))-G w) z
    rw [inner_sub_left] at hi
    change ‖z‖^2 ≤ inner ℝ (G (test hΩ (φ n))) z at he
    change inner ℝ (G w) z ≤ 0 at hw
    change ‖z‖ ≤ _
    by_cases hz : z = 0
    · simp [hz]
    exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hz)
  have hG := ((G.continuous.tendsto w).comp hconv).sub_const (G w)
  have hG' : Tendsto (fun n => ‖G (test hΩ (φ n)) - G w‖) atTop (𝓝 0) := by
    simpa using hG.norm
  have hz := squeeze_zero (fun n => norm_nonneg _) bound hG'
  have hv : Tendsto (fun n => ‖H10.toL2 hΩ (test hΩ (cutTest (φ n)))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (H10.norm_toL2_le hΩ _).trans (hC _)) (by simpa using hz.const_mul (C:ℝ))
  have hcut (n : ℕ) :
      H10.toL2 hΩ (test hΩ (cutTest (φ n))) =
        cut_lipschitz.compLp cut_zero (H10.toL2 hΩ (test hΩ (φ n))) := by
    apply Lp.ext
    filter_upwards [H1Test.toH1_toL2_ae hΩ (φ n),H1Test.toH1_toL2_ae hΩ (cutTest (φ n)),
      cut_lipschitz.coeFn_compLp cut_zero (H10.toL2 hΩ (test hΩ (φ n)))] with x h₁ h₂ h₃
    exact h₂.trans ((congrArg cut h₁).symm.trans h₃.symm)
  simp_rw [hcut] at hv
  have hlim := (cut_lipschitz.continuous_compLp cut_zero).continuousAt.tendsto.comp
    (((H10.toL2 hΩ).continuous.tendsto w).comp hconv)
  have he : cut_lipschitz.compLp cut_zero (H10.toL2 hΩ w) = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique hlim.norm hv)
  have h := cut_lipschitz.coeFn_compLp cut_zero (H10.toL2 hΩ w)
  rw [he] at h
  filter_upwards [h,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x h₁ h₂
  exact (cut_zero_iff _).mp (h₁.symm.trans h₂)

/-- The distributional lower inequality for −Δu ≤ f, tested with compact
smooth nonnegative functions. The function itself has zero trace. -/
def IsSubsolution (hΩ : IsOpen Ω) (u : H10 hΩ) (f : DomainL2 Ω) : Prop :=
  ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
    inner ℝ (gradient hΩ u) (gradient hΩ (test hΩ φ)) ≤
      inner ℝ f (H10.toL2 hΩ (test hΩ φ))

/-- The corresponding upper inequality for −Δu ≥ f. -/
def IsSupersolution (hΩ : IsOpen Ω) (u : H10 hΩ) (f : DomainL2 Ω) : Prop :=
  ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
    inner ℝ f (H10.toL2 hΩ (test hΩ φ)) ≤
      inner ℝ (gradient hΩ u) (gradient hΩ (test hΩ φ))

/-- Comparison of a subsolution and a supersolution with ordered L² sources.
The order in `DomainL2` is almost-everywhere order. -/
theorem compare (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    {u v : H10 hΩ} {f g : DomainL2 Ω} (hfg : f ≤ g)
    (hu : IsSubsolution hΩ u f) (hv : IsSupersolution hΩ v g) :
    H10.toL2 hΩ u ≤ H10.toL2 hΩ v := by
  have hz := nonpos_of_subharmonic hΩ hb hd (u-v) (by
    intro φ hφ
    rw [(gradient hΩ).map_sub u v, inner_sub_left]
    apply sub_nonpos.mpr
    apply (hu φ hφ).trans (LE.le.trans _ (hv φ hφ))
    rw [L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner ..) (L2.integrable_inner ..)
    filter_upwards [(Lp.coeFn_le f g).mpr hfg, H1Test.toH1_toL2_ae hΩ φ] with x hx htest
    change H10.toL2 hΩ (test hΩ φ) x = φ.toFun x at htest
    simpa only [Real.inner_apply, htest] using mul_le_mul_of_nonneg_right hx (hφ x))
  rw [(H10.toL2 hΩ).map_sub u v] at hz
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hz,Lp.coeFn_sub (H10.toL2 hΩ u) (H10.toL2 hΩ v)] with x hx he
  rw [he] at hx
  exact sub_nonpos.mp hx

end PDELib.Elliptic.WeakComparison
