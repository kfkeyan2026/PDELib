module

public import PDELib.Elliptic.WeakComparison
public import PDELib.Analysis.WeakCompactness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Absolute value in the Dirichlet energy space

Smooth contractions on dense compact tests and weak compactness of bounded
energy sequences give the zero-trace absolute value, including its sharp
energy estimate. The contraction acts on actual almost-everywhere classes.
利用光滑收缩及弱紧性构造零迹函数的绝对值，控制实际弱梯度能量。 -/
@[expose] public noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal Topology
namespace PDELib.FunctionSpaces.Sobolev.DirichletMarkov
set_option maxHeartbeats 1000000

open DirichletGradient
open PDELib.Elliptic.WeakComparison (test)
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private def composeTest (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (h0 : F 0 = 0)
    (φ : H1Test Ω) : H1Test Ω where
  toFun := F ∘ φ.toFun
  smooth := hF.comp φ.smooth
  compact := φ.compact.comp_left h0
  support_subset := (tsupport_comp_subset h0 _).trans φ.support_subset

private theorem energy_compose (hΩ : IsOpen Ω) {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (h0 : F 0 = 0) (hd : ∀ t, |deriv F t| ≤ 1) (φ : H1Test Ω) :
    ‖gradient hΩ (test hΩ (composeTest F hF h0 φ))‖ ≤ ‖gradient hΩ (test hΩ φ)‖ := by
  let ψ := composeTest F hF h0 φ
  have deriv_eq (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      fderiv ℝ ψ.toFun x (EuclideanSpace.single i 1) =
      deriv F (φ.toFun x) * fderiv ℝ φ.toFun x (EuclideanSpace.single i 1) := by
    change fderiv ℝ (F ∘ φ.toFun) x _ = _
    rw [((hF.differentiable (by simp) (φ.toFun x)).hasDerivAt.comp_hasFDerivAt x
      (φ.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hsq : ‖gradient hΩ (test hΩ ψ)‖^2 ≤ ‖gradient hΩ (test hΩ φ)‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_le_sum
    intro i _
    change inner ℝ (H1.partialL2 i (ψ.toH1 hΩ)) (H1.partialL2 i (ψ.toH1 hΩ)) ≤
      inner ℝ (H1.partialL2 i (φ.toH1 hΩ)) (H1.partialL2 i (φ.toH1 hΩ))
    rw [L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner ..) (L2.integrable_inner ..)
    filter_upwards [H1Test.toH1_partialL2_ae hΩ ψ i,
      H1Test.toH1_partialL2_ae hΩ φ i] with x hψ hφ
    rw [hψ, hφ, deriv_eq]
    simp only [Real.inner_apply, ← sq]
    apply sq_le_sq.mpr
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A norm limit of function values of uniformly energy-bounded zero-trace
functions remains a zero-trace value with the same bound. Weak compactness is
used only in the energy space. -/
theorem closed_energy_bound_of_equiv (hΩ : IsOpen Ω) [CompleteSpace (Energy hΩ)]
    (e : H10 hΩ ≃L[ℝ] Energy hΩ) (he : ∀ w, ‖e w‖ = ‖gradient hΩ w‖)
    (u : ℕ → H10 hΩ) {f : DomainL2 Ω} {R : ℝ} (hR : 0 ≤ R)
    (hval : Tendsto (fun n => H10.toL2 hΩ (u n)) atTop (𝓝 f))
    (hbound : ∀ b > R, ∀ᶠ n in atTop, ‖gradient hΩ (u n)‖ ≤ b) :
    ∃ v : H10 hΩ, H10.toL2 hΩ v = f ∧ ‖gradient hΩ v‖ ≤ R := by
  let j := (H10.toL2 hΩ).comp e.symm.toContinuousLinearMap
  have approximate (b : ℝ) (hb' : R < b) :
      ∃ v : H10 hΩ, H10.toL2 hΩ v = f ∧ ‖gradient hΩ v‖ ≤ b := by
    have hbe : ∀ᶠ n in atTop, ‖e (u n)‖ ≤ b := by simpa only [he] using hbound b hb'
    let z (n : ℕ) : Energy hΩ := if ‖e (u n)‖ ≤ b then e (u n) else 0
    have hzb (n : ℕ) : ‖z n‖ ≤ b := by
      by_cases hn : ‖e (u n)‖ ≤ b
      · rw [show z n = e (u n) from ite_eq_left hn]
        exact hn
      · rw [show z n = 0 from ite_eq_right hn, norm_zero]
        exact hR.trans hb'.le
    obtain ⟨g,hg,hgval⟩ := PDELib.Analysis.WeakCompactness.exists_weak_limit_preserving_scalar_limits z hzb
    have hjg : j g = f := by
      apply ext_inner_right ℝ
      intro y
      rw [← j.adjoint_inner_right]
      apply hgval
      have hequiv : (fun n => inner ℝ (z n) (j.adjoint y)) =ᶠ[atTop]
          (fun n => inner ℝ (H10.toL2 hΩ (u n)) y) := by
        filter_upwards [hbe] with n hn
        simp only [z, ite_eq_left hn, j.adjoint_inner_right]
        simp [j]
      exact (Filter.tendsto_congr' hequiv).mpr (hval.inner tendsto_const_nhds)
    refine ⟨e.symm g,hjg,?_⟩
    rw [← he, e.apply_symm_apply]
    exact hg
  obtain ⟨v,hv, _⟩ := approximate (R+1) (by linarith)
  refine ⟨v,hv,le_of_forall_gt_imp_ge_of_dense fun b hb' => ?_⟩
  obtain ⟨w,hw,hw'⟩ := approximate b hb'
  have eq : v = w := Subtype.ext (H1.toL2_injective hΩ (hv.trans hw.symm))
  exact eq ▸ hw'

/-- The physical L² values of uniformly energy-bounded sequences form a closed
set on bounded domains in dimension at least three. -/
theorem closed_energy_bound (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    (u : ℕ → H10 hΩ) {f : DomainL2 Ω} {R : ℝ} (hR : 0 ≤ R)
    (hval : Tendsto (fun n => H10.toL2 hΩ (u n)) atTop (𝓝 f))
    (hbound : ∀ b > R, ∀ᶠ n in atTop, ‖gradient hΩ (u n)‖ ≤ b) :
    ∃ v : H10 hΩ, H10.toL2 hΩ v = f ∧ ‖gradient hΩ v‖ ≤ R := by
  let : CompleteSpace (Energy hΩ) := complete hΩ hb hd
  exact closed_energy_bound_of_equiv hΩ (equiv hΩ hb hd) (fun _ => rfl) u hR hval hbound

/-- Smooth normal contractions preserve zero trace and contract the seminorm.
The value is the continuous composition operator on the actual L² class. -/
theorem exists_smooth_contraction (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (h0 : F 0 = 0) (hlip : LipschitzWith 1 F)
    (u : H10 hΩ) : ∃ v : H10 hΩ, H10.toL2 hΩ v = hlip.compLp h0 (H10.toL2 hΩ u) ∧
      ‖gradient hΩ v‖ ≤ ‖gradient hΩ u‖ := by
  obtain ⟨φ,hφ⟩ := H10.exists_smooth_approx hΩ u
  have hconv : Tendsto (fun n => test hΩ (φ n)) atTop (𝓝 u) := tendsto_subtype_rng.mpr hφ
  let V := H10.toL2 hΩ
  let ψ (n : ℕ) := composeTest F hF h0 (φ n)
  have hval (n : ℕ) : V (test hΩ (ψ n)) = hlip.compLp h0 (V (test hΩ (φ n))) := by
    apply Lp.ext
    filter_upwards [H1Test.toH1_toL2_ae hΩ (φ n), H1Test.toH1_toL2_ae hΩ (ψ n),
      hlip.coeFn_compLp h0 (V (test hΩ (φ n)))] with x hx hy hz
    exact hy.trans ((congrArg F hx).symm.trans hz.symm)
  have hlim : Tendsto (fun n => V (test hΩ (ψ n))) atTop (𝓝 (hlip.compLp h0 (V u))) := by
    simp_rw [hval]
    exact (hlip.continuous_compLp h0).continuousAt.tendsto.comp ((V.continuous.tendsto u).comp hconv)
  apply closed_energy_bound hΩ hb hd (fun n => test hΩ (ψ n)) (norm_nonneg _) hlim
  intro b hb'
  filter_upwards [(((gradient hΩ).continuous.tendsto u).comp hconv).norm.eventually_lt_const hb']
    with n hn
  exact (energy_compose hΩ hF h0 (fun t => by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using (norm_deriv_le_of_lipschitz (x₀ := t) hlip))
    (φ n)).trans hn.le

private def smoothAbs (ε t : ℝ) : ℝ := Real.sqrt (t^2+ε^2)-ε

private theorem smoothAbs_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε) := by
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sqrt ((contDiff_id.pow 2).add contDiff_const)
  intro t
  exact ne_of_gt (by dsimp; positivity)

private theorem smoothAbs_zero {ε : ℝ} (hε : 0 < ε) : smoothAbs ε 0 = 0 := by
  simp [smoothAbs, Real.sqrt_sq hε.le]

private theorem smoothAbs_deriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |deriv (smoothAbs ε) t| ≤ 1 := by
  have hpos : 0 < t^2+ε^2 := by positivity
  have ht : HasDerivAt (smoothAbs ε) ((2*t)/(2*Real.sqrt (t^2+ε^2))) t := by
    change HasDerivAt (fun x : ℝ => Real.sqrt (x^2+ε^2)-ε) _ t
    apply HasDerivAt.sub_const
    simpa using ((((hasDerivAt_id t).pow 2).add_const (ε^2)).sqrt hpos.ne')
  rw [ht.deriv, abs_div,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have ha : |t| ≤ Real.sqrt (t^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  rw [div_le_one (mul_pos (abs_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hpos))]
  gcongr

private theorem smoothAbs_error {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    abs (smoothAbs ε t - |t|) ≤ ε := by
  have hl : |t| ≤ Real.sqrt (t^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hu : Real.sqrt (t^2+ε^2) ≤ |t|+ε := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) hε.le]⟩
  dsimp [smoothAbs]; rw [abs_le]; constructor <;> linarith

/-- Absolute value preserves zero Dirichlet trace and does not increase
Dirichlet energy. Its L² class is the pointwise absolute value almost everywhere. -/
theorem exists_abs_of_equiv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) [CompleteSpace (Energy hΩ)]
    (e : H10 hΩ ≃L[ℝ] Energy hΩ) (he : ∀ w, ‖e w‖ = ‖gradient hΩ w‖)
    (u : H10 hΩ) :
    ∃ v : H10 hΩ, H10.toL2 hΩ v = |H10.toL2 hΩ u| ∧ ‖gradient hΩ v‖ ≤ ‖gradient hΩ u‖ := by
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hb.measure_lt_top (μ := volume)⟩
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  obtain ⟨φ,hφ⟩ := H10.exists_smooth_approx hΩ u
  have hconv : Tendsto (fun n => test hΩ (φ n)) atTop (𝓝 u) := tendsto_subtype_rng.mpr hφ
  let ψ (n : ℕ) := composeTest (smoothAbs (ε n)) (smoothAbs_smooth (hε n)) (smoothAbs_zero (hε n)) (φ n)
  let V := H10.toL2 hΩ
  have hbase := (V.continuous.tendsto u).comp hconv
  have hgrad := ((gradient hΩ).continuous.tendsto u).comp hconv
  let one : DomainL2 Ω := (memLp_const (μ := μ) (1 : ℝ)).toLp _
  have hone : ∀ᵐ x ∂μ, one x = 1 := (memLp_const (μ := μ) (1 : ℝ)).coeFn_toLp
  have key (n : ℕ) :
      ‖V (test hΩ (ψ n)) - |V (test hΩ (φ n))|‖ ≤ ε n * ‖one‖ := by
    rw [← Real.norm_of_nonneg (hε n).le, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (V (test hΩ (ψ n))) |V (test hΩ (φ n))|,
      Lp.coeFn_abs (V (test hΩ (φ n))), H1Test.toH1_toL2_ae hΩ (φ n),
      H1Test.toH1_toL2_ae hΩ (ψ n), Lp.coeFn_smul (ε n) one,hone] with x hsub habs hφx hψx hs hx
    change V (test hΩ (φ n)) x = _ at hφx
    change V (test hΩ (ψ n)) x = _ at hψx
    rw [hsub,Pi.sub_apply,habs,hφx,hψx,hs,Pi.smul_apply,hx]
    simpa [Pi.smul_apply, hx, smul_eq_mul, abs_of_pos (hε n), ψ,composeTest,Real.norm_eq_abs]
      using smoothAbs_error (hε n) ((φ n).toFun x)
  have hpert : Tendsto (fun n => V (test hΩ (ψ n)) - |V (test hΩ (φ n))|) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) key
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖one‖
  have habslim : Tendsto (fun n => |V (test hΩ (φ n))|) atTop (𝓝 |V u|) :=
    hbase.sup_nhds hbase.neg
  have hlim : Tendsto (fun n => V (test hΩ (ψ n))) atTop (𝓝 |V u|) := by
    simpa using hpert.add habslim
  apply closed_energy_bound_of_equiv hΩ e he (fun n => test hΩ (ψ n)) (norm_nonneg _) hlim
  intro b hb'
  filter_upwards [hgrad.norm.eventually_lt_const hb'] with n hn
  exact (energy_compose hΩ (smoothAbs_smooth (hε n)) (smoothAbs_zero (hε n))
    (smoothAbs_deriv (hε n)) (φ n)).trans hn.le

/-- Zero-trace absolute value on bounded open sets in dimension at least three. -/
theorem exists_abs (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    (u : H10 hΩ) :
    ∃ v : H10 hΩ, H10.toL2 hΩ v = |H10.toL2 hΩ u| ∧ ‖gradient hΩ v‖ ≤ ‖gradient hΩ u‖ := by
  let : CompleteSpace (Energy hΩ) := complete hΩ hb hd
  exact exists_abs_of_equiv hΩ hb (equiv hΩ hb hd) (fun _ => rfl) u

/-- Positive part as a contraction of the Dirichlet energy. -/
theorem exists_positive_part (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    (u : H10 hΩ) :
    ∃ v : H10 hΩ, H10.toL2 hΩ v = (H10.toL2 hΩ u)⁺ ∧
      ‖gradient hΩ v‖ ≤ ‖gradient hΩ u‖ := by
  obtain ⟨a,ha,hg⟩ := exists_abs hΩ hb hd u
  refine ⟨(1/2 : ℝ) • (u+a), ?_, ?_⟩
  · rw [map_smul, map_add, ha, add_abs_eq_two_nsmul_posPart]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  · rw [map_smul, map_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [norm_add_le (gradient hΩ u) (gradient hΩ a)]

end PDELib.FunctionSpaces.Sobolev.DirichletMarkov
