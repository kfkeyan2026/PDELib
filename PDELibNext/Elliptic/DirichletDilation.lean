module

public import PDELib.Elliptic.DirichletSpectrum
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Analytic.Constructions

/-! # Dilation of Dirichlet domains / 区域伸缩下的 Dirichlet 第一特征值
The test functions on an actual subset of Euclidean space are composed with inverse
spatial dilation. The weak gradient and Lebesgue factors give the inverse-square law. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Pointwise Topology
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Elliptic.DirichletDilation
variable {d : ℕ}
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The lower Rayleigh bounds tested on genuine compactly supported smooth functions. -/
def SmoothBound (Ω : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) : Prop :=
  ∀ φ : H1Test Ω, b * (∫ x in Ω, (φ.toFun x)^2) ≤
    ∑ i : Fin d, ∫ x in Ω, (fderiv ℝ φ.toFun x (EuclideanSpace.single i 1))^2

/-- The variational first Dirichlet value, defined from the physical domain. -/
def principal (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ := sSup {b : ℝ | SmoothBound Ω b}

/-- Transport an actual compact test on Ω to the scaled set r • Ω. -/
def test (φ : H1Test Ω) {r : ℝ} (hr : 0 < r) : H1Test (r • Ω) where
  toFun x := φ.toFun (r⁻¹ • x)
  smooth := φ.smooth.comp (contDiff_id.const_smul r⁻¹)
  compact := φ.compact.comp_smul (c := r⁻¹) (inv_ne_zero hr.ne')
  support_subset := by
    intro x hx
    apply (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' Ω x).mpr
    exact φ.support_subset (tsupport_comp_subset_preimage (f := fun y : (EuclideanSpace ℝ (Fin d)) => r⁻¹ • y)
      φ.toFun (continuous_const_smul _) hx)

/-- The physical derivative has exactly one inverse length factor. -/
theorem derivative_test (φ : H1Test Ω) {r : ℝ} (hr : 0 < r) (x e : (EuclideanSpace ℝ (Fin d))) :
    fderiv ℝ (test φ hr).toFun x e = r⁻¹ * fderiv ℝ φ.toFun (r⁻¹ • x) e := by
  let L : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have h := ((φ.smooth.differentiable (by simp) (L x)).hasFDerivAt.comp x (L.hasFDerivAt))
  change fderiv ℝ (φ.toFun ∘ L) x e = _
  rw [h.fderiv]
  simp [L]

private theorem integral_scale (f : (EuclideanSpace ℝ (Fin d)) → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in r • Ω, f (r⁻¹ • x)) = r^d * ∫ x in Ω, f x := by
  have h := Measure.setIntegral_comp_smul volume f (r • Ω) (inv_ne_zero hr.ne')
  rw [finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos hr d),
    ← mul_smul,inv_mul_cancel₀ hr.ne',one_smul,smul_eq_mul] at h
  exact h

/-- Pulling a lower bound back from rΩ multiplies it by r². -/
theorem pull_bound {r b : ℝ} (hr : 0 < r) (hb : SmoothBound (r • Ω) b) :
    SmoothBound Ω (b*r^2) := by
  intro φ
  have h := hb (test φ hr)
  have hm : (∫ x in r • Ω, ((test φ hr).toFun x)^2) = r^d * ∫ x in Ω, (φ.toFun x)^2 :=
    integral_scale (fun x => (φ.toFun x)^2) hr
  have he (i : Fin d) : (∫ x in r • Ω, (fderiv ℝ (test φ hr).toFun x (EuclideanSpace.single i 1))^2) =
      (r⁻¹^2*r^d) * ∫ x in Ω, (fderiv ℝ φ.toFun x (EuclideanSpace.single i 1))^2 := by
    simp_rw [derivative_test, mul_pow, integral_const_mul]
    rw [integral_scale (fun x => (fderiv ℝ φ.toFun x (EuclideanSpace.single i 1))^2) hr, mul_assoc]
  simp only [hm, he, ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_of_pos_left (show 0 < r⁻¹^2*r^d by positivity)).mp
  convert h using 1
  field_simp


private def embedTest (h : IsOpen Ω) (φ : H1Test Ω) : H10 h :=
  ⟨φ.toH1 h, (smoothH1Submodule h).le_topologicalClosure ⟨φ,rfl⟩⟩

private theorem mass (h : IsOpen Ω) (u : H10 h) :
    ‖H10.toL2 h u‖^2 = ∫ x in Ω, (H10.toL2 h u x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

private theorem energy (h : IsOpen Ω) (u : H10 h) :
    ‖DirichletGradient.gradient h u‖^2 =
      ∑ i : Fin d, ∫ x in Ω, (H1.partialL2 i u.val x)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (H1.partialL2 i u.val) (H1.partialL2 i u.val) = _
  rw [L2.inner_def]
  simp only [Real.inner_apply, sq]

private theorem test_mass (h : IsOpen Ω) (φ : H1Test Ω) :
    ‖H10.toL2 h (embedTest h φ)‖^2 = ∫ x in Ω, (φ.toFun x)^2 := by
  rw [mass]
  apply integral_congr_ae
  filter_upwards [φ.toH1_toL2_ae h] with x hx
  exact congrArg (fun a : ℝ => a^2) hx

private theorem test_energy (h : IsOpen Ω) (φ : H1Test Ω) :
    ‖DirichletGradient.gradient h (embedTest h φ)‖^2 =
      ∑ i : Fin d, ∫ x in Ω, (fderiv ℝ φ.toFun x (EuclideanSpace.single i 1))^2 := by
  rw [energy]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [φ.toH1_partialL2_ae h i] with x hx
  exact congrArg (fun a : ℝ => a^2) hx

/-- Smooth and full zero-trace Rayleigh inequalities are equivalent,
with precisely the same constant. -/
theorem bound_iff (h : IsOpen Ω) {b : ℝ} : SmoothBound Ω b ↔
    ∀ u : H10 h, b * ‖H10.toL2 h u‖^2 ≤ ‖DirichletGradient.gradient h u‖^2 := by
  constructor
  · intro hbound u
    obtain ⟨φ,hφ⟩ := H10.exists_smooth_approx h u
    have hlim : Tendsto (fun n => embedTest h (φ n)) atTop (𝓝 u) :=
      tendsto_subtype_rng.mpr hφ
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul
      ((((H10.toL2 h).continuous.tendsto u).comp hlim).norm.pow 2))
      ((((DirichletGradient.gradient h).continuous.tendsto u).comp hlim).norm.pow 2)
    intro n
    simpa only [Function.comp_apply, test_mass, test_energy] using hbound (φ n)
  · intro hbound φ
    simpa only [test_mass, test_energy] using hbound (embedTest h φ)

/-- The variational first value is the sharp lower bound on every nonempty open
set, including unbounded sets and every finite Euclidean dimension. -/
theorem isGreatest (h : IsOpen Ω) (hne : Ω.Nonempty) :
    IsGreatest {b : ℝ | SmoothBound Ω b} (principal Ω) := by
  let S := {b : ℝ | SmoothBound Ω b}
  have h0 : (0 : ℝ) ∈ S := (bound_iff h).mpr (fun u => by simp)
  have hS : S.Nonempty := ⟨0,h0⟩
  obtain ⟨u,hu⟩ := H10.exists_toL2_ne_zero h hne
  have hM : 0 < ‖H10.toL2 h u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hB : BddAbove S := ⟨‖DirichletGradient.gradient h u‖^2/‖H10.toL2 h u‖^2,
    fun b hb => (le_div_iff₀ hM).mpr ((bound_iff h).mp hb u)⟩
  refine ⟨(bound_iff h).mpr (fun v => ?_),fun b hb => le_csSup hB hb⟩
  by_cases hv : H10.toL2 h v = 0
  · simp [hv]
  have hm : 0 < ‖H10.toL2 h v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  apply (le_div_iff₀ hm).mp
  exact csSup_le hS (fun b hb => (le_div_iff₀ hm).mpr ((bound_iff h).mp hb v))

/-- Exact inverse-square law for the sharp physical Dirichlet Rayleigh value. -/
theorem principal_dilate (h : IsOpen Ω) (hne : Ω.Nonempty) {r : ℝ} (hr : 0 < r) :
    principal (r • Ω) = principal Ω / r^2 := by
  have h₁ := isGreatest h hne
  have h₂ := isGreatest (h.smul₀ hr.ne') (hne.image (fun x => r • x))
  have hforward := h₁.2 (pull_bound hr h₂.1)
  have hi := inv_pos.mpr hr
  have hback : SmoothBound (r⁻¹ • (r • Ω)) (principal Ω) := by
    simpa only [← mul_smul, inv_mul_cancel₀ hr.ne',one_smul] using
      (show SmoothBound Ω (principal Ω) from h₁.1)
  have hreverse := h₂.2 (pull_bound hi hback)
  apply le_antisymm ((le_div_iff₀ (sq_pos_of_pos hr)).mpr hforward)
  simpa only [inv_pow,div_eq_mul_inv] using hreverse

/-- Analytic dependence on the positive scale parameter for a genuinely varying domain. -/
theorem analyticAt_principal_dilate (h : IsOpen Ω) (hne : Ω.Nonempty) {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℝ (fun t : ℝ => principal (t • Ω)) r := by
  have H : AnalyticAt ℝ (fun t : ℝ => principal Ω / t^2) r :=
    analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero _ hr.ne')
  exact H.congr (by filter_upwards [Ioi_mem_nhds hr] with t ht using (principal_dilate h hne ht).symm)

/-- In dimensions at least three on bounded open domains, this sharp variational
value is attained by a genuine nonzero weak eigenfunction. -/
theorem principal_weakMode (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (hne : Ω.Nonempty) :
    0 < principal Ω ∧ ∃ u : H10 h, H10.toL2 h u ≠ 0 ∧ DirichletSpectrum.WeakMode h (principal Ω) u := by
  let : NeZero d := ⟨by intro hz; subst d; norm_num at hd⟩
  obtain ⟨b,hbpos,hl,u,hu,hw⟩ := DirichletSpectrum.first_eigenvalue h hb hd hne
  have hG := isGreatest h hne
  have hle : b ≤ principal Ω := hG.2 ((bound_iff h).mpr hl)
  have ht := (bound_iff h).mp hG.1 u
  have he : ‖DirichletGradient.gradient h u‖^2 = b * ‖H10.toL2 h u‖^2 := by
    rw [energy, mass]
    simpa only [sq] using hw u
  rw [he] at ht
  have eq := le_antisymm ((mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp ht) hle
  exact eq ▸ ⟨hbpos,u,hu,hw⟩

end PDELib.Elliptic.DirichletDilation
