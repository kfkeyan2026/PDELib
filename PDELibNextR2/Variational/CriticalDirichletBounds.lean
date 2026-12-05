module
public import PDELibNextR2.Variational.CriticalDirichletPS

/-! Energy bounds from the Palais–Smale data and concrete norm formulae for
the critical Sobolev embedding on bounded three-dimensional domains.
从临界作用量与残差推导能量有界性。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Variational.CriticalDirichletThreshold
variable {Ω : Set Point}
local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

theorem energy_norm_sq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (z : H10 hΩ) :
    ‖DirichletHilbert.equiv hΩ hb z‖^2 = form hΩ z z :=
  (real_inner_self_eq_norm_sq _).symm.trans (DirichletHilbert.dirichlet_form hΩ hb z z)

theorem energy_inclusion_ae (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ) :
    inclusion hΩ hb (DirichletHilbert.equiv hΩ hb u) =ᵐ[volume.restrict Ω] H10.toL2 hΩ u := by
  simpa only [inclusion,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using
    H10.criticalInclusion_ae hΩ (q := ENNReal.ofReal 6) (by norm_num) (by norm_num) u

theorem mass_norm_six (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ) :
    ‖inclusion hΩ hb (DirichletHilbert.equiv hΩ hb u)‖^6 = mass hΩ u := by
  let U := inclusion hΩ hb (DirichletHilbert.equiv hΩ hb u)
  have h := BrezisLieb.norm_power_eq_integral (p := (6:ℝ)) (by norm_num) (Lp.memLp U)
  change ‖U‖^(6:ℝ) = _ at h
  simp only [Real.rpow_ofNat] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [energy_inclusion_ae hΩ hb u] with x hx using congrArg (fun t : ℝ => |t|^6) hx

/-- Finite action and a residual tending to zero force a uniform Dirichlet
energy bound. This step uses the sixth-degree homogeneity of the potential. -/
theorem bounded_of_residual (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → H10 hΩ}
    {c : ℝ} (hc : Tendsto (fun n => action hΩ (u n)) atTop (𝓝 c))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hps : ∀ n (z : H10 hΩ), |form hΩ (u n) z - nonlinear hΩ (u n) z| ≤
      δ n * Real.sqrt (form hΩ z z)) :
    ∃ B : ℝ≥0, ∀ n, form hΩ (u n) (u n) ≤ (B:ℝ)^2 := by
  obtain ⟨M,hM,hj⟩ := (Metric.isBounded_range_of_tendsto _ hc).exists_pos_norm_le
  obtain ⟨N,_,hd⟩ := (Metric.isBounded_range_of_tendsto _ hδ).exists_pos_norm_le
  let C := 6*M+N^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨Real.sqrt C,Real.sqrt_nonneg C⟩,fun n => ?_⟩
  change form hΩ (u n) (u n) ≤ Real.sqrt C ^ 2
  rw [Real.sq_sqrt hC]
  have hE : 0 ≤ form hΩ (u n) (u n) := (sq_nonneg _).trans_eq (energy_norm_sq hΩ hb _)
  have hJ : action hΩ (u n) ≤ M := (le_abs_self _).trans (hj _ ⟨n,rfl⟩)
  have hN : δ n ≤ N := (le_abs_self _).trans (hd _ ⟨n,rfl⟩)
  have h := (abs_le.mp (hps n (u n))).1
  rw [nonlinear_self] at h
  dsimp only [action] at hJ
  dsimp [C]
  nlinarith only [hM.le,hJ,h,mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg (form hΩ (u n) (u n))),
    sq_nonneg (Real.sqrt (form hΩ (u n) (u n))-N), Real.sq_sqrt hE,sq_nonneg N]

theorem value_bound (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ)
    (B : ℝ≥0) (hB : form hΩ u u ≤ (B:ℝ)^2) :
    eLpNorm (H10.toL2 hΩ u) (ENNReal.ofReal 6) (volume.restrict Ω) ≤
      ((‖inclusion hΩ hb‖₊*B : ℝ≥0) : ℝ≥0∞) := by
  let e := DirichletHilbert.equiv hΩ hb
  let j := inclusion hΩ hb
  have hem := energy_inclusion_ae hΩ hb u
  have hu : ‖e u‖ ≤ (B:ℝ) := (sq_le_sq₀ (norm_nonneg _) B.coe_nonneg).mp
    ((energy_norm_sq hΩ hb u).trans_le hB)
  rw [← eLpNorm_congr_ae hem,← Lp.eNorm_def,eNorm_eq_nnNorm]
  apply ENNReal.coe_le_coe.mpr
  exact (j.le_opNorm (e u)).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg j))

/-- Continuity of the critical action for the standard H¹₀ graph norm. -/
theorem continuous_action (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) : Continuous (action hΩ) := by
  let e := DirichletHilbert.equiv hΩ hb
  let j := inclusion hΩ hb
  have h : Continuous (fun z : H10 hΩ => ‖e z‖^2/2-‖j (e z)‖^6/6) :=
    ((e.continuous.norm.pow 2).div_const 2).sub ((((j.continuous.comp e.continuous).norm).pow 6).div_const 6)
  exact h.congr fun z => by
    rw [mass_norm_six,energy_norm_sq]; rfl

end PDELib.Variational.CriticalDirichletThreshold
