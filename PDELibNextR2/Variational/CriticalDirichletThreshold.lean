module
public import PDELibNextR2.Variational.CriticalDefect
public import PDELib.FunctionSpaces.Sobolev.DirichletHilbert
public import PDELib.FunctionSpaces.Sobolev.CriticalInclusion

/-! Critical Dirichlet mass and energy on bounded open sets in dimension three.
在三维有界开集上的临界能量分解，以及低于最佳 Sobolev 阈值的强收敛。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Variational.CriticalDirichletThreshold
abbrev Point := EuclideanSpace ℝ (Fin 3)
variable {Ω : Set Point}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩

/-- The critical embedding, with the physical Dirichlet norm as source norm.
Its operator norm is the best constant in the critical embedding inequality. -/
def inclusion (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    DirichletHilbert.Energy hΩ →L[ℝ] DomainLp (ENNReal.ofReal 6) Ω :=
  (H10.criticalInclusion hΩ (by norm_num) (by norm_num)).comp
    (DirichletHilbert.equiv hΩ hb).symm.toContinuousLinearMap

/-- Quadratic Dirichlet form given by integrals of the weak partials. -/
def form (hΩ : IsOpen Ω) (u v : H10 hΩ) : ℝ :=
  ∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x

/-- Critical mass of the L² representative of the zero-trace function. -/
def mass (hΩ : IsOpen Ω) (u : H10 hΩ) : ℝ := ∫ x in Ω, |H10.toL2 hΩ u x|^6

private theorem inc_ae (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ) :
    inclusion hΩ hb (DirichletHilbert.equiv hΩ hb u) =ᵐ[volume.restrict Ω] H10.toL2 hΩ u := by
  simpa only [inclusion,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using
    H10.criticalInclusion_ae hΩ (q := ENNReal.ofReal 6) (by norm_num) (by norm_num) u

private theorem kin_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ) :
    ‖DirichletHilbert.equiv hΩ hb u‖^2 = form hΩ u u :=
  (real_inner_self_eq_norm_sq _).symm.trans (DirichletHilbert.dirichlet_form hΩ hb u u)

private theorem mass_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ) :
    ‖inclusion hΩ hb (DirichletHilbert.equiv hΩ hb u)‖^6 = mass hΩ u := by
  let U := inclusion hΩ hb (DirichletHilbert.equiv hΩ hb u)
  have h := BrezisLieb.norm_power_eq_integral (p := (6:ℝ)) (by norm_num) (Lp.memLp U)
  change ‖U‖^(6:ℝ) = _ at h
  simp only [Real.rpow_ofNat] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [inc_ae hΩ hb u] with x hx using congrArg (fun t : ℝ => |t|^6) hx

private theorem inc_tendsto (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → H10 hΩ} {v : H10 hΩ}
    (h : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => H10.toL2 hΩ (u n) x) atTop (𝓝 (H10.toL2 hΩ v x))) :
    ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => inclusion hΩ hb (DirichletHilbert.equiv hΩ hb (u n)) x)
      atTop (𝓝 (inclusion hΩ hb (DirichletHilbert.equiv hΩ hb v) x)) := by
  filter_upwards [h,inc_ae hΩ hb v,ae_all_iff.mpr (fun n => inc_ae hΩ hb (u n))] with x hx hv hu
  rw [hv]
  exact hx.congr fun n => (hu n).symm

/-- The physical Dirichlet energy and critical mass split along the original
sequence without compactness of the critical inclusion. -/
theorem splitting (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → H10 hΩ} {v : H10 hΩ} (B : ℝ≥0) (hB : ∀ n, form hΩ (u n) (u n) ≤ (B:ℝ)^2)
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => H10.toL2 hΩ (u n) x) atTop (𝓝 (H10.toL2 hΩ v x)))
    (hw : ∀ z : H10 hΩ, Tendsto (fun n => form hΩ (u n) z) atTop (𝓝 (form hΩ v z))) :
    Tendsto (fun n => form hΩ (u n) (u n) - form hΩ (u n-v) (u n-v) - form hΩ v v)
      atTop (𝓝 0) ∧
    Tendsto (fun n => mass hΩ (u n) - mass hΩ (u n-v) - mass hΩ v) atTop (𝓝 0) := by
  let e := DirichletHilbert.equiv hΩ hb
  let j := inclusion hΩ hb
  have es (a b : H10 hΩ) : e (a-b) = e a-e b := by
    apply eq_sub_iff_add_eq.mpr
    rw [← e.map_add]
    exact congrArg e (sub_add_cancel a b)
  have eu (n : ℕ) : ‖e (u n)‖ ≤ (B:ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) B.coe_nonneg).mp ((kin_eq hΩ hb (u n)).trans_le (hB n))
  constructor
  · have h := CriticalDefect.norm_sq_splitting (u := fun n => e (u n)) (v := e v)
      (by simpa only [e,form,DirichletHilbert.dirichlet_form] using hw v)
    simpa only [← es,e,kin_eq] using h
  · have h := CriticalDefect.lp_splitting (p := (6:ℝ)) (by norm_num) (fun n => j (e (u n))) (j (e v))
      (‖j‖₊ * B) (fun n =>
        (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (eu n) (NNReal.coe_nonneg ‖j‖₊))) (inc_tendsto hΩ hb hae)
    simpa only [← j.map_sub,← es,Real.rpow_ofNat,j,e,mass_eq] using h

/-- Strong convergence of a bounded, critically balanced Dirichlet sequence
below the concentration threshold `1 / ‖j‖³`. Assumes weak convergence of the
gradient pairings, a.e. convergence of values, and the displayed energy/Nehari
balances. There is no concentration, compactness, or residual-limit premise. -/
theorem strong_below (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → H10 hΩ} {v : H10 hΩ} (B : ℝ≥0) (hB : ∀ n, form hΩ (u n) (u n) ≤ (B:ℝ)^2)
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => H10.toL2 hΩ (u n) x) atTop (𝓝 (H10.toL2 hΩ v x)))
    (hw : ∀ z : H10 hΩ, Tendsto (fun n => form hΩ (u n) z) atTop (𝓝 (form hΩ v z)))
    {A : ℝ} (hA : Tendsto (fun n => form hΩ (u n) (u n)) atTop (𝓝 A))
    (hbalance : Tendsto (fun n => form hΩ (u n) (u n) - mass hΩ (u n)) atTop (𝓝 0))
    (hv : form hΩ v v = mass hΩ v) (hsmall : ‖inclusion hΩ hb‖^3*A < 1) :
    Tendsto u atTop (𝓝 v) := by
  let e := DirichletHilbert.equiv hΩ hb
  have h := CriticalDefect.strong_below_six (inclusion hΩ hb) (u := fun n => e (u n)) (v := e v)
    B (fun n => (sq_le_sq₀ (norm_nonneg _) B.coe_nonneg).mp ((kin_eq hΩ hb (u n)).trans_le (hB n)))
    (inc_tendsto hΩ hb hae)
    (by simpa only [e,form,DirichletHilbert.dirichlet_form] using hw v)
    (by simpa only [e,kin_eq] using hA)
    (by simpa only [e,kin_eq,mass_eq] using hbalance)
    (by simpa only [e,kin_eq,mass_eq] using hv) hsmall
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    ((e.symm.continuous.tendsto (e v)).comp h)

end PDELib.Variational.CriticalDirichletThreshold
