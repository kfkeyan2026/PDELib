module
public import PDELibNextR2.Variational.CriticalDirichletPS
public import PDELibNextR2.Variational.CriticalDirichletSubsequence
public import PDELibNextR2.Variational.CriticalWeakPower

/-! The complete below-threshold Palais–Smale compactness theorem for the
energy-critical real Dirichlet equation on bounded open sets in ℝ³. Energy
boundedness, the common weak/a.e. candidate and its PDE are proved here.
不预设序列有界、候选极限、逐点收敛或极限满足方程。 -/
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

/-- The critical Palais–Smale condition holds below the first concentration
level. The real H¹₀ sequence need only have convergent action and vanishing
dual residual. A strongly convergent subsequence and its critical weak
solution are both constructed. No boundary regularity or sign is needed. -/
theorem palais_smale (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → H10 hΩ}
    {c : ℝ} (hc : Tendsto (fun n => action hΩ (u n)) atTop (𝓝 c))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ n, 0 ≤ δ n)
    (hps : ∀ n (z : H10 hΩ), |form hΩ (u n) z - nonlinear hΩ (u n) z| ≤
      δ n * Real.sqrt (form hΩ z z))
    (hsmall : ‖inclusion hΩ hb‖^3*(3*c) < 1) :
    ∃ v : H10 hΩ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ action hΩ v = c ∧
      ∀ z : H10 hΩ, form hΩ v z = nonlinear hΩ v z := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B,hB⟩ := bounded_of_residual hΩ hb hc hδ hps
  obtain ⟨v,φ,hφ,hw,_,hae⟩ := exists_limit hΩ hb u B hB
  have weak (z : H10 hΩ) : form hΩ v z = nonlinear hΩ v z := by
    have htest : MemLp (H10.toL2 hΩ z) (ENNReal.ofReal 6) (volume.restrict Ω) := by
      simpa using H10.memLp_six hΩ z
    have hnl := CriticalWeakPower.quintic_pair (‖inclusion hΩ hb‖₊*B)
      (fun n => value_bound hΩ hb (u (φ n)) B (hB (φ n))) htest hae
    have h0 : Tendsto (fun n => form hΩ (u (φ n)) z - nonlinear hΩ (u (φ n)) z) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => hps (φ n) z)
      simpa using (hδ.comp hφ.tendsto_atTop).mul_const (Real.sqrt (form hΩ z z))
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hw z).sub hnl) h0)
  have strong := strong_at_critical_action hΩ hb B (fun n => hB (φ n)) hae hw
    (hc.comp hφ.tendsto_atTop) (hδ.comp hφ.tendsto_atTop) (fun n => hδpos (φ n))
    (fun n => hps (φ n)) weak hsmall
  exact ⟨v,φ,hφ,strong,tendsto_nhds_unique (((continuous_action hΩ hb).tendsto v).comp strong)
    (hc.comp hφ.tendsto_atTop),weak⟩

end PDELib.Variational.CriticalDirichletThreshold
