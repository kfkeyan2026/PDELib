module
public import PDELibNextR2.Variational.CriticalDirichletBounds
public import PDELibNextR2.Variational.HilbertCompactSubsequence
public import PDELib.FunctionSpaces.Sobolev.CompactOperator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Weak-gradient, strong L² and a.e. extraction on arbitrary bounded open
three-dimensional domains, for the same subsequence and the same H¹₀ limit.
临界质量与 Dirichlet 能量分裂的子列不需预先指定弱极限。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Variational.CriticalDirichletThreshold
variable {Ω : Set Point}
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

/-- Extract the gradient-weak and value-a.e. limit of any bounded sequence. -/
theorem exists_limit (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : ℕ → H10 hΩ) (B : ℝ≥0)
    (hB : ∀ n, form hΩ (u n) (u n) ≤ (B:ℝ)^2) :
    ∃ v : H10 hΩ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ z : H10 hΩ, Tendsto (fun n => form hΩ (u (φ n)) z) atTop (𝓝 (form hΩ v z))) ∧
      Tendsto (fun n => H10.toL2 hΩ (u (φ n))) atTop (𝓝 (H10.toL2 hΩ v)) ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => H10.toL2 hΩ (u (φ n)) x) atTop (𝓝 (H10.toL2 hΩ v x)) := by
  let : CompleteSpace (DirichletHilbert.Energy hΩ) := DirichletHilbert.complete hΩ hb
  let e := DirichletHilbert.equiv hΩ hb
  let L := (H10.toL2 hΩ).comp e.symm.toContinuousLinearMap
  have hem (z : H10 hΩ) : L (e z) = H10.toL2 hΩ z := by simp [L]
  have hcompact : IsCompactOperator L := (H10.isCompactOperator_toL2 hΩ hb).comp_clm _
  have b (n : ℕ) : ‖e (u n)‖ ≤ (B:ℝ) := (sq_le_sq₀ (norm_nonneg _) B.coe_nonneg).mp
    ((energy_norm_sq hΩ hb (u n)).trans_le (hB n))
  obtain ⟨w,φ,hφ,hweak,him⟩ := HilbertCompactSubsequence.exists_weak_and_strong_image L hcompact
    (fun n => e (u n)) b
  obtain ⟨v,rfl⟩ := e.surjective w
  simp only [hem] at him
  obtain ⟨σ,hσ,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp him).exists_seq_tendsto_ae
  refine ⟨v,φ ∘ σ,hφ.comp hσ,fun z => ?_,him.comp hσ.tendsto_atTop,hpoint⟩
  have hp (a : H10 hΩ) : (innerSL ℝ (e z)) (e a) = form hΩ a z :=
    (real_inner_comm _ _).trans (DirichletHilbert.dirichlet_form hΩ hb a z)
  have h := (hweak (innerSL ℝ (e z))).comp hσ.tendsto_atTop
  simpa only [Function.comp_def,hp] using h

/-- Simultaneous physical mass and energy splitting on a subsequence of
every bounded Dirichlet sequence, with an actual H¹₀ residual. -/
theorem exists_splitting (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : ℕ → H10 hΩ) (B : ℝ≥0)
    (hB : ∀ n, form hΩ (u n) (u n) ≤ (B:ℝ)^2) :
    ∃ v : H10 hΩ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => form hΩ (u (φ n)) (u (φ n))-form hΩ (u (φ n)-v) (u (φ n)-v)-form hΩ v v)
        atTop (𝓝 0) ∧
      Tendsto (fun n => mass hΩ (u (φ n))-mass hΩ (u (φ n)-v)-mass hΩ v) atTop (𝓝 0) := by
  obtain ⟨v,φ,hφ,hw,_,ha⟩ := exists_limit hΩ hb u B hB
  exact ⟨v,φ,hφ,splitting hΩ hb B (fun n => hB (φ n)) ha hw⟩

end PDELib.Variational.CriticalDirichletThreshold
