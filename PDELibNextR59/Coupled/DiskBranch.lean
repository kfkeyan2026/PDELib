import PDELibNextR59.Coupled.Synchronization
import PDELibNextR59.Coupled.LoadMultiplicity
import PDELibNextR58.Bubble.DiskSelected

/-!
# A synchronised concentrating branch for a cooperative exponential system

Original PDELib research contribution, prepared with OpenAI Codex. For private
research. The scalar projection, its classical equation and concentration
estimates are the credited PDELib R58 results. The original two-row system,
its comparison result and its interpretation in the selected family are
provided by PDELib. No independent peaks or two-component inverse are asserted.
-/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace PDELibNextR59.Coupled.DiskBranch
open Synchronization
open PDELibNextR7.MovingProjection (projected)
open PDELibNextR58
open DiskProjection (domain)

def field (δ : ℝ) : ℂ → ℝ := projected domain (δ^2) 0

def load (δ : ℝ) : ℝ := PDELibBubble.Disk.load (δ^2)

/-- Classical zero-Dirichlet meaning. The two rows are imposed separately on
the original fields, even when the cross coefficients have different values. -/
structure IsDirichletPair (a b ℓ : ℝ) (u v : ℂ → ℝ) : Prop where
  continuous_left : ContinuousOn u (closure domain.region)
  continuous_right : ContinuousOn v (closure domain.region)
  interior_left : ∀ x ∈ domain.region, ContDiffAt ℝ 2 u x
  interior_right : ∀ x ∈ domain.region, ContDiffAt ℝ 2 v x
  boundary_left : ∀ x ∈ frontier domain.region, u x = 0
  boundary_right : ∀ x ∈ frontier domain.region, v x = 0
  equations : RowsOn domain.region Real.exp a b ℓ u v (fun _ => 0) (fun _ => 0)

theorem isDirichletPair (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsDirichletPair a b (load δ) (field δ) (field δ) := by
  have hc : ContinuousOn (field δ) (closure domain.region) :=
    PDELibNextR37.ClosedProjectedData.projected_continuousOn domain hδ
      (by norm_num : (0:ℝ)<1) DiskProjection.separated
  have hd : ∀ x ∈ domain.region, ContDiffAt ℝ 2 (field δ) x := fun _ hx =>
    DiskProjection.projected_regularity (sq_pos_of_pos hδ) hx
  have hb : ∀ x ∈ frontier domain.region, field δ x = 0 := fun _ hx =>
    DiskProjection.projected_trace (sq_nonneg δ) hx
  refine ⟨hc, hc, hd, hd, hb, hb, ?_, ?_⟩
  · intro x hx
    simpa only [row_diag, add_zero, field, load] using
      DiskProjection.projected_gelfand (sq_pos_of_pos hδ) hx
  · intro x hx
    simpa only [row_diag, add_zero, field, load] using
      DiskProjection.projected_gelfand (sq_pos_of_pos hδ) hx

/-- All classical solutions are synchronised in the cross-dominant
and row-balance cases; the transverse component cannot support a separate peak. -/
theorem pair_eq {a b ℓ : ℝ} {u v : ℂ → ℝ} (H : IsDirichletPair a b ℓ u v)
    (hℓ : 0 < ℓ) (hab : 1 ≤ a+b) : EqOn u v (closure domain.region) := by
  exact synchronized domain.isOpen domain.compact H.continuous_left H.continuous_right
    H.interior_left H.interior_right H.equations (fun _ _ h => Real.exp_lt_exp.mpr h)
    hℓ hab (fun x hx => (H.boundary_left x hx).trans (H.boundary_right x hx).symm)

/-- For every small positive scale of the calibrated R58 family, the diagonal
field equals its actual selected total field on the closed disk. -/
theorem agrees_with_selected {M δ₀ δ : ℝ}
    {s : PDELibNextR45.PhysicalEquation.Parameter domain → PDELibNextR45.NonlinearBlock.State domain}
    (hc : DiskSelected.HasDiskCalibration M δ₀ s) (hδ : 0 < δ)
    (hsmall : δ < DiskState.threshold M δ₀) :
    EqOn (DiskSelected.branchField M δ₀ s δ) (field δ) (closure domain.region) :=
  fun _ hz => DiskSelected.branchField_eq_projected hc hδ hsmall hz

/-- The two nonlinear sources decay away from the centre. The bound is
uniform over the closed disk outside any chosen ball, for both rows. -/
theorem source_away (a : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    {x : ℂ} (hx : x ∈ closure domain.region) (hrx : r ≤ ‖x‖) :
    0 ≤ load δ * row Real.exp a (field δ x) (field δ x) ∧
    load δ * row Real.exp a (field δ x) (field δ x) ≤ 8*δ^2/r^4 := by
  simpa only [row_diag, load, field] using DiskConcentration.source_away_bound hδ hr hx hrx

/-- Two original equations, strict positivity of both components, load tending
to zero, blow-up of both central values and decay of both original sources.
All branch data are constructed; the only inputs are the two row weights. -/
theorem exists_concentrating_pair (a b : ℝ) :
    ∃ U V : ℝ → ℂ → ℝ,
      (∀ δ : ℝ, 0 < δ → IsDirichletPair a b (load δ) (U δ) (V δ) ∧
        0 < load δ ∧ ∀ x ∈ domain.region, 0 < U δ x ∧ 0 < V δ x) ∧
      Tendsto load (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun δ => U δ 0) (𝓝[>] (0:ℝ)) atTop ∧
      Tendsto (fun δ => V δ 0) (𝓝[>] (0:ℝ)) atTop ∧
      ∀ x ∈ closure domain.region, x ≠ 0 →
        Tendsto (fun δ => load δ * row Real.exp a (U δ x) (V δ x))
          (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        Tendsto (fun δ => load δ * row Real.exp b (V δ x) (U δ x))
          (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine ⟨field, field, ?_, DiskConcentration.load_tends_zero.mono_left nhdsWithin_le_nhds,
    DiskConcentration.centre_tends_atTop, DiskConcentration.centre_tends_atTop, ?_⟩
  · intro δ hδ
    refine ⟨isDirichletPair a b hδ, DiskState.load_pos hδ, ?_⟩
    intro x hx
    have h := DiskConcentration.projected_pos (sq_pos_of_pos hδ) hx
    exact ⟨h, h⟩
  · intro x hx hx0
    have h := DiskConcentration.source_tends_zero hx hx0
    constructor <;> simpa only [row_diag, load, field] using h

private theorem field_centre_sqrt {t : ℝ} (ht : 0 < t) :
    field (Real.sqrt t) 0 = PDELibBubble.Disk.profile t 0 0 := by
  rw [field, Real.sq_sqrt ht.le, DiskProjection.projected_eq _ DiskProjection.zero_mem_closure]
  simp

/-- For every prescribed load strictly between zero and two the same
two-row physical system has at least two positive zero-Dirichlet solutions,
distinguished by the strict inequality between their central values. -/
theorem two_pairs_at_load (a b : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (htwo : ℓ < 2) :
    ∃ U V : ℂ → ℝ,
      IsDirichletPair a b ℓ U U ∧ IsDirichletPair a b ℓ V V ∧ V 0 < U 0 ∧
      ∀ x ∈ domain.region, 0 < U x ∧ 0 < V x := by
  obtain ⟨t, r, ht, hr, hL, hR, hlt⟩ := LoadMultiplicity.two_scales hℓ htwo
  have solution (q : ℝ) (hq : 0 < q) (hload : PDELibBubble.Disk.load q = ℓ) :
      IsDirichletPair a b ℓ (field (Real.sqrt q)) (field (Real.sqrt q)) := by
    have hmatch : load (Real.sqrt q) = ℓ := by rw [load, Real.sq_sqrt hq.le, hload]
    rw [← hmatch]
    exact isDirichletPair a b (Real.sqrt_pos.mpr hq)
  refine ⟨field (Real.sqrt t), field (Real.sqrt r), solution t ht hL, solution r hr hR, ?_, ?_⟩
  · rw [field_centre_sqrt hr, field_centre_sqrt ht]
    exact hlt
  · intro x hx
    exact ⟨DiskConcentration.projected_pos (sq_pos_of_pos (Real.sqrt_pos.mpr ht)) hx,
      DiskConcentration.projected_pos (sq_pos_of_pos (Real.sqrt_pos.mpr hr)) hx⟩

end PDELibNextR59.Coupled.DiskBranch
