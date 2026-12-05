module
public import PDELibNextR4.Elliptic.PerronBarrier
public import PDELibNextR4.Elliptic.ExteriorBallGeometry
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # Exterior-disk regularity for the planar Perron boundary trace -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace Filter
open scoped Topology
namespace PDELib.Elliptic.DomainPerron

/-- A positive-radius exterior disk touching the boundary only at the specified
point gives the explicit logarithmic barrier. -/
theorem exterior_disk_barrier {Ω : Set ℂ} {c p : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ closure Ω, r ≤ ‖x-c‖) (ht : ‖p-c‖ = r)
    (hstrict : ∀ x ∈ frontier Ω, x ≠ p → r < ‖x-c‖) :
    Barrier Ω p (fun x => Real.log ‖x-c‖ - Real.log r) := by
  have hn (x : ℂ) (hx : x ∈ closure Ω) : x-c ≠ 0 := norm_pos_iff.mp (hr.trans_le (hsep _ hx))
  refine ⟨⟨fun x hx => ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
    (hn x (subset_closure hx))).sub (harmonicAt_const (Real.log r)), ?_⟩,by simp [ht],?_⟩
  · intro x hx
    have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z-c‖) x :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (hn x hx)
    exact hlog.1.continuousAt.continuousWithinAt.sub continuousWithinAt_const
  · intro x hx hxp
    exact sub_pos.mpr (Real.strictMonoOn_log hr (hr.trans (hstrict x hx hxp)) (hstrict x hx hxp))

/-- Boundary attainment by the Perron comparison envelope on any bounded open
plane domain satisfying the exterior disk condition at the chosen point. -/
theorem tendsto_envelope_exterior_disk {Ω : Set ℂ} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    {p c : ℂ} (hp : p ∈ frontier Ω) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ closure Ω, r ≤ ‖x-c‖) (ht : ‖p-c‖ = r)
    (hstrict : ∀ x ∈ frontier Ω, x ≠ p → r < ‖x-c‖) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier Ω)) : Tendsto (envelope Ω g) (𝓝[closure Ω] p) (𝓝 (g p)) :=
  tendsto_envelope_at_barrier hΩ hK hp hg (exterior_disk_barrier hr hsep ht hstrict)

/-- The ordinary exterior disk condition suffices, even if the original disk
touches the frontier at several points. Shrinking it toward the selected
contact point gives strict separation at all other points. -/
theorem tendsto_envelope_of_exterior_disk {Ω : Set ℂ} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    {p c : ℂ} (hp : p ∈ frontier Ω) {r : ℝ} (hr : 0 < r)
    (hdis : Disjoint (ball c r) Ω) (ht : ‖p-c‖ = r) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier Ω)) : Tendsto (envelope Ω g) (𝓝[closure Ω] p) (𝓝 (g p)) := by
  obtain ⟨a,ha,hs,hst⟩ := strict_exterior_ball hr hdis ht
  exact tendsto_envelope_exterior_disk hΩ hK hp (half_pos hr) hs ha
    (fun x hx hne => hst x (frontier_subset_closure hx) hne) hg

end PDELib.Elliptic.DomainPerron
