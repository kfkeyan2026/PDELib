module
public import PDELibNextR4.Elliptic.PerronSequence
public import PDELibNextR4.Elliptic.PerronBall

/-! # Interior harmonicity of the continuous Perron envelope on an arbitrary bounded planar open set
A countable sequence majorizes every strict pointwise lower bound. Its harmonic
replacements on each compactly contained ball remain competitors and converge
at every point of that closed ball to the very same supremum. Passing to the
Poisson integral proves interior harmonicity on this ball. -/
@[expose] public noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.DomainPerron

theorem harmonic_continuousEnvelope_planar {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier Ω)) : HarmonicOnNhd (continuousEnvelope Ω g) Ω := by
  classical
  obtain ⟨M,hM⟩ := (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure).exists_bound_of_continuousOn hg
  have hbound (x) (hx : x ∈ frontier Ω) : |g x| ≤ M := hM x hx
  obtain ⟨u,hu,hl,_,ht⟩ := exists_continuous_maximizing_sequence ho hc hbound
  intro x hx
  obtain ⟨t,ht0,htΩ⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let r := t/2
  have hr : 0 < r := half_pos ht0
  have hinside : closedBall x r ⊆ Ω := (closedBall_subset_ball (half_lt_self ht0)).trans htΩ
  have data (n : ℕ) : ContinuousOn (u n) (sphere x r) :=
    (hu n).continuous.mono (sphere_subset_closedBall.trans (hinside.trans subset_closure))
  choose H hH hboundary using fun n => exists_harmonic_ball x hr (data n)
  choose W hW hle heq _ using fun n => (hu n).harmonic_replacement ho hr hinside (hH n) (hboundary n)
  have hUpper (z) (hz : z ∈ frontier Ω) : g z ≤ M := (abs_le.mp (hbound z hz)).2
  have hnorm (n z) (hz : z ∈ sphere x r) : ‖H n z‖ ≤ M := by
    rw [Real.norm_eq_abs,← heq n (sphere_subset_closedBall hz)]
    exact abs_le.mpr ⟨(hl n z).trans (hle n z),
      continuous_upper ho hc (hW n) hUpper z (subset_closure (hinside (sphere_subset_closedBall hz)))⟩
  have hlim (z) (hz : z ∈ closedBall x r) : Tendsto (fun n => H n z) atTop (𝓝 (continuousEnvelope Ω g z)) := by
    have hzc := subset_closure (hinside hz)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (ht _ hzc) tendsto_const_nhds
    · intro n
      exact (hle n z).trans_eq (heq n hz)
    · intro n
      exact (heq n hz).symm.le.trans (continuous_le_envelope ho hc hUpper (hW n) hzc)
  exact harmonic_ball_of_bounded_pointwise_limit hr hH hnorm hlim x (mem_ball_self hr)

end PDELib.Elliptic.DomainPerron
