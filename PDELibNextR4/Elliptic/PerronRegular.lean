module
public import PDELibNextR4.Elliptic.PerronInterior

/-! # The classical Perron solution on a bounded planar domain with barriers
The continuous lower class is harmonic in the interior. A family of genuine
continuous harmonic minorants approaches the prescribed datum at each regular
boundary point. After establishing its boundary trace, comparison identifies
this solution with the larger, upper-semicontinuous Perron envelope. -/
@[expose] public noncomputable section
open Filter Set Metric InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.DomainPerron

private theorem lower_support {Ω : Set ℂ} (hc : IsCompact (closure Ω))
    {p : ℂ} (hp : p ∈ frontier Ω) {g b : ℂ → ℝ} (hg : ContinuousOn g (frontier Ω))
    (hb : Barrier Ω p b) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℂ → ℝ, ContinuousCompetitor Ω g u ∧ u p = g p - ε := by
  let t := fun z => max (g p-g z-ε) 0 / b z
  have hct : ContinuousOn t (frontier Ω) := by
    intro x hx
    by_cases he : x=p
    · subst x
      have hclose : ∀ᶠ y in 𝓝[frontier Ω] p, g p - ε < g y :=
        (hg p hp).tendsto.eventually (lt_mem_nhds (by linarith : g p-ε < g p))
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hclose] with y hy
      simp [t,hb.at_point,max_eq_right (by linarith : g p-g y-ε ≤ 0)]
    · exact (((continuousWithinAt_const.sub (hg x hx)).sub continuousWithinAt_const).max
        continuousWithinAt_const).div ((hb.harmonic.2.mono frontier_subset_closure) x hx)
        (hb.positive _ hx he).ne'
  obtain ⟨C,hC⟩ := (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure).exists_bound_of_continuousOn hct
  let u := fun z => g p-ε-C*b z
  have hhu : HarmonicContOnCl u Ω := (hb.harmonic.const_smul C).const_sub _
  refine ⟨u,⟨hhu.2,(competitor_of_harmonic hhu (eqOn_refl _ _)).compare,?_⟩,?_⟩
  · intro z hz
    by_cases he : z=p
    · subst z; simp [u,hb.at_point,hε.le]
    · have hbound : t z ≤ C := (le_abs_self _).trans (hC z hz)
      have hh := (le_max_left (g p-g z-ε) 0).trans ((div_le_iff₀ (hb.positive z hz he)).mp hbound)
      dsimp [u]; linarith
  · simp [u,hb.at_point]

/-- Boundary convergence of the continuous subfamily follows from genuine
continuous harmonic minorants and the barrier bound for the full class. -/
theorem continuousEnvelope_at_barrier {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {p : ℂ} (hp : p ∈ frontier Ω) {g b : ℂ → ℝ} (hg : ContinuousOn g (frontier Ω)) (hb : Barrier Ω p b) :
    Tendsto (continuousEnvelope Ω g) (𝓝[closure Ω] p) (𝓝 (g p)) := by
  obtain ⟨M,hM⟩ := (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure).exists_bound_of_continuousOn hg
  have hub (z) (hz : z ∈ frontier Ω) : g z ≤ M := (le_abs_self _).trans (hM z hz)
  have hlow : ContinuousCompetitor Ω g (fun _ => -M) :=
    continuous_constant (fun z hz => (abs_le.mp (hM z hz)).1)
  have hle (z) (hz : z ∈ closure Ω) : continuousEnvelope Ω g z ≤ envelope Ω g z := by
    apply csSup_le (show (continuousValues Ω g z).Nonempty from ⟨-M,_,hlow,rfl⟩)
    rintro _ ⟨v,hv,rfl⟩
    apply le_csSup (a := v z) ⟨M,?_⟩ (show ∃ w : ℂ → ℝ, Competitor Ω g w ∧ w z = v z from ⟨v,hv.toCompetitor,rfl⟩)
    rintro _ ⟨w,hw,rfl⟩
    exact HarmonicComparison.le_harmonic ho hc hw.upper hw.compare harmonicContOnCl_const
      (fun x hx => (hw.trace _ hx).trans (hub _ hx)) z hz
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨w,hw,hp'⟩ := lower_support hc hp hg hb (half_pos (sub_pos.mpr ht))
    have hgt : t < w p := by rw [hp']; linarith
    filter_upwards [self_mem_nhdsWithin,
      (hw.continuous p (frontier_subset_closure hp)).tendsto.eventually (lt_mem_nhds hgt)] with z hz h
    exact h.trans_le (continuous_le_envelope ho hc hub hw hz)
  · intro t ht
    filter_upwards [self_mem_nhdsWithin,(tendsto_envelope_at_barrier ho hc hp hg hb).eventually
      (gt_mem_nhds ht)] with z hz h
    exact (hle z hz).trans_lt h

/-- Every bounded planar open set with a harmonic barrier at each boundary
point has a unique continuous harmonic extension for every continuous
boundary datum. The full Perron envelope equals this extension everywhere on
the closure. -/
theorem solve_regular_planar {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (regular : ∀ p ∈ frontier Ω, ∃ b : ℂ → ℝ, Barrier Ω p b) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u Ω ∧ EqOn u g (frontier Ω) ∧
      EqOn (envelope Ω g) u (closure Ω) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v Ω → EqOn v g (frontier Ω) → EqOn v u (closure Ω) := by
  let P := continuousEnvelope Ω g
  have hH : HarmonicOnNhd P Ω := harmonic_continuousEnvelope_planar ho hc hg
  have hlim {p : ℂ} (hp : p ∈ frontier Ω) : Tendsto P (𝓝[closure Ω] p) (𝓝 (g p)) := by
    obtain ⟨b,hb⟩ := regular p hp
    exact continuousEnvelope_at_barrier ho hc hp hg hb
  have htrace : EqOn P g (frontier Ω) := by
    intro p hp
    have h : Tendsto (fun _ : Unit => P p) (pure ()) (𝓝 (g p)) :=
      (hlim hp).comp (tendsto_const_nhdsWithin (frontier_subset_closure hp))
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hP : HarmonicContOnCl P Ω := by
    refine ⟨hH,fun x hx => ?_⟩
    by_cases hi : x ∈ Ω
    · exact (hH x hi).1.continuousAt.continuousWithinAt
    · have hf : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hx,hi⟩
      change Tendsto P (𝓝[closure Ω] x) (𝓝 (P x))
      rw [htrace hf]
      exact hlim hf
  have he := envelope_eq ho hc hP htrace
  exact ⟨P,hP,htrace,he,fun _ hv hvb => (envelope_eq ho hc hv hvb).symm.trans he⟩

/-- The entire upper-semicontinuous comparison class has a harmonic envelope
inside the domain, and that envelope itself realizes the prescribed trace. -/
theorem classical_full_envelope_regular_planar {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (regular : ∀ p ∈ frontier Ω, ∃ b : ℂ → ℝ, Barrier Ω p b) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier Ω)) :
    HarmonicContOnCl (envelope Ω g) Ω ∧ EqOn (envelope Ω g) g (frontier Ω) := by
  obtain ⟨u,hu,ht,he,_⟩ := solve_regular_planar ho hc regular hg
  refine ⟨⟨?_,hu.2.congr he⟩,fun x hx => (he (frontier_subset_closure hx)).trans (ht hx)⟩
  intro x hx
  have hl : envelope Ω g =ᶠ[𝓝 x] u := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he (subset_closure hy)
  exact (harmonicAt_congr_nhds hl).mpr (hu.1 x hx)

end PDELib.Elliptic.DomainPerron
