module
public import PDELibNextR4.Elliptic.DomainPerron

/-! # Boundary convergence of the lower Perron envelope from a harmonic barrier
Boundary convergence uses only compactness, continuity of the boundary datum,
a single barrier at the specified point and comparison on interior balls. No
solution of the Dirichlet problem on the domain is assumed. -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace Filter
open scoped Topology
namespace PDELib.Elliptic.DomainPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A boundary barrier that is harmonic in the domain and continuous on its closure. -/
structure Barrier (Ω : Set E) (p : E) (b : E → ℝ) : Prop where
  harmonic : HarmonicContOnCl b Ω
  at_point : b p = 0
  positive : ∀ x ∈ frontier Ω, x ≠ p → 0 < b x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem bound_trace {K : Set E} (hK : IsCompact K) {p : E} (hp : p ∈ K)
    {g b : E → ℝ} (hg : ContinuousOn g K) (hb : ContinuousOn b K)
    (hz : b p = 0) (hpos : ∀ x ∈ K, x ≠ p → 0 < b x) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |g x-g p| ≤ ε + C*b x := by
  let t := fun x => max (|g x-g p|-ε) 0 / b x
  have ht : ContinuousOn t K := by
    intro x hx
    by_cases hxp : x = p
    · subst x
      have hclose : ∀ᶠ z in 𝓝[K] p, |g z-g p| < ε := by
        simpa only [mem_ball,Real.dist_eq] using ((hg p hp).tendsto.eventually (Metric.ball_mem_nhds (g p) he))
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hclose] with y hy
      simp [t,hz,max_eq_right (sub_nonpos.mpr hy.le)]
    · exact (((((hg x hx).sub continuousWithinAt_const).abs.sub continuousWithinAt_const).max
          continuousWithinAt_const).div (hb x hx) (hpos x hx hxp).ne')
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ht
  refine ⟨C,(norm_nonneg _).trans (hC p hp),?_⟩
  intro x hx
  by_cases hxp : x = p
  · subst x; simp [hz,he.le]
  · have hb' := hpos x hx hxp
    have hC' : t x ≤ C := (le_abs_self _).trans (hC x hx)
    have hr := (div_le_iff₀ hb').1 hC'
    have := (le_max_left _ _).trans hr
    linarith

/-- Global affine upper and lower barriers squeeze the Perron envelope with an
arbitrarily small error at the base point. -/
theorem envelope_barrier_bound {Ω : Set E} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    {p : E} (hp : p ∈ frontier Ω) {g b : E → ℝ} (hg : ContinuousOn g (frontier Ω))
    (hb : Barrier Ω p b) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |envelope Ω g x - g p| ≤ ε + C*b x := by
  obtain ⟨C,hC,hw⟩ := bound_trace (hK.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    hp hg (hb.harmonic.2.mono frontier_subset_closure) hb.at_point hb.positive he
  let l : E → ℝ := fun x => (g p - ε) - C*b x
  let h : E → ℝ := fun x => (g p + ε) + C*b x
  have hl : HarmonicContOnCl l Ω := (hb.harmonic.const_smul C).const_sub _
  have hh : HarmonicContOnCl h Ω := harmonicContOnCl_const.add (hb.harmonic.const_smul C)
  have hlow : Competitor Ω g l := ⟨hl.2.upperSemicontinuousOn,
    (competitor_of_harmonic hl (eqOn_refl _ _)).compare, fun y hy => by
      have := (abs_le.mp (hw y hy)).1; dsimp [l]; linarith⟩
  refine ⟨C,hC,fun x hx => ?_⟩
  let V := {a | ∃ v : E → ℝ, Competitor Ω g v ∧ v x = a}
  have hm : l x ∈ V := ⟨l,hlow,rfl⟩
  have hu : h x ∈ upperBounds V := by
    rintro _ ⟨v,hv,rfl⟩
    apply HarmonicComparison.le_harmonic hΩ hK hv.upper hv.compare hh _ x hx
    intro y hy
    have := (abs_le.mp (hw y hy)).2
    have := hv.trace y hy
    dsimp [h]; linarith
  have h1 : l x ≤ envelope Ω g x := le_csSup ⟨_,hu⟩ hm
  have h2 : envelope Ω g x ≤ h x := csSup_le ⟨_,hm⟩ hu
  dsimp [l] at h1
  dsimp [h] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A harmonic barrier implies attainment of arbitrary continuous boundary
values by the Perron envelope from the entire closed domain. -/
theorem tendsto_envelope_at_barrier {Ω : Set E} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    {p : E} (hp : p ∈ frontier Ω) {g b : E → ℝ} (hg : ContinuousOn g (frontier Ω))
    (hb : Barrier Ω p b) : Tendsto (envelope Ω g) (𝓝[closure Ω] p) (𝓝 (g p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,_,hw⟩ := envelope_barrier_bound hΩ hK hp hg hb (half_pos he)
  have hc : Tendsto (fun x => C * b x) (𝓝[closure Ω] p) (𝓝 0) := by
    simpa [hb.at_point] using (hb.harmonic.2 p (frontier_subset_closure hp)).tendsto.const_mul C
  filter_upwards [self_mem_nhdsWithin, hc.eventually_lt_const (half_pos he)] with x hx hb'
  rw [Real.dist_eq]
  linarith [hw x hx]

end PDELib.Elliptic.DomainPerron
