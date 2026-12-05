import PDELibNextR25.Bubble.GeneralDomainWeakIdentification

/-!
# Classical identification and harmonic regularity derived from genuine weak data

Original private PDELib R25 proofs by OpenAI Codex /weak_identification_r25.
Actual weak uniqueness identifies the candidate with the constructed classical
Poisson field when its physical source is compact C². The harmonic special
case then has actual classical regularity, equals the original Perron lift,
and satisfies the true boundary maximum bound. No regularity or representation
is assumed for the weak candidate beyond closed-domain continuity. This does
not claim C² regularity for merely continuous sources. All inherited author
notices and private research scope are retained.
-/
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology
namespace PDELibNextR25.GeneralDomainWeakRegularity
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.WeakHarmonicMollifier
open PDELibNextR25.GeneralDomainWeakIdentification

/-- The actual classical solver is forced by the weak equation and trace. -/
theorem identify_classical (D : Domain) {f u : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hu : ContinuousOn u (closure D.region))
    (hw : SmoothWeakOn D.region u (fun _ => 0) (fun x => -f x)) :
    EqOn u (PDELibNextR24.GeneralDomainPoisson.solution D f u) (closure D.region) := by
  have hg := hu.mono frontier_subset_closure
  have H := PDELibNextR24.GeneralDomainPoisson.solve D hc hf hg
  apply same_source D hu H.1 hw (PDELibNextR24.GeneralDomainPoisson.smooth_weak D hc hf hg)
  exact H.2.2.1.symm

/-- Genuine interior C² and pointwise PDE for a weak candidate whose source
is compact C²; the candidate itself had no derivative premise. -/
theorem classical_regular (D : Domain) {f u : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hu : ContinuousOn u (closure D.region))
    (hw : SmoothWeakOn D.region u (fun _ => 0) (fun x => -f x)) :
    ∀x∈D.region,ContDiffAt ℝ 2 u x ∧ Laplacian.laplacian u x= -f x := by
  have H := identify_classical D hc hf hu hw
  have G := PDELibNextR24.GeneralDomainPoisson.solve D hc hf (hu.mono frontier_subset_closure)
  intro x hx
  have he : u =ᶠ[𝓝 x] PDELibNextR24.GeneralDomainPoisson.solution D f u := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact H (subset_closure hy)
  exact ⟨(G.2.1 x hx).1.congr_of_eventuallyEq he,
    (laplacian_congr_nhds he).self_of_nhds.trans (G.2.1 x hx).2⟩

/-- On the actual regular domain, a continuous weak harmonic field is genuinely
harmonic, with classical derivatives derived rather than assumed. -/
theorem harmonic_regular (D : Domain) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region)) (hw : WeakOn D.region u) :
    HarmonicContOnCl u D.region := by
  have he : SmoothWeakOn D.region u (fun _ => 0) (fun x => -(0:ℝ)) := by
    simpa only [neg_zero] using hw
  have H := classical_regular D HasCompactSupport.zero contDiff_const hu he
  refine ⟨fun x hx => ⟨(H x hx).1,?_⟩,hu⟩
  filter_upwards [D.isOpen.mem_nhds hx] with y hy
  simpa only [neg_zero,Pi.zero_apply] using (H y hy).2

/-- The weak candidate equals the actual geometric Perron extension of its trace. -/
theorem harmonic_eq_lift (D : Domain) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region)) (hw : WeakOn D.region u) :
    EqOn u (lift D u) (closure D.region) :=
  (PDELib.Elliptic.DomainPerron.envelope_eq D.isOpen D.compact
    (harmonic_regular D hu hw) (fun _ _ => rfl)).symm

/-- Physical boundary bounds control every actual weak harmonic candidate. -/
theorem harmonic_bounds (D : Domain) {u : ℂ → ℝ} {m M : ℝ}
    (hu : ContinuousOn u (closure D.region)) (hw : WeakOn D.region u)
    (hb : ∀x∈frontier D.region,m≤u x ∧ u x≤M) :
    ∀x∈closure D.region,m≤u x ∧ u x≤M := by
  have H := harmonic_eq_lift D hu hw
  have G := lift_bounds D (hu.mono frontier_subset_closure) hb
  intro x hx
  rw [H hx]
  exact G x hx

end PDELibNextR25.GeneralDomainWeakRegularity
