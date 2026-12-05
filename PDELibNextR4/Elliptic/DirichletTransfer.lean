module
public import PDELibNextR4.Elliptic.AnnulusPerron

/-! # Conformal transport of continuous Dirichlet data between planar domains
The holomorphic coordinate is only defined on the open source. Its separate
homeomorphic extension to the closure transports the actual frontier. A solved
bounded model supplies harmonic extensions for all continuous boundary data.
The annulus specialization uses the explicitly constructed two-trace solution. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace Filter
open scoped Topology
namespace PDELib.Elliptic.DirichletTransfer

private def fromSet {s : Set ℂ} (a : s → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ s then a ⟨z,h⟩ else 0

private theorem fromSet_mem {s : Set ℂ} (a : s → ℂ) {z : ℂ} (h : z ∈ s) :
    fromSet a z = a ⟨z,h⟩ := by simp [fromSet,h]

private theorem continuousOn_fromSet {s : Set ℂ} {a : s → ℂ} (ha : Continuous a) :
    ContinuousOn (fromSet a) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert ha using 1
  funext z
  exact fromSet_mem a z.property

/-- Solvability for every continuous trace is preserved by an interior
holomorphic coordinate that extends homeomorphically to the closures. -/
theorem solve (f : OpenPartialHomeomorph ℂ ℂ) (hK : IsCompact (closure f.target))
    (hf : DifferentiableOn ℂ f f.source) (F : closure f.source ≃ₜ closure f.target)
    (he : ∀ z (hz : z ∈ f.source), (F ⟨z,subset_closure hz⟩ : ℂ) = f z)
    (model : ∀ k : ℂ → ℝ, ContinuousOn k (frontier f.target) →
      ∃ w : ℂ → ℝ, HarmonicContOnCl w f.target ∧ EqOn w k (frontier f.target))
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier f.source)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u f.source ∧ EqOn u g (frontier f.source) ∧
      EqOn (DomainPerron.envelope f.source g) u (closure f.source) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v f.source → EqOn v g (frontier f.source) →
        EqOn v u (closure f.source) := by
  let A := fromSet (fun z => (F z : ℂ))
  let B := fromSet (fun z => (F.symm z : ℂ))
  have hA : ContinuousOn A (closure f.source) := continuousOn_fromSet (continuous_subtype_val.comp F.continuous)
  have hB : ContinuousOn B (closure f.target) := continuousOn_fromSet (continuous_subtype_val.comp F.symm.continuous)
  have ha {z : ℂ} (hz : z ∈ closure f.source) : A z = (F ⟨z,hz⟩ : ℂ) := fromSet_mem _ hz
  have hb {z : ℂ} (hz : z ∈ closure f.target) : B z = (F.symm ⟨z,hz⟩ : ℂ) := fromSet_mem _ hz
  have hmapsA {z : ℂ} (hz : z ∈ closure f.source) : A z ∈ closure f.target := ha hz ▸ (F ⟨z,hz⟩).property
  have hmapsB {z : ℂ} (hz : z ∈ closure f.target) : B z ∈ closure f.source := hb hz ▸ (F.symm ⟨z,hz⟩).property
  have hAB {z : ℂ} (hz : z ∈ closure f.target) : A (B z) = z := by
    rw [hb hz,ha (F.symm ⟨z,hz⟩).property]
    exact congrArg Subtype.val (F.apply_symm_apply ⟨z,hz⟩)
  have hBA {z : ℂ} (hz : z ∈ closure f.source) : B (A z) = z := by
    rw [ha hz,hb (F ⟨z,hz⟩).property]
    exact congrArg Subtype.val (F.symm_apply_apply ⟨z,hz⟩)
  have heq {z : ℂ} (hz : z ∈ f.source) : A z = f z := (ha (subset_closure hz)).trans (he z hz)
  have hin {z : ℂ} (hz : z ∈ f.source) : A z ∈ f.target := heq hz ▸ f.map_source hz
  have hback {z : ℂ} (hz : z ∈ f.target) : B z ∈ f.source := by
    have hy := f.map_target hz
    have hr : A (f.symm z) = z := (heq hy).trans (f.right_inv hz)
    rw [← hr,hBA (subset_closure hy)]
    exact hy
  have hbdy {z : ℂ} (hz : z ∈ frontier f.target) : B z ∈ frontier f.source := by
    rw [f.open_target.frontier_eq] at hz
    rw [f.open_source.frontier_eq]
    exact ⟨hmapsB hz.1, fun hi => hz.2 (hAB hz.1 ▸ hin hi)⟩
  have hfwd {z : ℂ} (hz : z ∈ frontier f.source) : A z ∈ frontier f.target := by
    rw [f.open_source.frontier_eq] at hz
    rw [f.open_target.frontier_eq]
    exact ⟨hmapsA hz.1,fun hi => hz.2 (hBA hz.1 ▸ hback hi)⟩
  obtain ⟨H,hH,hbd⟩ := model (g ∘ B)
    (hg.comp (hB.mono frontier_subset_closure) (fun _ hz => hbdy hz))
  have hsol : HarmonicContOnCl (H ∘ A) f.source := by
    refine ⟨?_,?_⟩
    · intro z hz
      have hlocal : (H ∘ f) =ᶠ[𝓝 z] (H ∘ A) := by
        filter_upwards [f.open_source.mem_nhds hz] with x hx
        exact congrArg H (heq hx).symm
      exact (harmonicAt_congr_nhds hlocal).mp (ConformalDirichlet.harmonic_comp
        (hH.1 _ (heq hz ▸ hin hz)) (hf.analyticAt (f.open_source.mem_nhds hz)))
    · exact hH.2.comp hA (fun _ hx => hmapsA hx)
  have htrace : EqOn (H ∘ A) g (frontier f.source) := by
    intro z hz
    exact (hbd (hfwd hz)).trans
      (congrArg g (hBA (frontier_subset_closure hz)))
  have hc : IsCompact (closure f.source) := by
    have hj : B '' closure f.target = closure f.source := Subset.antisymm
      (image_subset_iff.mpr (fun _ hz => hmapsB hz)) (fun z hz => ⟨A z,hmapsA hz,hBA hz⟩)
    exact hj ▸ hK.image_of_continuousOn hB
  have henv := DomainPerron.envelope_eq f.open_source hc hsol htrace
  exact ⟨_,hsol,htrace,henv,fun _ hv hvt => (DomainPerron.envelope_eq f.open_source hc hv hvt).symm.trans henv⟩

/-- Any planar region conformally equivalent to an annulus through a coordinate
extending homeomorphically to the boundary has a unique classical Dirichlet
extension of each continuous trace. The comparison envelope equals it everywhere
on the closure. No candidate harmonic solution on either domain is assumed. -/
theorem solve_annulus {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (f : OpenPartialHomeomorph ℂ ℂ)
    (ht : f.target = AnnulusDirichlet.domain q) (hf : DifferentiableOn ℂ f f.source)
    (F : closure f.source ≃ₜ closure f.target)
    (he : ∀ z (hz : z ∈ f.source), (F ⟨z,subset_closure hz⟩ : ℂ) = f z)
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier f.source)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u f.source ∧ EqOn u g (frontier f.source) ∧
      EqOn (DomainPerron.envelope f.source g) u (closure f.source) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v f.source → EqOn v g (frontier f.source) →
        EqOn v u (closure f.source) := by
  apply solve f (ht ▸ AnnulusDirichlet.isCompact_closure hq hq1) hf F he _ hg
  rw [ht]
  intro k hk
  obtain ⟨u,hu,hb,_,_⟩ := AnnulusDirichlet.solve_perron hq hq1 hk
  exact ⟨u,hu,hb⟩

end PDELib.Elliptic.DirichletTransfer
