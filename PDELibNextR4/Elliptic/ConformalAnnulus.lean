module
public import PDELibNextR4.Elliptic.AnnulusPerron

/-! # Classical Dirichlet and Perron solution on curved annular domains
An open partial homeomorphism defined on the closed annulus transports its two
boundary circles. Analyticity of the inverse on the image is enough to construct
the solution. Uniqueness and Perron equality follow by comparison on that image. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace
namespace PDELib.Elliptic.AnnulusDirichlet

/-- An arbitrary continuous frontier trace has a unique harmonic extension on
any chart image of a closed circular annulus with holomorphic inverse inside.
The extension agrees with the lower Perron envelope throughout the closure. -/
theorem solve_chart {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (e : OpenPartialHomeomorph ℂ ℂ)
    (hsrc : closedDomain q ⊆ e.source) (hinv : AnalyticOnNhd ℂ e.symm (e '' domain q))
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier (e '' domain q))) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u (e '' domain q) ∧ EqOn u g (frontier (e '' domain q)) ∧
      EqOn (DomainPerron.envelope (e '' domain q) g) u (closure (e '' domain q)) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v (e '' domain q) → EqOn v g (frontier (e '' domain q)) →
        EqOn v u (closure (e '' domain q)) := by
  let A := domain q
  let B := e '' A
  have hav : closure A ⊆ e.source := by simpa only [A,closure_domain hq hq1] using hsrc
  have has : A ⊆ e.source := subset_closure.trans hav
  have hao : IsOpen A := isOpen_domain _
  have hbo : IsOpen B := e.isOpen_image_of_subset_source hao has
  have hac : IsCompact (closure A) := isCompact_closure hq hq1
  have hbc : IsCompact (e '' closure A) := hac.image_of_continuousOn (e.continuousOn.mono hav)
  have hcl : closure B = e '' closure A :=
    (closure_minimal (image_mono subset_closure) hbc.isClosed).antisymm (e.continuousOn.mono hav).image_closure
  have hf : frontier B = e '' frontier A := by
    rw [hbo.frontier_eq,hao.frontier_eq,hcl]
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,fun hi => hn ⟨x,hi,rfl⟩⟩,rfl⟩
    · rintro ⟨x,⟨hx,hn⟩,rfl⟩
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      rintro ⟨y,hy,he⟩
      exact hn ((e.injOn (has hy) (hav hx) he) ▸ hy)
  have hpull : ContinuousOn (g ∘ e) (frontier A) := hg.comp
    (e.continuousOn.mono (frontier_subset_closure.trans hav)) (fun _ hx => hf ▸ mem_image_of_mem _ hx)
  obtain ⟨w,hw,htr,-,-⟩ := solve_perron hq hq1 hpull
  have hsol : HarmonicContOnCl (w ∘ e.symm) B := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      apply ConformalDirichlet.harmonic_comp _ (hinv _ (mem_image_of_mem _ hx))
      rw [e.left_inv (has hx)]
      exact hw.1 x hx
    · rw [hcl]
      have hs : e '' closure A ⊆ e.target := by
        rintro _ ⟨x,hx,rfl⟩
        exact e.map_source (hav hx)
      apply hw.2.comp (e.symm.continuousOn.mono hs)
      rintro _ ⟨x,hx,rfl⟩
      simpa only [e.left_inv (hav hx)] using hx
  have htrace : EqOn (w ∘ e.symm) g (frontier B) := by
    rw [hf]
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Function.comp_apply,e.left_inv (hav (frontier_subset_closure hx))] using htr hx
  have hcompact : IsCompact (closure B) := by rwa [hcl]
  have heq := DomainPerron.envelope_eq hbo hcompact hsol htrace
  exact ⟨_,hsol,htrace,heq,fun _ hv ht => (DomainPerron.envelope_eq hbo hcompact hv ht).symm.trans heq⟩

end PDELib.Elliptic.AnnulusDirichlet
