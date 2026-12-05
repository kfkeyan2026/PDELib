module
public import PDELibNextR4.Elliptic.AnnulusDirichlet
public import PDELibNextR4.Elliptic.DomainPerron

/-! # Full Perron envelope and unique classical extension on the annulus -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.AnnulusDirichlet

/-- For arbitrary continuous data on both boundary circles, the entire Perron
envelope is classical and attains the data. The continuous harmonic extension
is unique on the whole closed annulus. -/
theorem solve_perron {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier (domain q))) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u (domain q) ∧ EqOn u g (frontier (domain q)) ∧
      EqOn (DomainPerron.envelope (domain q) g) u (closedDomain q) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v (domain q) → EqOn v g (frontier (domain q)) →
        EqOn v u (closedDomain q) := by
  have hI : sphere (0 : ℂ) q ⊆ frontier (domain q) := fun z hz => by
    rw [frontier_domain hq hq1]; exact Or.inl (by simpa using mem_sphere.mp hz)
  have hO : sphere (0 : ℂ) 1 ⊆ frontier (domain q) := fun z hz => by
    rw [frontier_domain hq hq1]; exact Or.inr (by simpa using mem_sphere.mp hz)
  obtain ⟨u,hu,hi,ho⟩ := exists_two_traces hq hq1 (hg.mono hO) (hg.mono hI)
  have ht : EqOn u g (frontier (domain q)) := by
    intro z hz
    rw [frontier_domain hq hq1] at hz
    rcases hz with hz | hz
    · exact hi (by simpa [mem_sphere] using hz)
    · exact ho (by simpa [mem_sphere] using hz)
  have he := DomainPerron.envelope_eq (isOpen_domain q) (isCompact_closure hq hq1) hu ht
  rw [← closure_domain hq hq1]
  exact ⟨u,hu,ht,he,fun _ hv hvt => (DomainPerron.envelope_eq (isOpen_domain q)
    (isCompact_closure hq hq1) hv hvt).symm.trans he⟩

end PDELib.Elliptic.AnnulusDirichlet
