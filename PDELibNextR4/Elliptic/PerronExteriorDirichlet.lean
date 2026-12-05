module
public import PDELibNextR4.Elliptic.PerronRegular
public import PDELibNextR4.Elliptic.ExteriorDiskBarrier

/-! # Dirichlet solvability on bounded planar exterior-disk domains -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace
namespace PDELib.Elliptic.DomainPerron

/-- The ordinary exterior disk condition at every boundary point, with no
uniform lower radius, gives a unique continuous classical harmonic extension
for each continuous boundary datum. No connectivity or boundary smoothness is
required. -/
theorem solve_exterior_disk_domain {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hball : ∀ p ∈ frontier Ω, ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Disjoint (ball c r) Ω ∧ ‖p-c‖ = r)
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u Ω ∧ EqOn u g (frontier Ω) ∧
      EqOn (envelope Ω g) u (closure Ω) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v Ω → EqOn v g (frontier Ω) → EqOn v u (closure Ω) := by
  apply solve_regular_planar ho hc _ hg
  intro p hp
  obtain ⟨c,r,hr,hdis,hp'⟩ := hball p hp
  obtain ⟨a,hA,hsep,hstrict⟩ := strict_exterior_ball hr hdis hp'
  exact ⟨_,exterior_disk_barrier (half_pos hr) hsep hA (fun x hx hne => hstrict x (frontier_subset_closure hx) hne)⟩

end PDELib.Elliptic.DomainPerron
