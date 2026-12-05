module
public import PDELib.Elliptic.HarmonicComparison

/-! # Perron envelopes on bounded Euclidean domains
The comparison principle identifies the supremum over all upper semicontinuous
local subsolutions, at every point of the closed domain, whenever a classical solution exists. -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.DomainPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A lower Perron competitor with prescribed boundary majorant. -/
structure Competitor (Ω : Set E) (g u : E → ℝ) : Prop where
  upper : UpperSemicontinuousOn u (closure Ω)
  compare : HarmonicComparison.OnBalls Ω u
  trace : ∀ x ∈ frontier Ω, u x ≤ g x

/-- Pointwise supremum of all lower Perron competitors. -/
def envelope (Ω : Set E) (g : E → ℝ) (x : E) : ℝ :=
  sSup {a | ∃ u : E → ℝ, Competitor Ω g u ∧ u x = a}

/-- A classical solution is itself a competitor on any open Euclidean domain. -/
theorem competitor_of_harmonic {Ω : Set E} {g u : E → ℝ} (hu : HarmonicContOnCl u Ω)
    (htr : EqOn u g (frontier Ω)) : Competitor Ω g u where
  upper := hu.2.upperSemicontinuousOn
  compare := HarmonicComparison.OnBalls.of_laplacian_nonneg
    (hu.2.mono subset_closure).upperSemicontinuousOn (fun x hx => (hu.1 x hx).1)
      (fun x hx => (hu.1 x hx).2.self_of_nhds.ge)
  trace _ hx := (htr hx).le

/-- Comparison identifies the full Perron envelope wherever a classical extension
has been independently constructed. -/
theorem envelope_eq {Ω : Set E} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    {g u : E → ℝ} (hu : HarmonicContOnCl u Ω) (htr : EqOn u g (frontier Ω)) :
    EqOn (envelope Ω g) u (closure Ω) := by
  intro x hx
  let V := {a | ∃ v : E → ℝ, Competitor Ω g v ∧ v x = a}
  have hm : u x ∈ V := ⟨u,competitor_of_harmonic hu htr,rfl⟩
  have hb : u x ∈ upperBounds V := by
    rintro _ ⟨v,hv,rfl⟩
    exact HarmonicComparison.le_harmonic hΩ hK hv.upper hv.compare hu
      (fun z hz => (hv.trace z hz).trans_eq (htr hz).symm) x hx
  exact (csSup_le ⟨_,hm⟩ hb).antisymm (le_csSup ⟨_,hb⟩ hm)

end PDELib.Elliptic.DomainPerron

