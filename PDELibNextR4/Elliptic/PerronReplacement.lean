module
public import PDELibNextR4.Elliptic.PerronBarrier
public import Mathlib.Topology.Piecewise

/-! # Harmonic replacement for continuous Perron subsolutions
A replacement on a relatively compact ball keeps its exact boundary trace. The
intersection of a test ball with the replacement ball is handled by the maximum
principle on arbitrary open sets. No boundary regularity of the ambient domain
is used. -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace
namespace PDELib.Elliptic.DomainPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed-domain continuous lower Perron function. -/
structure ContinuousCompetitor (Ω : Set E) (g u : E → ℝ) : Prop where
  continuous : ContinuousOn u (closure Ω)
  compare : HarmonicComparison.OnBalls Ω u
  trace : ∀ x ∈ frontier Ω, u x ≤ g x

theorem ContinuousCompetitor.toCompetitor {Ω : Set E} {g u : E → ℝ} (hu : ContinuousCompetitor Ω g u) :
    Competitor Ω g u := ⟨hu.continuous.upperSemicontinuousOn,hu.compare,hu.trace⟩

theorem ContinuousCompetitor.max {Ω : Set E} {g u v : E → ℝ}
    (hu : ContinuousCompetitor Ω g u) (hv : ContinuousCompetitor Ω g v) :
    ContinuousCompetitor Ω g (fun x => max (u x) (v x)) := by
  refine ⟨fun x hx => (hu.continuous x hx).max (hv.continuous x hx),?_,
    fun x hx => max_le (hu.trace _ hx) (hv.trace _ hx)⟩
  intro c r hr hs H hH h z hz
  exact max_le (hu.compare c r hr hs H hH (fun x hx => (le_max_left _ _).trans (h x hx)) z hz)
    (hv.compare c r hr hs H hH (fun x hx => (le_max_right _ _).trans (h x hx)) z hz)

variable [Nontrivial E]

/-- If a harmonic function attains a continuous subsolution's local sphere trace,
pasting it in that ball stays in the continuous Perron class and increases the
old function at every point. -/
theorem ContinuousCompetitor.harmonic_replacement {Ω : Set E} (hΩ : IsOpen Ω) {g u : E → ℝ}
    (hu : ContinuousCompetitor Ω g u) {c : E} {r : ℝ} (hr : 0 < r)
    (hinside : closedBall c r ⊆ Ω) {H : E → ℝ} (hH : HarmonicContOnCl H (ball c r))
    (htrace : EqOn H u (sphere c r)) :
    ∃ w : E → ℝ, ContinuousCompetitor Ω g w ∧ (∀ x, u x ≤ w x) ∧
      EqOn w H (closedBall c r) ∧ EqOn w u (ball c r)ᶜ := by
  classical
  let w := (ball c r).piecewise H u
  have hi {x : E} (hx : x ∈ ball c r) : w x = H x := Set.piecewise_eq_of_mem _ _ _ hx
  have ho {x : E} (hx : x ∉ ball c r) : w x = u x := Set.piecewise_eq_of_notMem _ _ _ hx
  have hcl : EqOn w H (closedBall c r) := by
    intro x hx
    by_cases h : x ∈ ball c r
    · exact hi h
    · have hs : x ∈ sphere c r := mem_sphere.mpr ((mem_closedBall.mp hx).antisymm (not_lt.mp h))
      exact (ho h).trans (htrace hs).symm
  have hle (x : E) : u x ≤ w x := by
    by_cases h : x ∈ ball c r
    · rw [hi h]
      exact hu.compare c r hr hinside H hH (fun _ hx => (htrace hx).symm.le) x (ball_subset_closedBall h)
    · rw [ho h]
  refine ⟨w,⟨?_,?_,?_⟩,hle,hcl,fun _ hx => ho hx⟩
  · apply ContinuousOn.piecewise
    · intro x hx
      exact htrace (by simpa only [frontier_ball c hr.ne'] using hx.2)
    · exact hH.2.mono inter_subset_right
    · exact hu.continuous.mono inter_subset_left
  · intro y s hs hsub V hV hb x hx
    have hstart : ∀ z ∈ closedBall y s, u z ≤ V z :=
      hu.compare y s hs hsub V hV (fun z hz => (hle z).trans (hb z hz))
    by_cases hxc : x ∈ ball c r
    case neg => exact (ho hxc).le.trans (hstart x hx)
    by_cases hxy : x ∈ ball y s
    case neg => exact hb x (mem_sphere.mpr ((mem_closedBall.mp hx).antisymm (not_lt.mp hxy)))
    let O := ball c r ∩ ball y s
    have hbb : closure O ⊆ closedBall c r := closure_ball c hr.ne' ▸ closure_mono inter_subset_left
    have hO : IsCompact (closure O) := (isCompact_closedBall c r).of_isClosed_subset isClosed_closure hbb
    have hHO : HarmonicContOnCl H O := hH.mono inter_subset_left
    have hVO : HarmonicContOnCl V O := hV.mono inter_subset_right
    rw [hi hxc]
    apply HarmonicComparison.le_harmonic (isOpen_ball.inter isOpen_ball) hO
      hHO.2.upperSemicontinuousOn (competitor_of_harmonic hHO (eqOn_refl _ _)).compare
      hVO _ x (subset_closure ⟨hxc,hxy⟩)
    intro z hz
    rcases frontier_inter_subset (ball c r) (ball y s) hz with ⟨hcs,hyb⟩ | ⟨hcb,hys⟩
    · rw [frontier_ball c hr.ne'] at hcs
      rw [closure_ball y hs.ne'] at hyb
      exact (htrace hcs).le.trans (hstart z hyb)
    · rw [closure_ball c hr.ne'] at hcb
      rw [frontier_ball y hs.ne'] at hys
      exact (hcl hcb).symm.le.trans (hb z hys)
  · intro x hx
    have hf : x ∈ closure Ω \ Ω := by rwa [← hΩ.frontier_eq]
    have hn : x ∉ ball c r := fun h => hf.2 (hinside (ball_subset_closedBall h))
    exact (ho hn).le.trans (hu.trace _ hx)

end PDELib.Elliptic.DomainPerron
