import PDELibNextR7.Bubble.Dipole
import PDELibNextR7.Bubble.TranslationCutoff

/-! Constructed projected frequency-one inverse on the full physical unit disk.
Original private PDELib proofs, reusing the R7 channel and geometry modules.
The cutoff, coefficient and solution are explicit; moment cancellation is proved,
not assumed. This is one Fourier channel, with the stated logarithmic weighted
source norm. It does not assert a complete general-domain inverse. -/
noncomputable section
open Real
namespace PDELibNextR7.Dipole
open PDELibBubble.Disk PDELibBubble.Physical

def projectedLift (a L : ℝ) (g : ℝ → ℝ) :=
  lift a L (TranslationCutoff.project L (outer a) g)

theorem forcing_project (a L x y : ℝ) (g : ℝ → ℝ) :
    forcing a (TranslationCutoff.project L (outer a) g) x y=
      forcing a g x y-TranslationCutoff.coefficient L (outer a) g*
        forcing a TranslationCutoff.source x y := by
  by_cases hz : radiusSq x y=0
  · simp [forcing,hz]
  · simp only [forcing,ite_eq_right hz,TranslationCutoff.project];ring

/-- Actual Cartesian equation at every point, including the centre, with the
finite rank source subtraction made explicit. -/
theorem projected_equation {a L : ℝ} (ha : 0<a) (hL : L≤-1)
    {g : ℝ → ℝ} (hg : Continuous g) (hvan : ∀ t≤L, g t=0) (x y : ℝ) :
    lap (projectedLift a L g) x y+
      PDELibNextR6.Bubble.potential a x y*projectedLift a L g x y=
      forcing a g x y-TranslationCutoff.coefficient L (outer a) g*
        forcing a TranslationCutoff.source x y := by
  rw [projectedLift,full_equation ha (TranslationCutoff.project_continuous L (outer a) hg)
    (TranslationCutoff.project_inner hL hvan),forcing_project]

theorem projected_trace {a L x y : ℝ} (g : ℝ → ℝ) (hb : radiusSq x y=1) :
    projectedLift a L g x y=0 := outer_zero hb

/-- Endpoint-independent norm bound after a genuine, bounded source projection.
The complete physical disk, including the inner region and centre, is covered. -/
theorem projected_bound {a L x y : ℝ} (ha : 0<a) (hL : L≤-1) (hT : 1≤outer a)
    (hb : radiusSq x y≤1) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) :
    |projectedLift a L g x y|≤
      3*(1+TranslationCutoff.sourceSize/TranslationCutoff.gram)*TranslationGreen.size L (outer a) g := by
  have H := full_bound ha (show L≤outer a by linarith) hb
    (TranslationCutoff.project_continuous L (outer a) hg)
    (TranslationCutoff.project_inner hL hvan) (TranslationCutoff.moment_zero hL hT hg)
  have P := TranslationCutoff.project_bound hL hT hg
  unfold projectedLift
  nlinarith

end PDELibNextR7.Dipole
