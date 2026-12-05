import PDELibNextR21.Bubble.WeakFourierEquation
import PDELibNextR21.Bubble.WeakODERegularity
import PDELibNextR19.Bubble.ClassicalFourierBounds

/-!
# Whole-plane weak Liouville kernels and actual Fourier equations

Original private PDELib R33 proofs by OpenAI Codex (contributor whole_plane_r33), 2026.
The input is the actual Cartesian volume identity against every compact C² test.
For each logarithmic radius, the already proved disk weak-to-ODE bridge is applied
on a strictly larger disk. Thus all actual angular coefficients have their real
first and second derivatives, without any classical PDE regularity assumption.
Inherited PDELib, DifferentialGeometry and Mathlib authors are acknowledged.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR33.WholePlaneWeak
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR20.ContinuousDiskExtension
open PDELibNextR21
open PDELibNextR15.WeakRemovableBasic
open PDELibBubble.Jacobi (p)

/-- The genuine homogeneous distributional equation on the entire complex plane.
Continuity and boundedness of the field are separate analytic hypotheses. -/
def Equation (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x : ℂ, u x * adjoint
      (fun y => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) φ x)=0

/-- A whole-plane weak solution restricts to every actual disk. -/
theorem restrict {δ : ℝ} {ξ : ℂ} {u : ℂ → ℝ} (hw : Equation δ ξ u) (T : ℝ) :
    WeakFourierEquation.WeakEquation δ ξ T u (fun _ => 0) := by
  intro φ hφ hc _
  simpa only [zero_mul,integral_zero] using hw φ hφ hc

/-- Every angular coefficient obeys the genuine weak second-order equation on
any logarithmic half-line. The zero source is proved by its integral definition. -/
theorem weakSecond {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hw : Equation δ ξ u) (b : Bool) (n : ℕ) (T : ℝ) :
    WeakODEConvolution.WeakSecondOn (coefficient δ ξ u b n)
      (fun t => ((n:ℝ)^2-2*p t)*coefficient δ ξ u b n t) T := by
  intro η hη hc hs
  simpa [PDELibNextR8.FourierSource.angularSource] using
    WeakFourierEquation.second hδ ξ hu continuous_const (restrict hw T) hη hc hs b n

/-- Actual first derivatives of all Fourier coefficients are derived from the
weak PDE. No physical or coefficient differentiability is supplied as an input. -/
theorem coefficient_hasDerivAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hw : Equation δ ξ u) (b : Bool) (n : ℕ) (t : ℝ) :
    HasDerivAt (coefficient δ ξ u b n) (deriv (coefficient δ ξ u b n) t) t := by
  have C := coefficient_continuous hδ ξ hu b n
  have cp : Continuous p := by
    unfold p
    exact continuous_const.sub (PDELibBubble.Jacobi.cz.pow 2)
  have CF : Continuous (fun s => ((n:ℝ)^2-2*p s)*coefficient δ ξ u b n s) :=
    (continuous_const.sub (continuous_const.mul cp)).mul C
  exact WeakODERegularity.hasDerivAt C CF (weakSecond hδ ξ hu hw b n (t+1)) (by linarith)

/-- Actual second derivatives satisfy the complete whole-line Jacobi channel
ODE at every logarithmic radius, with the original Fourier normalization. -/
theorem coefficient_hasSecondDerivAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hw : Equation δ ξ u) (b : Bool) (n : ℕ) (t : ℝ) :
    HasDerivAt (deriv (coefficient δ ξ u b n))
      (((n:ℝ)^2-2*p t)*coefficient δ ξ u b n t) t := by
  have C := coefficient_continuous hδ ξ hu b n
  have cp : Continuous p := by
    unfold p
    exact continuous_const.sub (PDELibBubble.Jacobi.cz.pow 2)
  have CF : Continuous (fun s => ((n:ℝ)^2-2*p s)*coefficient δ ξ u b n s) :=
    (continuous_const.sub (continuous_const.mul cp)).mul C
  exact WeakODERegularity.hasSecondDerivAt C CF
    (weakSecond hδ ξ hu hw b n (t+1)) (by linarith)

/-- A uniform physical bound gives one bound for every mode and every radius. -/
theorem coefficient_bound {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hb : ∀ x, |u x|≤M) (b : Bool) (n : ℕ) (t : ℝ) :
    |coefficient δ ξ u b n t|≤2*M :=
  PDELibNextR19.ClassicalFourierBounds.coefficient_bound (T:=t) hδ ξ
    (fun x _ => hb x) b n le_rfl

end PDELibNextR33.WholePlaneWeak
