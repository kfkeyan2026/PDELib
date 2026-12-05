import PDELibNextR9.Coupled.WeightedDirichlet
import Mathlib.Analysis.Normed.Ring.Units

/-!
# A constructed two-component Dirichlet inverse with singular coefficients

Original private PDELib R9 proofs, 2026. Mathlib's Neumann series and R8's
physical power linearization are gratefully acknowledged. On (0,1), with
U=x(1-x), this file constructs an inverse to
  -u'' - p U^(p-1) v = F₁,   -v'' - q U^(q-1) u = F₂,
for 0<p,q<2. The weighted source spaces are X_(U^p) × X_(U^q), and
solutions lie in X_U × X_U. In particular p<1 is permitted and its coefficient
is genuinely unbounded at the boundary. These are actual Dirichlet equations,
not a hypothesis that a PDE inverse exists. This is not a concentrating branch
or a theorem for general multidimensional domains.
-/
noncomputable section
open Real Set
namespace PDELibNextR9.Coupled.CoupledDirichlet
open PDELibNextR8.Coupled.SpatialWeight
open PDELibNextR9.Coupled.IntervalGreen (Interval background)
open PDELibNextR7.Coupled (powerConstant)
open PDELibNextR6.Nonlinear.Sublinear (physicalRemainder)

abbrev Fields := Space background × Space background
abbrev Sources (p q : ℝ) := Space (power background p) × Space (power background q)

/-- Both elliptic inverses are the actual Green inverses. -/
def greenPair {p q : ℝ} (hp : 0<p) (hq : 0<q) : Sources p q →L[ℝ] Fields :=
  (WeightedDirichlet.inverse hp).prodMap (WeightedDirichlet.inverse hq)

theorem greenPair_bound {p q : ℝ} (hp : 0<p) (hq : 0<q) (F : Sources p q) :
    ‖greenPair hp hq F‖≤‖F‖/2 := by
  change max ‖WeightedDirichlet.inverse hp F.1‖ ‖WeightedDirichlet.inverse hq F.2‖≤‖F‖/2
  apply max_le
  · exact (WeightedDirichlet.inverse_bound hp F.1).trans
      (div_le_div_of_nonneg_right (norm_fst_le F) (by norm_num))
  · exact (WeightedDirichlet.inverse_bound hq F.2).trans
      (div_le_div_of_nonneg_right (norm_snd_le F) (by norm_num))

def linearization (p q : ℝ) : Fields →L[ℝ] Sources p q :=
  systemLinearization background background p q

def feedback {p q : ℝ} (hp : 0<p) (hq : 0<q) : Fields →L[ℝ] Fields :=
  (greenPair hp hq).comp (linearization p q)

theorem feedback_bound {p q : ℝ} (hp : 0<p) (hq : 0<q) (u : Fields) :
    ‖feedback hp hq u‖≤(max p q/2)*‖u‖ := by
  calc
    _ ≤ ‖linearization p q u‖/2 := greenPair_bound hp hq _
    _ ≤ (max p q*‖u‖)/2 := div_le_div_of_nonneg_right
      (by simpa [linearization,abs_of_pos hp,abs_of_pos hq] using
        systemLinearization_bound background background p q u) (by norm_num)
    _ = _ := by ring

theorem feedback_norm {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    ‖feedback hp hq‖≤max p q/2 := by
  exact ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_max_of_le_left hp.le) (by norm_num))
    (feedback_bound hp hq)

theorem feedback_small {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2) :
    ‖feedback hp hq‖<1 := (feedback_norm hp hq).trans_lt (by
      have H : max p q<2 := max_lt hp2 hq2
      linarith)

/-- Neumann inversion applied to the constructed, physically specified elliptic
feedback operator, not supplied as an abstract right-inverse premise. -/
def inverse {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2) :
    Sources p q →L[ℝ] Fields :=
  ((↑((Units.oneSub (feedback hp hq) (feedback_small hp hq hp2 hq2))⁻¹) :
    Fields →L[ℝ] Fields)).comp (greenPair hp hq)

theorem inverse_fixed {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) :
    inverse hp hq hp2 hq2 F=greenPair hp hq (F+linearization p q (inverse hp hq hp2 hq2 F)) := by
  let e := Units.oneSub (feedback hp hq) (feedback_small hp hq hp2 hq2)
  have H : (1-feedback hp hq) * (↑e⁻¹ : Fields →L[ℝ] Fields)=1 := e.val_inv
  have H' := congrArg (fun A : Fields →L[ℝ] Fields => A (greenPair hp hq F)) H
  change inverse hp hq hp2 hq2 F-feedback hp hq (inverse hp hq hp2 hq2 F)=greenPair hp hq F at H'
  rw [map_add]
  change _=greenPair hp hq F+feedback hp hq (inverse hp hq hp2 hq2 F)
  exact sub_eq_iff_eq_add.mp H'

theorem inverse_bound {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) : ‖inverse hp hq hp2 hq2 F‖≤‖F‖/(2-max p q) := by
  have H := inverse_fixed hp hq hp2 hq2 F
  rw [map_add] at H
  have B : ‖inverse hp hq hp2 hq2 F‖≤‖F‖/2+(max p q/2)*‖inverse hp hq hp2 hq2 F‖ := by
    calc
      _ = ‖greenPair hp hq F+feedback hp hq (inverse hp hq hp2 hq2 F)‖ := congrArg norm H
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (greenPair_bound hp hq F)
        (feedback_bound hp hq _))
  apply (le_div_iff₀ (sub_pos.mpr (max_lt hp2 hq2))).mpr
  nlinarith

/-- Source for the global classical representative of the inverse. -/
def totalSource {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) : Sources p q := F+linearization p q (inverse hp hq hp2 hq2 F)

def classicalSolution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (WeightedDirichlet.solution hp (totalSource hp hq hp2 hq2 F).1,
   WeightedDirichlet.solution hq (totalSource hp hq hp2 hq2 F).2)

theorem physical_solution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (x : Interval) :
    value (inverse hp hq hp2 hq2 F).1 x=(classicalSolution hp hq hp2 hq2 F).1 x ∧
    value (inverse hp hq hp2 hq2 F).2 x=(classicalSolution hp hq hp2 hq2 F).2 x := by
  have H := inverse_fixed hp hq hp2 hq2 F
  constructor
  · conv_lhs => rw [H]
    exact WeightedDirichlet.physical_solution hp _ x
  · conv_lhs => rw [H]
    exact WeightedDirichlet.physical_solution hq _ x

/-- Actual coupled differential equations with singular off-diagonal
coefficients. The solution and inverse are constructions, not assumptions. -/
theorem equations {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (x : Interval) :
    -deriv (deriv (classicalSolution hp hq hp2 hq2 F).1) x-
        p*(background.value x)^(p-1)*(classicalSolution hp hq hp2 hq2 F).2 x=value F.1 x ∧
    -deriv (deriv (classicalSolution hp hq hp2 hq2 F).2) x-
        q*(background.value x)^(q-1)*(classicalSolution hp hq hp2 hq2 F).1 x=value F.2 x := by
  have H := systemLinearization_physical background background p q (inverse hp hq hp2 hq2 F) x
  have P := physical_solution hp hq hp2 hq2 F x
  constructor
  · rw [show (classicalSolution hp hq hp2 hq2 F).1=
        WeightedDirichlet.solution hp (totalSource hp hq hp2 hq2 F).1 from rfl,
      WeightedDirichlet.equation hp _ x]
    change value F.1 x+value (linearization p q (inverse hp hq hp2 hq2 F)).1 x-_=value F.1 x
    rw [show value (linearization p q (inverse hp hq hp2 hq2 F)).1 x=_ from H.1,P.2]
    ring
  · rw [show (classicalSolution hp hq hp2 hq2 F).2=
        WeightedDirichlet.solution hq (totalSource hp hq hp2 hq2 F).2 from rfl,
      WeightedDirichlet.equation hq _ x]
    change value F.2 x+value (linearization p q (inverse hp hq hp2 hq2 F)).2 x-_=value F.2 x
    rw [show value (linearization p q (inverse hp hq hp2 hq2 F)).2 x=_ from H.2,P.1]
    ring

theorem traces {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) :
    (classicalSolution hp hq hp2 hq2 F).1 0=0 ∧ (classicalSolution hp hq hp2 hq2 F).1 1=0 ∧
    (classicalSolution hp hq hp2 hq2 F).2 0=0 ∧ (classicalSolution hp hq hp2 hq2 F).2 1=0 := by
  simp [classicalSolution]

/-- The physical off-diagonal Taylor residual, solved by the constructed full
linearized PDE inverse. This is a nonlinear correction step, not a fixed-point
or concentration existence claim. -/
def remainderSolve {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (u : Fields) (hu : ‖u‖≤1/2) : Fields :=
  inverse hp hq hp2 hq2 (systemRemainder hp hq u hu)

theorem remainderSolve_bound {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (u : Fields) (hu : ‖u‖≤1/2) :
    ‖remainderSolve hp hq hp2 hq2 u hu‖≤
      (max (powerConstant p) (powerConstant q)*‖u‖^2)/(2-max p q) :=
  (inverse_bound hp hq hp2 hq2 _).trans
    (div_le_div_of_nonneg_right (systemRemainder_bound hp hq u hu)
      (sub_nonneg.mpr (max_lt hp2 hq2).le))

theorem remainderSolve_difference {p q θ : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (hθ : 0≤θ) (hhalf : θ≤1/2) (u v : Fields) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    ‖remainderSolve hp hq hp2 hq2 u (hu.trans hhalf)-
      remainderSolve hp hq hp2 hq2 v (hv.trans hhalf)‖≤
      (max (powerConstant p) (powerConstant q)*θ*‖u-v‖)/(2-max p q) := by
  unfold remainderSolve
  rw [← map_sub]
  exact (inverse_bound hp hq hp2 hq2 _).trans
    (div_le_div_of_nonneg_right (systemRemainder_difference hp hq hθ hhalf u v hu hv)
      (sub_nonneg.mpr (max_lt hp2 hq2).le))

/-- The correction equations use the actual physical real-power residuals of
both components, including p<1. -/
theorem remainderSolve_equations {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (u : Fields) (hu : ‖u‖≤1/2) (x : Interval) :
    let ψ := classicalSolution hp hq hp2 hq2 (systemRemainder hp hq u hu);
    -deriv (deriv ψ.1) x-p*(background.value x)^(p-1)*ψ.2 x=
      physicalRemainder p (background.value x) (value u.2 x) ∧
    -deriv (deriv ψ.2) x-q*(background.value x)^(q-1)*ψ.1 x=
      physicalRemainder q (background.value x) (value u.1 x) := by
  have H := equations hp hq hp2 hq2 (systemRemainder hp hq u hu) x
  simpa only [(systemRemainder_physical hp hq u hu x).1,
    (systemRemainder_physical hp hq u hu x).2] using H

end PDELibNextR9.Coupled.CoupledDirichlet
