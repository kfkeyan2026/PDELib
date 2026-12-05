import PDELibNextR9.Coupled.CoupledDirichlet
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear closure through an actual weighted coupled PDE inverse

Original private PDELib R10 proofs, 2026. We acknowledge mathlib's contraction
principle and the R8 real-power estimates. The inverse used here is R9's
constructed singular-coefficient Dirichlet inverse. No PDE inverse is supplied
as a hypothesis. The setting is the fixed interval (0,1), U=x(1-x), and
0<p,q<2. The resulting positive solutions solve a forced nonlinear system
near this specified background. This is not a concentrating branch or a
higher-dimensional general-domain theorem.
-/
noncomputable section
open Real Set
open scoped NNReal
namespace PDELibNextR10.Coupled.NonlinearDirichlet
open PDELibNextR8.Coupled.SpatialWeight
open PDELibNextR9.Coupled
open IntervalGreen (Interval background)
open CoupledDirichlet
open PDELibNextR7.Coupled (powerConstant powerConstant_nonneg)
open PDELibNextR6.Nonlinear.Sublinear (physicalRemainder)

def remainderConstant (p q : ℝ) := max (powerConstant p) (powerConstant q)
def gap (p q : ℝ) := 2-max p q

def radius (p q : ℝ) := min (1/2) (gap p q/(2*(remainderConstant p q+1)))

theorem remainderConstant_nonneg (p q : ℝ) : 0≤remainderConstant p q :=
  (powerConstant_nonneg p).trans (le_max_left _ _)

theorem gap_pos {p q : ℝ} (hp2 : p<2) (hq2 : q<2) : 0<gap p q :=
  sub_pos.mpr (max_lt hp2 hq2)

theorem radius_pos {p q : ℝ} (hp2 : p<2) (hq2 : q<2) : 0<radius p q := by
  have H := remainderConstant_nonneg p q
  have G := gap_pos hp2 hq2
  unfold radius
  positivity

theorem radius_half (p q : ℝ) : radius p q≤1/2 := min_le_left _ _

theorem radius_small {p q : ℝ} (hp2 : p<2) (hq2 : q<2) :
    remainderConstant p q*radius p q/gap p q≤1/2 := by
  have C := remainderConstant_nonneg p q
  have R := (radius_pos hp2 hq2).le
  have H := (le_div_iff₀ (by positivity : 0<2*(remainderConstant p q+1))).mp
    (min_le_right (1/2:ℝ) (gap p q/(2*(remainderConstant p q+1))))
  apply (div_le_iff₀ (gap_pos hp2 hq2)).mpr
  change radius p q*(2*(remainderConstant p q+1))≤gap p q at H
  nlinarith

/-- A unique correction in the explicit relative ball, using the actual PDE
inverse. The input source is unprocessed and belongs to the physical weights. -/
theorem exists_unique_correction {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (hp2 : p<2) (hq2 : q<2) (F : Sources p q)
    (hF : ‖F‖≤gap p q*radius p q/2) :
    ∃ u : Fields, ∃ hu : ‖u‖≤radius p q,
      u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)) ∧
      ∀ v : Fields, ∀ hv : ‖v‖≤radius p q,
        v=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 v (hv.trans (radius_half p q)) → v=u := by
  let θ := radius p q
  have hθ : 0≤θ := (radius_pos hp2 hq2).le
  have hh : θ≤1/2 := radius_half p q
  have hg : 0<gap p q := gap_pos hp2 hq2
  have hr : ‖inverse hp hq hp2 hq2 F‖≤θ/2 := by
    apply (inverse_bound hp hq hp2 hq2 F).trans
    apply (div_le_iff₀ hg).mpr
    exact hF.trans_eq (by dsimp [θ]; ring)
  have hs : remainderConstant p q*θ/gap p q≤1/2 := radius_small hp2 hq2
  have rem (v : Fields) (hv : ‖v‖≤θ) :
      ‖remainderSolve hp hq hp2 hq2 v (hv.trans hh)‖≤θ/2 := by
    have A := remainderSolve_bound hp hq hp2 hq2 v (hv.trans hh)
    have B : ‖v‖^2≤θ^2 := (sq_le_sq₀ (norm_nonneg _) hθ).mpr hv
    have C := mul_le_mul_of_nonneg_left B (remainderConstant_nonneg p q)
    calc
      _ ≤ remainderConstant p q*θ^2/gap p q := A.trans (div_le_div_of_nonneg_right C hg.le)
      _ = (remainderConstant p q*θ/gap p q)*θ := by ring
      _ ≤ (1/2)*θ := mul_le_mul_of_nonneg_right hs hθ
      _ = θ/2 := by ring
  let S := {u : Fields | ‖u‖≤θ}
  have hc : IsClosed S := isClosed_le continuous_norm continuous_const
  let : CompleteSpace S := hc.completeSpace_coe
  let : Nonempty S := ⟨⟨0,by simpa [S] using hθ⟩⟩
  let G : S → S := fun v => ⟨inverse hp hq hp2 hq2 F+
      remainderSolve hp hq hp2 hq2 v.val (v.property.trans hh),by
    exact (norm_add_le _ _).trans ((add_le_add hr (rem v.val v.property)).trans_eq (by ring))⟩
  have hgG : ContractingWith (1/2:ℝ≥0) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 v.val (v.property.trans hh))
      (inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 w.val (w.property.trans hh))≤
      ↑(1/2:ℝ≥0)*dist v.val w.val
    simp only [dist_eq_norm,add_sub_add_left_eq_sub]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    calc
      _ ≤ (remainderConstant p q*θ*‖v.val-w.val‖)/gap p q :=
        remainderSolve_difference hp hq hp2 hq2 hθ hh v.val w.val v.property w.property
      _ = (remainderConstant p q*θ/gap p q)*‖v.val-w.val‖ := by ring
      _ ≤ (1/2)*‖v.val-w.val‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  let u := hgG.fixedPoint G
  refine ⟨u.val,u.property,(congrArg Subtype.val hgG.fixedPoint_isFixedPt).symm,?_⟩
  intro v hv H
  have H' : Function.IsFixedPt G ⟨v,hv⟩ := Subtype.ext H.symm
  exact congrArg Subtype.val (hgG.fixedPoint_unique H')

/-- Sharp enough for perturbation: the correction vanishes at least linearly
with the actual unprocessed source in its physical weighted norm. -/
theorem correction_bound {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q))) :
    ‖u‖≤2*‖F‖/gap p q := by
  have hG := gap_pos hp2 hq2
  have hC := remainderConstant_nonneg p q
  have A := remainderSolve_bound hp hq hp2 hq2 u (hu.trans (radius_half p q))
  have B : ‖u‖^2≤radius p q*‖u‖ := by nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg u)]
  have C := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B hC) hG.le
  have D := mul_le_mul_of_nonneg_right (radius_small hp2 hq2) (norm_nonneg u)
  have E : ‖remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q))‖≤(1/2)*‖u‖ := by
    calc
      _ ≤ (remainderConstant p q*(radius p q*‖u‖))/gap p q := A.trans C
      _ = (remainderConstant p q*radius p q/gap p q)*‖u‖ := by ring
      _ ≤ _ := D
  have N := (norm_add_le _ _).trans (add_le_add (inverse_bound hp hq hp2 hq2 F) E)
  rw [←H] at N
  change ‖u‖≤‖F‖/gap p q+(1/2)*‖u‖ at N
  calc
    ‖u‖ ≤ 2*(‖F‖/gap p q) := by linarith
    _ = _ := by ring

/-- The difference from the actual linear response is quadratically small. -/
theorem linear_error {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q))) :
    ‖u-inverse hp hq hp2 hq2 F‖≤
      remainderConstant p q*(2*‖F‖/gap p q)^2/gap p q := by
  have B := correction_bound hp hq hp2 hq2 F u hu H
  have G := gap_pos hp2 hq2
  rw [H,add_sub_cancel_left]
  exact (remainderSolve_bound hp hq hp2 hq2 u _).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg u) (by positivity)).mpr B) (remainderConstant_nonneg p q)) G.le)

/-- The actual source used by the constructed linearized PDE solver. -/
def nonlinearSource {p q : ℝ} (hp : 0<p) (hq : 0<q) (F : Sources p q)
    (u : Fields) (hu : ‖u‖≤1/2) : Sources p q := F+systemRemainder hp hq u hu

/-- Actual classical representative of the correction. -/
def correctionFunction {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤1/2) : (ℝ → ℝ) × (ℝ → ℝ) :=
  classicalSolution hp hq hp2 hq2 (nonlinearSource hp hq F u hu)

theorem correction_physical {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)))
    (x : Interval) :
    value u.1 x=(correctionFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q))).1 x ∧
    value u.2 x=(correctionFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q))).2 x := by
  have E : u=inverse hp hq hp2 hq2 (nonlinearSource hp hq F u (hu.trans (radius_half p q))) := by
    rw [nonlinearSource,map_add]
    exact H
  have P := physical_solution hp hq hp2 hq2 (nonlinearSource hp hq F u (hu.trans (radius_half p q))) x
  simpa only [← E,correctionFunction] using P

/-- The correction solves the genuine nonlinear difference equations. -/
theorem correction_equations {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)))
    (x : Interval) :
    let φ := correctionFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q));
    -deriv (deriv φ.1) x=(background.value x+φ.2 x)^p-(background.value x)^p+value F.1 x ∧
    -deriv (deriv φ.2) x=(background.value x+φ.1 x)^q-(background.value x)^q+value F.2 x := by
  have P := correction_physical hp hq hp2 hq2 F u hu H x
  have E := equations hp hq hp2 hq2 (nonlinearSource hp hq F u (hu.trans (radius_half p q))) x
  have R := systemRemainder_physical hp hq u (hu.trans (radius_half p q)) x
  dsimp only
  constructor
  · have E1 := E.1
    change -deriv (deriv (correctionFunction hp hq hp2 hq2 F u _).1) x-
      p*(background.value x)^(p-1)*(correctionFunction hp hq hp2 hq2 F u _).2 x=
      value F.1 x+value (systemRemainder hp hq u _).1 x at E1
    rw [R.1] at E1
    unfold physicalRemainder at E1
    rw [P.2] at E1
    linarith
  · have E2 := E.2
    change -deriv (deriv (correctionFunction hp hq hp2 hq2 F u _).2) x-
      q*(background.value x)^(q-1)*(correctionFunction hp hq hp2 hq2 F u _).1 x=
      value F.2 x+value (systemRemainder hp hq u _).2 x at E2
    rw [R.2] at E2
    unfold physicalRemainder at E2
    rw [P.1] at E2
    linarith

def backgroundFunction (x : ℝ) := x*(1-x)

def totalFunction {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤1/2) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x => backgroundFunction x+(correctionFunction hp hq hp2 hq2 F u hu).1 x,
   fun x => backgroundFunction x+(correctionFunction hp hq hp2 hq2 F u hu).2 x)

theorem background_deriv (x : ℝ) : HasDerivAt backgroundFunction (1-2*x) x := by
  convert (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) using 1
  · rfl
  · simp only [Pi.sub_apply,id_eq]; ring

/-- Differentiating the actual Green representative twice. -/
theorem background_add_solution_second {q : ℝ} (hq : 0<q)
    (f : Space (power background q)) (x : ℝ) :
    deriv (deriv (fun y => backgroundFunction y+WeightedDirichlet.solution hq f y)) x=
      -2+deriv (deriv (WeightedDirichlet.solution hq f)) x := by
  have C := (WeightedDirichlet.boundedExtension hq f).continuous
  have D (y : ℝ) := (background_deriv y).add (IntervalGreen.green_deriv C y)
  have DD : HasDerivAt (fun y => (1-2*y)+IntervalGreen.slope (WeightedDirichlet.boundedExtension hq f) y)
      (-2-(WeightedDirichlet.boundedExtension hq f) x) x := by
    convert (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).add
      (IntervalGreen.slope_deriv C x)) using 1
    · rfl
    · ring
  have E : deriv (fun y => backgroundFunction y+WeightedDirichlet.solution hq f y)=
      fun y => (1-2*y)+IntervalGreen.slope (WeightedDirichlet.boundedExtension hq f) y :=
    funext fun y => (D y).deriv
  rw [E,DD.deriv]
  have E' : deriv (WeightedDirichlet.solution hq f)=
      IntervalGreen.slope (WeightedDirichlet.boundedExtension hq f) :=
    funext fun y => (IntervalGreen.green_deriv C y).deriv
  rw [E',(IntervalGreen.slope_deriv C x).deriv]
  ring

/-- True nonlinear forced Dirichlet system for the total positive fields.
The forcing 2-U^p,2-U^q makes the fixed background an exact zero-parameter
solution; F is an arbitrary small perturbation in the stated physical weights. -/
theorem total_equations {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)))
    (x : Interval) :
    let v := totalFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q));
    -deriv (deriv v.1) x=(v.2 x)^p+(2-(background.value x)^p)+value F.1 x ∧
    -deriv (deriv v.2) x=(v.1 x)^q+(2-(background.value x)^q)+value F.2 x := by
  have E := correction_equations hp hq hp2 hq2 F u hu H x
  dsimp only [totalFunction]
  constructor
  · rw [show deriv (deriv (fun y => backgroundFunction y+
        (correctionFunction hp hq hp2 hq2 F u _).1 y)) x=
        -2+deriv (deriv (correctionFunction hp hq hp2 hq2 F u _).1) x from
        background_add_solution_second hp _ x]
    change -(-2+deriv (deriv (correctionFunction hp hq hp2 hq2 F u _).1) x)=
      (background.value x+(correctionFunction hp hq hp2 hq2 F u _).2 x)^p+
        (2-(background.value x)^p)+value F.1 x
    linarith [E.1]
  · rw [show deriv (deriv (fun y => backgroundFunction y+
        (correctionFunction hp hq hp2 hq2 F u _).2 y)) x=
        -2+deriv (deriv (correctionFunction hp hq hp2 hq2 F u _).2) x from
        background_add_solution_second hq _ x]
    change -(-2+deriv (deriv (correctionFunction hp hq hp2 hq2 F u _).2) x)=
      (background.value x+(correctionFunction hp hq hp2 hq2 F u _).1 x)^q+
        (2-(background.value x)^q)+value F.2 x
    linarith [E.2]

theorem total_traces {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤1/2) :
    (totalFunction hp hq hp2 hq2 F u hu).1 0=0 ∧
    (totalFunction hp hq hp2 hq2 F u hu).1 1=0 ∧
    (totalFunction hp hq hp2 hq2 F u hu).2 0=0 ∧
    (totalFunction hp hq hp2 hq2 F u hu).2 1=0 := by
  have E := traces hp hq hp2 hq2 (nonlinearSource hp hq F u hu)
  simpa [totalFunction,backgroundFunction,correctionFunction] using E

theorem total_positive {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)))
    (x : Interval) :
    0<(totalFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q))).1 x ∧
    0<(totalFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q))).2 x := by
  have P := correction_physical hp hq hp2 hq2 F u hu H x
  have A := perturbed_lower_bound u.1 ((norm_fst_le u).trans (hu.trans (radius_half p q))) x
  have B := perturbed_lower_bound u.2 ((norm_snd_le u).trans (hu.trans (radius_half p q))) x
  have U := background.positive x
  change 0<background.value x+(correctionFunction hp hq hp2 hq2 F u _).1 x ∧
    0<background.value x+(correctionFunction hp hq hp2 hq2 F u _).2 x
  rw [←P.1,←P.2]
  constructor <;> linarith

end PDELibNextR10.Coupled.NonlinearDirichlet
