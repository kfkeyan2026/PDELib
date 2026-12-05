module

public import PDELibNextR6.Boundary.AffineDirichlet

/-! Actual nonzero boundary data for the affine solver: constant functions on
bounded open Euclidean domains, in particular the three-dimensional unit ball.
This is original private-research code using the inherited PDELib and mathlib APIs.
-/

@[expose] public noncomputable section

namespace PDELibNextR6.Boundary.AffineDirichlet
open PDELib.FunctionSpaces.Sobolev PDELib.FunctionSpaces.WeakDerivative
open MeasureTheory Set Filter
open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

def constantWitness (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (c : ℝ) :
    W1pWitness 2 (fun _ => c) Ω := by
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact {
    one_le := by norm_num
    memLp := memLp_const c
    weakGrad := fun _ => 0
    weakGrad_component_memLp := fun _ => by simp
    isWeakGrad := fun i => by
      simpa using (WeakPartialIdentity.of_contDiff (i := i) hΩ
        (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) => c))) }

def constantH1 (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (c : ℝ) : H1 Ω :=
  (constantWitness hΩ hb c).toH1

theorem constantH1_value (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (c : ℝ) :
    H1.toL2 (constantH1 hΩ hb c) =ᵐ[volume.restrict Ω] fun _ => c :=
  (constantWitness hΩ hb c).toH1_toL2_ae

theorem constantH1_gradient (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (c : ℝ) :
    fullGradient (constantH1 hΩ hb c) = 0 := by
  ext i
  have h := (constantWitness hΩ hb c).toH1_partialL2_ae i
  filter_upwards [h, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict Ω)] with x hx hz
  change H1.partialL2 i (constantH1 hΩ hb c) x = (0 : DomainL2 Ω) x
  change H1.partialL2 i (constantH1 hΩ hb c) x = 0 at hx
  exact hx.trans hz.symm

/-- The constructed operator really solves nonzero boundary data, rather than
only the homogeneous or empty-domain case. -/
theorem constant_boundary_solution (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (c : ℝ) :
    solutionOperator hΩ hb hd (constantH1 hΩ hb c, 0) = constantH1 hΩ hb c := by
  change harmonicLift hΩ hb hd (constantH1 hΩ hb c) = _
  apply harmonicLift_eq_self hΩ hb hd
  intro v
  rw [constantH1_gradient, inner_zero_left, inner_zero_left]

/-- A lift may contain an arbitrary zero-trace interior perturbation: the
constructed physical solution still depends only on its nonzero boundary class. -/
theorem constant_plus_zero_trace_solution (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (c : ℝ) (v : H10 hΩ) :
    solutionOperator hΩ hb hd (constantH1 hΩ hb c + H10.toH1 hΩ v, 0) =
      constantH1 hΩ hb c := by
  have h : SameBoundary hΩ (constantH1 hΩ hb c + H10.toH1 hΩ v)
      (constantH1 hΩ hb c) := ⟨v, by abel⟩
  rw [lift_independent hΩ hb hd h 0, constant_boundary_solution]

/-- A concrete d=3 bounded smooth domain with boundary value 1 and forcing 0. -/
theorem unitBall_constant_one :
    let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let hΩ : IsOpen Ω := Metric.isOpen_ball
    let hb : Bornology.IsBounded Ω := Metric.isBounded_ball
    H1.toL2 (solutionOperator hΩ hb (by norm_num) (constantH1 hΩ hb 1, 0))
      =ᵐ[volume.restrict Ω] fun _ => 1 := by
  dsimp only
  rw [constant_boundary_solution]
  exact constantH1_value _ _ _

end PDELibNextR6.Boundary.AffineDirichlet
