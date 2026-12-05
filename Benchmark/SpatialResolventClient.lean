import PDELibNextR59.Benchmark.SpatialResolvent
import PDELib.FunctionSpaces.Sobolev.NonzeroTest

/-! A two-dimensional Dirichlet problem with an explicit discontinuous potential.
Original PDELib client. The nonzero source is obtained from PDELib's compact bump. -/
open Set MeasureTheory
open scoped ENNReal
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
open PDELibNextR59.Benchmark.SpatialResolvent
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PDELibNextR59.Checks.SpatialResolvent

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev disk : Set Plane := Metric.ball 0 1
abbrev core : Set Plane := Metric.ball 0 (1/2)
abbrev opn : IsOpen disk := Metric.isOpen_ball

def stepPotential : Potential disk :=
  let t : Plane → ℝ := core.indicator (fun _ => 1)
  let ht : MemLp t ∞ (volume.restrict disk) :=
    (memLp_top_const 1).indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
  ht.toLp t

theorem stepPotential_ae : ⇑stepPotential =ᵐ[volume.restrict disk]
    core.indicator (fun _ => (1 : ℝ)) :=
  MemLp.coeFn_toLp ((memLp_top_const 1).indicator
    Metric.isOpen_ball.measurableSet.nullMeasurableSet)

private theorem positive_parameter {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : Y →L[ℝ] X) (B : X →L[ℝ] Y)
    (S : X → Y → Prop) (g : Y) (hp : HasExpansion P B S g) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ u : X, S u (ε • (g + B u)) := by
  let A := P.comp B
  let ε : ℝ := 1/(‖A‖+1)
  have hd : 0 < ‖A‖+1 := by positivity
  have hε : 0 < ε := one_div_pos.mpr hd
  have small : ‖ε • A‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    change 1/(‖A‖+1)*‖A‖ < 1
    rw [one_div_mul_eq_div]
    exact (div_lt_one hd).2 (by linarith)
  obtain ⟨u,hu,_,_⟩ := hp.2.2 ε small
  exact ⟨ε,hε,u,hu⟩

/-- The physical unit disk has a nonzero source and a nonzero weak solution for a
positive parameter and the unit-height potential supported on its concentric half-disk. -/
theorem disk_nonzero : ∃ (g : DomainL2 disk) (ε : ℝ) (u : H10 opn),
    g ≠ 0 ∧ 0 < ε ∧ u ≠ 0 ∧
      Solves opn u (ε • (g + multiply stepPotential (H10.toL2 opn u))) := by
  obtain ⟨v,hv⟩ := H10.exists_toL2_ne_zero opn ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let g := H10.toL2 opn v
  obtain ⟨P,_,ex⟩ := weak_expansion opn Metric.isBounded_ball (by decide)
  obtain ⟨ε,hε,u,hu⟩ := @positive_parameter (H10 opn) (DomainL2 disk)
    inferInstance inferInstance inferInstance inferInstance P
    ((multiply stepPotential).comp (H10.toL2 opn)) (Solves opn) g (ex _ _)
  refine ⟨g, ε, u, hv, hε, ?_, hu⟩
  rintro rfl
  have hz := hu v
  simp only [map_zero, add_zero, inner_zero_left,
    real_inner_smul_left] at hz
  exact (mul_ne_zero hε.ne' ((inner_self_ne_zero (𝕜 := ℝ)).mpr hv)) hz.symm

#print axioms disk_nonzero
#print axioms stepPotential_ae
#print axioms PDELibNextR59.Benchmark.SpatialResolvent.weak_expansion
end PDELibNextR59.Checks.SpatialResolvent
