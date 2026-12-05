import PDELibNextR59.Coupled.TransverseBarrier

/- Independent uses of the nonlinear comparison API for PDELib private research. -/
noncomputable section
open Set InnerProductSpace
open PDELibNextR59.Coupled.Synchronization PDELibNextR59.Coupled.TransverseBarrier
open PDELibNextR24.GeneralDomainPoisson (barrier barrier_laplacian)
namespace PDELibNextR59.Checks.Transverse

/-- A genuinely sublinear and nonsmooth reaction in a system of PDEs.
Nothing about the sign or derivative range of the test solutions is assumed. -/
theorem squareRoot_system {Ω : Set ℂ} {u v f : ℂ → ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω Real.sqrt (3/4) (2/3) 1 u v f f)
    (hb : ∀ x ∈ frontier Ω, u x = v x) :
    EqOn u v (closure Ω) :=
  synchronized_of_monotone ho hc hu hv du dv H (fun _ _ h => Real.sqrt_le_sqrt h)
    (by norm_num) (by norm_num) hb

/-- On the unit disk the quadratic solution attains the residual bound.
The common nonlinear row of the balanced system is retained in both physical
sources, so the sharpness instance has two positive cross coefficients. -/
theorem sharp_balanced_pair :
    let q := barrier 1 1
    let v : ℂ → ℝ := fun _ => 0
    let source := fun z => row Real.exp (1/2) (q z) 0
    let f := fun z => 1-source z
    let h := fun z => -source z
    RowsOn (Metric.ball (0:ℂ) 1) Real.exp (1/2) (1/2) 1 q v f h ∧
      (∀ z, |f z-h z| = 1) ∧ (∀ z : ℂ, ‖z‖ = 1 → q z = v z) ∧
      |q 0 - v 0| = 1/4 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z _
    rw [barrier_laplacian]
    ring
  · intro z _
    change -Laplacian.laplacian (fun _ : ℂ => (0 : ℝ)) z = _
    rw [laplacian_const]
    simp only [Pi.zero_apply, neg_zero, one_mul, row]
    ring
  · intro z
    rw [show 1-row Real.exp (1/2) (barrier 1 1 z) 0 -
        -row Real.exp (1/2) (barrier 1 1 z) 0 = 1 by ring, abs_one]
  · intro z hz
    norm_num [barrier, hz]
  · norm_num [barrier]

#print axioms PDELibNextR59.Coupled.TransverseBarrier.transverse_bound
#print axioms PDELibNextR59.Coupled.TransverseBarrier.synchronized_of_monotone
#print axioms squareRoot_system
#print axioms sharp_balanced_pair

end PDELibNextR59.Checks.Transverse
