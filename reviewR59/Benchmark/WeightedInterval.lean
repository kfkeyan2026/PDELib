import PDELibNextR59.Benchmark.WeightedInterval

open Set Real PDELibNextR59.WeightedInterval

namespace PDELibNextR59.Checks.WeightedInterval

/-- On the unit interval the diffusion varies from one to four. Its principal
eigenvalue differs by a factor of four from the unweighted one. -/
theorem nonflat : IsLeast (eigenvalues 1 1 1 0) (4*π^2) ∧
    weight 1 0 = 1 ∧ weight 1 1 = 1/4 := by
  refine ⟨?_,by norm_num [weight],by norm_num [weight]⟩
  have eqn : firstValue 1 1 1 0 = 4*π^2 := by
    simp [firstValue]
    ring
  rw [← eqn]
  exact isLeast_first (by norm_num) (by norm_num) (by norm_num)

/-- Verify the nontrivial parameter direction also on the less-than-one side. -/
theorem negative_distortion : IsLeast (eigenvalues 2 (-(1/4)) 1 0) (π^2/16) := by
  have eqn : firstValue 2 (-(1/4)) 1 0 = π^2/16 := by
    unfold firstValue
    ring
  rw [← eqn]
  exact isLeast_first (by norm_num) (by norm_num) (by norm_num)

/-- The positive mode solves the actual divergence-form problem in physical coordinates. -/
theorem physical_test :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧
      ∀ x ∈ Ioo (0:ℝ) 1, 0 < u x ∧
        -deriv (fun y => (1+y)^2*deriv u y) x = 4*π^2*weight 1 x*u x := by
  obtain ⟨hm,hp⟩ := physical_ground_mode (q:=0) (b:=1)
    (by norm_num : (0:ℝ) < 1) (by norm_num) (by norm_num : (0:ℝ) < 1)
  refine ⟨_,hm.1,hm.2.1,fun x hx => ⟨hp x hx,?_⟩⟩
  have eqn : firstValue 1 1 1 0 = 4*π^2 := by
    simp [firstValue]
    ring
  simpa only [one_mul,zero_mul,zero_add,add_zero,eqn] using
    physical_equation hm (by norm_num) (by norm_num) hx

#print axioms physical_test
#print axioms nonflat
#print axioms negative_distortion
#print axioms PDELibNextR59.WeightedInterval.isLeast_first
#print axioms PDELibNextR59.WeightedInterval.analytic_first
#print axioms PDELibNextR59.WeightedInterval.physical_ground_mode

end PDELibNextR59.Checks.WeightedInterval
