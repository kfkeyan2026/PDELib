import PDELibNextR59.Bubble.TranslatedDisk

/-! Private numerical and geometric witnesses for the arbitrary-disk branch. -/
noncomputable section
open Set Metric Filter Topology MeasureTheory InnerProductSpace
namespace PDELibNextR59.Checks.TranslatedDisk
open PDELibNextR59.TranslatedDisk

/-- At the off-origin disk centre, this exact nonlinear solution has load 8/25. -/
theorem nonunit_equation (z : ℂ) :
    -Laplacian.laplacian (field (1 + Complex.I) 2 1) z =
      (8 / 25 : ℝ) * Real.exp (field (1 + Complex.I) 2 1 z) := by
  rw [equation _ _ (by norm_num)]
  norm_num [load]

/-- At unit bubble scale the physical disk captures precisely 32π/5. -/
theorem nonunit_mass :
    (∫ z in ball (1 + Complex.I) 2, source (1 + Complex.I) 2 1 z) = 32 * Real.pi / 5 := by
  rw [mass _ _ (by norm_num) (by norm_num)]
  ring

theorem nonunit_boundary :
    field (1 + Complex.I) 2 1 ((1 + Complex.I) + 2) = 0 := by
  apply boundary _ (by norm_num)
  rw [frontier_ball _ (by norm_num), mem_sphere, dist_eq_norm]
  norm_num

end PDELibNextR59.Checks.TranslatedDisk
