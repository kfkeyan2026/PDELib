module

public import PDELib.Variational.DualEquation

/-! Affine Dirichlet data for a coercive weak problem on an energy space V.
The choice of a trace space is delegated to the application through the lift g
and the image of the zero-boundary inclusion i. -/
public section
namespace PDELib.Variational.BoundaryLift
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Solve on g+range(i), with data in V' and coercivity only on variations.
The construction is independent of representatives of the same affine class. -/
theorem exists_unique (i : V →L[ℝ] X) (A : X →L[ℝ] V →L[ℝ] ℝ) (g : X) (f : StrongDual ℝ V)
    {c : ℝ} (hc : 0 < c) (hb : ∀ v, c * ‖v‖ * ‖v‖ ≤ A (i v) v) :
    ∃! u : X, u-g ∈ Set.range i ∧ ∀ v, A u v = f v := by
  let a := A.comp i
  let b := f-A g
  let ha : IsCoercive a := ⟨c,hc,hb⟩
  let w := DualEquation.solve ha b
  have hw (v : V) : A (i w) v = f v - A g v := DualEquation.solves ha b v
  refine ⟨g+i w, ⟨⟨w,by simp⟩, fun v => ?_⟩, ?_⟩
  · simp [map_add, hw]
  · rintro z ⟨⟨y,hy⟩,hz⟩
    have he : z = g + i y := by rw [hy]; abel
    have hzero (v : V) : a (y-w) v = (0 : StrongDual ℝ V) v := by
      have h := hz v
      rw [he, map_add, add_apply] at h
      change A (i (y-w)) v = 0
      rw [map_sub, map_sub, sub_apply, hw]
      linarith
    have hnorm := DualEquation.norm_bound (a := a) hb hzero
    have hnonpos : c * ‖y-w‖ ≤ 0 := by simpa using hnorm
    have hn : y-w = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hnonpos hc)
    rw [he, sub_eq_zero.mp hn]
end PDELib.Variational.BoundaryLift
