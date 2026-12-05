import PDELibNextR2.Elliptic.DiskGreenBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
open Real Complex Filter Topology
namespace PDELibBubble.Robin
open PDELib.Elliptic.DiskGreen

/-- Restriction of the actual Dirichlet Robin function to any line through its pole. -/
def axis (w : ℂ) (t : ℝ) := robin ((t:ℂ)*w)
def model (w : ℂ) (t : ℝ) := -Real.log (1-t^2*‖w‖^2)/(2*Real.pi)

private theorem near (w : ℂ) : axis w =ᶠ[𝓝 0] model w := by
  have hc : Continuous (fun t : ℝ => ‖(t:ℂ)*w‖) := by fun_prop
  have hn := (isOpen_lt hc continuous_const).mem_nhds (x := (0:ℝ)) (show ‖((0:ℝ):ℂ)*w‖<1 by simp)
  filter_upwards [hn] with t ht
  rw [axis,robin_eq ht,model,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

private theorem derivModel (w : ℂ) (t : ℝ) (hn : 1-t^2*‖w‖^2 ≠ 0) :
    HasDerivAt (model w) (t*‖w‖^2/(Real.pi*(1-t^2*‖w‖^2))) t := by
  have A := (((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).mul_const (‖w‖^2))).log hn)
  have D : HasDerivAt (model w) _ t := (A.neg.div_const (2*Real.pi))
  convert D using 1
  simp [id,Pi.sub_apply];field_simp

theorem first_second (w : ℂ) :
    deriv (axis w) 0 = 0 ∧ deriv (deriv (axis w)) 0 = ‖w‖^2/Real.pi := by
  have cn : Continuous (fun t : ℝ => 1-t^2*‖w‖^2) := by fun_prop
  have hn := cn.continuousAt.eventually_ne (x := (0:ℝ)) (y := (0:ℝ)) (by norm_num : 1-(0:ℝ)^2*‖w‖^2≠0)
  have D := (near w).deriv
  have E : deriv (axis w) =ᶠ[𝓝 0] (fun t : ℝ => t*‖w‖^2/(Real.pi*(1-t^2*‖w‖^2))) := by
    filter_upwards [D,hn] with t ht hne
    exact ht.trans (derivModel w t hne).deriv
  constructor
  · simpa using E.self_of_nhds
  · rw [E.deriv_eq]
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (‖w‖^2)).div
      (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖w‖^2))).const_mul Real.pi)
      (by simp)
    convert h.deriv using 1
    · rfl
    · simp [id];field_simp

theorem nondegenerate_center (w : ℂ) (hw : w≠0) :
    deriv (axis w) 0 = 0 ∧ 0 < deriv (deriv (axis w)) 0 := by
  rw [(first_second w).1,(first_second w).2];exact ⟨rfl,div_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) Real.pi_pos⟩

end PDELibBubble.Robin
