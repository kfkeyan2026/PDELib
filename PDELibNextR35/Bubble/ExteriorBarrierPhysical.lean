import PDELibNextR35.Bubble.ExteriorBarrier
import PDELibNextR34.Bubble.WeakRescaling

/-!
# Moving-centre exterior supersolutions in the original physical coordinates

Original private PDELib R35 proofs by OpenAI Codex (contributor barrier_r35).
The physical barrier is 2-Rδ/|x-ξ|. The actual Laplacian is transported through
translation using the iterated derivative identity; no global smoothness at
the excluded pole is imposed. The physical coefficient is exactly the inherited
Liouville Jacobi coefficient. Retain Mathlib, DifferentialGeometry and inherited
PDELib author notices. Personal research use only; no publication or transmission.
-/
noncomputable section
open Set InnerProductSpace
open scoped ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR35.ExteriorBarrierPhysical
open ExteriorBarrier
open PDELibNextR28.EnergyJacobi (coefficient coefficient_nonneg)
open PDELibNextR34.WeakRescaling (affine)

/-- Actual exterior barrier at a positive physical scale and arbitrary centre. -/
def physical (δ R : ℝ) (ξ z : ℂ) : ℝ := barrier (R*δ) (z-ξ)

theorem physical_affine {δ : ℝ} (hδ : 0<δ) (R : ℝ) (ξ y : ℂ) :
    physical δ R ξ (affine δ ξ y)=barrier R y := by
  simp only [physical,affine,add_sub_cancel_left,barrier,norm_smul,
    Real.norm_eq_abs,abs_of_pos hδ]
  congr 1
  field_simp

/-- All derivatives exist at every physical point away from the centre. -/
theorem physical_smooth {ξ z : ℂ} (hz : z≠ξ) (δ R : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (physical δ R ξ) z := by
  exact (barrier_smooth (sub_ne_zero.mpr hz) (R*δ) n).comp z
    (contDiffAt_id.sub contDiffAt_const)

/-- Exact Cartesian Laplacian in physical coordinates. -/
theorem physical_laplacian {ξ z : ℂ} (hz : z≠ξ) (δ R : ℝ) :
    Laplacian.laplacian (physical δ R ξ) z=-(R*δ)/‖z-ξ‖^3 := by
  have he : Laplacian.laplacian (physical δ R ξ) z=
      Laplacian.laplacian (barrier (R*δ)) (z-ξ) := by
    change Laplacian.laplacian (fun w : ℂ => barrier (R*δ) (w-ξ)) z = _
    simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_comp_sub]
  rw [he,barrier_laplacian (sub_ne_zero.mpr hz)]

/-- The positive barrier remains bounded independently of scale and centre. -/
theorem physical_bounds {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) {ξ z : ℂ}
    (hz : R*δ≤‖z-ξ‖) : 1≤physical δ R ξ z ∧ physical δ R ξ z≤2 :=
  barrier_bounds (mul_pos hR hδ) hz

theorem physical_coefficient_tail (δ : ℝ) {ξ z : ℂ} (hz : z≠ξ) :
    coefficient δ ξ z≤8*δ^2/‖z-ξ‖^4 := by
  have hn : 0<‖z-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  unfold coefficient
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [sq_nonneg (δ^2),mul_nonneg (sq_nonneg δ) (sq_nonneg ‖z-ξ‖)]

/-- A strict supersolution of the actual moving-centre physical Jacobi operator.
Its forcing weight has exactly the δ/r³ scale of the physical source norm. -/
theorem physical_strict_supersolution {δ R : ℝ} (hδ : 0<δ) (hR : 8≤R)
    {ξ z : ℂ} (hz : R*δ≤‖z-ξ‖) :
    (R*δ/2)/‖z-ξ‖^3 ≤ -(Laplacian.laplacian (physical δ R ξ) z+
      coefficient δ ξ z*physical δ R ξ z) := by
  have hR0 : 0<R := by linarith
  have hn : 0<‖z-ξ‖ := (mul_pos hR0 hδ).trans_le hz
  have hz0 : z≠ξ := sub_ne_zero.mp (norm_pos_iff.mp hn)
  have hw := (physical_bounds hδ hR0 hz).2
  have hc := physical_coefficient_tail δ hz0
  have hRR : (64:ℝ)≤R*R := by nlinarith
  have hprod : 64*δ≤R*‖z-ξ‖ := by
    have h1 := mul_le_mul_of_nonneg_right hRR hδ.le
    have h2 := mul_le_mul_of_nonneg_left hz hR0.le
    nlinarith
  have htail : 16*δ^2/‖z-ξ‖^4 ≤ (R*δ/2)/‖z-ξ‖^3 := by
    have hnum : 16*δ^2≤R*δ*‖z-ξ‖/2 := by
      have H := mul_le_mul_of_nonneg_right hprod hδ.le
      nlinarith [sq_nonneg δ]
    have H := div_le_div_of_nonneg_right hnum (pow_nonneg hn.le 4)
    convert H using 1
    field_simp
  have hvw : coefficient δ ξ z*physical δ R ξ z≤(R*δ/2)/‖z-ξ‖^3 := by
    calc
      _ ≤ coefficient δ ξ z*2 := mul_le_mul_of_nonneg_left hw (coefficient_nonneg δ ξ z)
      _ ≤ (8*δ^2/‖z-ξ‖^4)*2 := mul_le_mul_of_nonneg_right hc (by norm_num)
      _ = 16*δ^2/‖z-ξ‖^4 := by ring
      _ ≤ _ := htail
  rw [physical_laplacian hz0]
  have hid : -(R*δ)/‖z-ξ‖^3=-(2*((R*δ/2)/‖z-ξ‖^3)) := by ring
  rw [hid]
  linarith

end PDELibNextR35.ExteriorBarrierPhysical
