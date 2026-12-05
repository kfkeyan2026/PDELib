module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic

/-! # First variation of the integral quartic energy on L⁴ 
验证四次积分泛函的一维变分公式。
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PDELib.Variational

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Hölder integrability of four L⁴ factors on an arbitrary measure space. -/
theorem integrable_four_mul_of_memLp {a b c d : X → ℝ}
    (ha : MemLp a 4 μ) (hb : MemLp b 4 μ) (hc : MemLp c 4 μ) (hd : MemLp d 4 μ) :
    Integrable (fun x ↦ (a x * b x) * (c x * d x)) μ := by
  let : ENNReal.HolderTriple 4 4 2 := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hab : MemLp (fun x ↦ a x * b x) 2 μ := ha.fun_mul hb
  have hcd : MemLp (fun x ↦ c x * d x) 2 μ := hc.fun_mul hd
  exact memLp_one_iff_integrable.mp (hab.fun_mul hcd)

/-- The directional derivative of the quartic energy at the origin of a line
in L⁴. No pointwise bounds on either factor are required. -/
theorem hasDerivAt_integral_quartic_zero {u v : X → ℝ}
    (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, (u x + t * v x) ^ 4 ∂μ)
      (4 * ∫ x, u x ^ 3 * v x ∂μ) 0 := by
  have h0 : Integrable (fun x ↦ u x ^ 4) μ := by
    convert integrable_four_mul_of_memLp hu hu hu hu using 2; ring
  have h1 : Integrable (fun x ↦ u x ^ 3 * v x) μ := by
    convert integrable_four_mul_of_memLp hu hu hu hv using 2; ring
  have h2 : Integrable (fun x ↦ u x ^ 2 * v x ^ 2) μ := by
    convert integrable_four_mul_of_memLp hu hu hv hv using 2; ring
  have h3 : Integrable (fun x ↦ u x * v x ^ 3) μ := by
    convert integrable_four_mul_of_memLp hu hv hv hv using 2; ring
  have h4 : Integrable (fun x ↦ v x ^ 4) μ := by
    convert integrable_four_mul_of_memLp hv hv hv hv using 2; ring
  have hpoly (t : ℝ) : (∫ x, (u x + t * v x) ^ 4 ∂μ) =
      (∫ x, u x ^ 4 ∂μ) + (4 * t) * (∫ x, u x ^ 3 * v x ∂μ) +
      (6 * t ^ 2) * (∫ x, u x ^ 2 * v x ^ 2 ∂μ) +
      (4 * t ^ 3) * (∫ x, u x * v x ^ 3 ∂μ) + t ^ 4 * (∫ x, v x ^ 4 ∂μ) := by
    have hi (x) : (u x + t * v x) ^ 4 =
        u x ^ 4 + (4 * t) * (u x ^ 3 * v x) + (6 * t ^ 2) * (u x ^ 2 * v x ^ 2) +
        (4 * t ^ 3) * (u x * v x ^ 3) + t ^ 4 * v x ^ 4 := by ring
    simp_rw [hi]
    rw [integral_add (((h0.fun_add (h1.const_mul (4 * t))).fun_add (h2.const_mul (6 * t ^ 2))).fun_add (h3.const_mul (4 * t ^ 3)))
      (h4.const_mul _), integral_add ((h0.fun_add (h1.const_mul (4 * t))).fun_add (h2.const_mul (6 * t ^ 2))) (h3.const_mul _),
      integral_add (h0.fun_add (h1.const_mul (4 * t))) (h2.const_mul _), integral_add h0 (h1.const_mul _)]
    simp only [integral_const_mul]
  simp_rw [hpoly]
  let d := hasDerivAt_id' (0 : ℝ)
  have hd := ((((hasDerivAt_const (0 : ℝ) (∫ x, u x ^ 4 ∂μ)).add
    ((d.const_mul 4).mul_const (∫ x, u x ^ 3 * v x ∂μ))).add
    (((d.pow 2).const_mul 6).mul_const (∫ x, u x ^ 2 * v x ^ 2 ∂μ))).add
    (((d.pow 3).const_mul 4).mul_const (∫ x, u x * v x ^ 3 ∂μ))).add
    ((d.pow 4).mul_const (∫ x, v x ^ 4 ∂μ))
  change HasDerivAt (fun t : ℝ ↦ (∫ x, u x ^ 4 ∂μ) + (4 * t) * (∫ x, u x ^ 3 * v x ∂μ) +
    (6 * t ^ 2) * (∫ x, u x ^ 2 * v x ^ 2 ∂μ) +
    (4 * t ^ 3) * (∫ x, u x * v x ^ 3 ∂μ) + t ^ 4 * (∫ x, v x ^ 4 ∂μ)) _ 0 at hd
  convert hd using 1; norm_num

/-- The same first variation evaluated at every point of the affine line. -/
theorem hasDerivAt_integral_quartic_line {u v : X → ℝ}
    (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, (u x + s * v x) ^ 4 ∂μ)
      (4 * ∫ x, (u x + t * v x) ^ 3 * v x ∂μ) t := by
  let w := fun x ↦ u x + t * v x
  have hw : MemLp w 4 μ := hu.add (hv.const_mul t)
  have hd := hasDerivAt_integral_quartic_zero hw hv
  have he : HasDerivAt (fun s : ℝ ↦ ∫ x, (w x + s * v x) ^ 4 ∂μ)
      (4 * ∫ x, w x ^ 3 * v x ∂μ) (t - t) := by simpa only [sub_self] using hd
  have hi := he.comp (h := fun s : ℝ ↦ s - t) t ((hasDerivAt_id' t).sub_const t)
  have hcomp (s : ℝ) (x : X) : w x + (s - t) * v x = u x + s * v x := by dsimp [w]; ring
  simpa only [Function.comp_def, hcomp, mul_one] using hi

end PDELib.Variational
