import PDELibNextR13.Bubble.ScaleOrthogonal
import PDELibNextR13.Bubble.ScaleGrowth

/-!
# Uniform estimates for the actual solution-orthogonal scale inverse

Original private PDELib R13 proofs, 2026. All constants are explicit in the
fixed compact source and independent of the outer radius beyond the explicit
threshold. Both the solution and the constructed multiplier are estimated
from the actual first absolute source moment. Inherited authorship is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.ScaleUniform
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total zeroTrace)
open PDELibNextR12
open ScaleSource (source gram sourceSize gram_pos sourceSize_nonneg)
open ScaleResolvent ScaleOrthogonal

def baseConstant : ℝ := 6*(1+sourceSize/gram)
def inverseConstant : ℝ := (1+18*sourceSize^2/gram^2)*baseConstant
def multiplierConstant : ℝ := 1/gram+sourceSize*baseConstant/gram^2

theorem baseConstant_pos : 0 < baseConstant := by
  have H : 0 ≤ sourceSize/gram := div_nonneg sourceSize_nonneg gram_pos.le
  unfold baseConstant
  positivity

theorem inverseConstant_pos : 0 < inverseConstant := by
  unfold inverseConstant
  exact mul_pos (by positivity) baseConstant_pos

theorem multiplierConstant_pos : 0 < multiplierConstant := by
  unfold multiplierConstant
  exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) gram_pos)
    (div_nonneg (mul_nonneg sourceSize_nonneg baseConstant_pos.le) (sq_nonneg _))

theorem moment_bound {v : ℝ → ℝ} (hv : Continuous v) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀t∈Icc (-1:ℝ) 1, |v t| ≤ B) : |moment v| ≤ sourceSize*B := by
  have H : Continuous (weight source) :=
    (continuous_const.add continuous_abs).mul ScaleSource.source_continuous.abs
  unfold moment prim
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1:ℝ) ≤ 1)).trans
  calc
    (∫t in (-1:ℝ)..1, |(source*v) t|)  ≤  ∫t in (-1:ℝ)..1, weight source t*B := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((ScaleSource.source_continuous.mul hv).abs.intervalIntegrable _ _)
        ((H.mul continuous_const).intervalIntegrable _ _)
      intro t ht
      simp only [Pi.mul_apply,abs_mul,weight]
      have A := mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg (source t))
      have C : |source t| ≤ (1+|t|)*|source t| := by
        nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (source t))]
      exact A.trans (mul_le_mul_of_nonneg_right C hB)
    _ = sourceSize*B := by rw [intervalIntegral.integral_mul_const];rfl

theorem source_weight_nonneg (T : ℝ) (g : ℝ → ℝ) : 0 ≤ total T (weight g) :=
  integral_nonneg (fun _ => by unfold weight;positivity)

theorem base_bound {T t : ℝ} (hT : threshold ≤ T) (ht : t ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |ScaleSource.solution T g t| ≤ baseConstant*total T (weight g) := by
  have HT : 1 ≤ T := by linarith [threshold_ge_eight]
  exact ScaleSource.solution_bound HT (ScaleProfile.z_half HT) ht hg hi

theorem base_moment_bound {T : ℝ} (hT : threshold ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |moment (ScaleSource.solution T g)| ≤ sourceSize*(baseConstant*total T (weight g)) := by
  apply moment_bound (zeroTrace_continuous T (ScaleSource.project_continuous T hg))
    (mul_nonneg baseConstant_pos.le (source_weight_nonneg T g))
  intro t ht
  exact base_bound hT (by linarith [ht.2,threshold_ge_eight]) hg hi

/-- The growing response divided by its growing moment stays bounded. -/
theorem response_ratio_bound {T t : ℝ} (hT : threshold ≤ T) (ht : t ≤ T) :
    |response T t|/|denominator T| ≤ 18*sourceSize/gram^2 := by
  have HT : 1 ≤ T := by linarith [threshold_ge_eight]
  have G : 0 < gram^2 := sq_pos_of_pos gram_pos
  have D : 0 < |denominator T| := abs_pos.mpr (denominator_ne hT)
  have A := ScaleGrowth.zeroTrace_source_bound HT ht
  have B := denominator_abs_lower hT
  have C : 3*(T+2)*sourceSize ≤ 9*T*sourceSize := by
    nlinarith [sourceSize_nonneg]
  apply (div_le_iff₀ D).mpr
  have E : 9*T*sourceSize ≤ (18*sourceSize/gram^2)*|denominator T| := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ G).mpr
    have F := mul_le_mul_of_nonneg_left B (mul_nonneg (by norm_num : (0:ℝ) ≤ 18) sourceSize_nonneg)
    nlinarith
  exact A.trans (C.trans E)

theorem correction_response_bound {T t : ℝ} (hT : threshold ≤ T) (ht : t ≤ T)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |correction T g*response T t| ≤ 
      (18*sourceSize^2/gram^2)*(baseConstant*total T (weight g)) := by
  have A := base_moment_bound hT hg hi
  have B := response_ratio_bound hT ht
  have H := mul_le_mul A B (by positivity : 0 ≤ |response T t|/|denominator T|)
    (mul_nonneg sourceSize_nonneg
      (mul_nonneg baseConstant_pos.le (source_weight_nonneg T g)))
  unfold correction
  rw [abs_mul,abs_div]
  convert H using 1  <;> ring

/-- Uniform solution estimate; no T occurs in the fixed coefficient. -/
theorem solution_bound {T t : ℝ} (hT : threshold ≤ T) (ht : t ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |solution T g t| ≤ inverseConstant*total T (weight g) := by
  have A := base_bound hT ht hg hi
  have B := correction_response_bound hT ht hg hi
  unfold solution
  apply (abs_sub _ _).trans
  unfold inverseConstant
  nlinarith

theorem correction_bound {T : ℝ} (hT : threshold ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |correction T g| ≤ sourceSize*baseConstant/gram^2*total T (weight g) := by
  have G : 0 < gram^2 := sq_pos_of_pos gram_pos
  have D : 0 < |denominator T| := abs_pos.mpr (denominator_ne hT)
  have Tlarge : 2 ≤ T := by linarith [threshold_ge_eight]
  have B := denominator_abs_lower hT
  have B' : gram^2 ≤ |denominator T| := by nlinarith
  have A := base_moment_bound hT hg hi
  unfold correction
  rw [abs_div]
  calc
    _  ≤  (sourceSize*(baseConstant*total T (weight g)))/|denominator T| :=
      div_le_div_of_nonneg_right A D.le
    _  ≤  (sourceSize*(baseConstant*total T (weight g)))/gram^2 :=
      div_le_div_of_nonneg_left (mul_nonneg sourceSize_nonneg (mul_nonneg baseConstant_pos.le (source_weight_nonneg T g))) G B'
    _ = _ := by ring

theorem multiplier_bound {T : ℝ} (hT : threshold ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |multiplier T g| ≤ multiplierConstant*total T (weight g) := by
  have A := ScaleSource.coefficient_bound hg hi
  have B := correction_bound hT hg hi
  unfold multiplier
  apply (abs_add_le _ _).trans
  calc
    _ ≤ total T (weight g)/gram+(sourceSize*baseConstant/gram^2)*total T (weight g) := add_le_add A B
    _ = _ := by unfold multiplierConstant;ring

/-- The actual finite center value obeys the same uniform bound. -/
theorem innerValue_bound {T : ℝ} (hT : threshold ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |innerValue T g| ≤ inverseConstant*total T (weight g) := by
  apply le_of_tendsto ((solution_inner_limit hg hi).abs)
  filter_upwards [eventually_le_atBot T] with t ht
  exact solution_bound hT ht hg hi

end PDELibNextR13.ScaleUniform
