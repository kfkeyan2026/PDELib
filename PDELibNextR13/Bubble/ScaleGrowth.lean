import PDELibNextR12.Bubble.ScaleInner
import PDELibNextR12.Bubble.ScaleProfile

/-!
# Growth of the actual scale source response before orthogonal correction

Original private PDELib R13 proofs, 2026. The forcing is the actual compact
scale source q = z χ from R12. Its moment is nonzero; no range condition is
assumed here. The genuine zero-outer-trace Green response is bounded linearly
in the outer logarithmic radius. This supplies the numerator estimate for a
subsequent solution-orthogonal augmented inverse. All inherited authorship
and private-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.ScaleGrowth
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total center zeroTrace)
open PDELibNextR12 ScaleSource

/-- Positive first absolute moments are monotone with the integration endpoint. -/
theorem total_weight_mono {t T : ℝ} (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    total t (weight g)≤total T (weight g) := by
  have C : Continuous (weight g) := (continuous_const.add continuous_abs).mul hg.abs
  apply le_of_tendsto_of_tendsto
    (from_left (hi.mono_set (Iic_subset_Iic.mpr ht))) (from_left hi)
  filter_upwards [eventually_le_atBot t] with L hL
  exact intervalIntegral.integral_mono_interval le_rfl hL ht
    (Eventually.of_forall (fun s => by unfold weight;positivity)) (C.intervalIntegrable L T)

/-- Both actual homogeneous moments are controlled by the first absolute moment. -/
theorem moment_abs_bound {t T : ℝ} (ht : t≤T) {v g : ℝ → ℝ}
    (hg : Continuous g) (hv : Continuous v)
    (hi : IntegrableOn (weight g) (Iic T))
    (iv : IntegrableOn v (Iic T)) (hb : ∀s, |v s|≤weight g s) :
    |total t v|≤total T (weight g) := by
  apply le_of_tendsto_of_tendsto
    ((from_left (iv.mono_set (Iic_subset_Iic.mpr ht))).abs) (from_left hi)
  filter_upwards [eventually_le_atBot t] with L hL
  simpa only [one_mul, size, prim, weight] using
    (PDELibBubble.Jacobi.control (L:=L) (T:=T) (l:=L) (u:=t)
      le_rfl hL ht hg hv 1 (fun s _ => by simpa [weight] using hb s))

/-- The actual center-normalized solution for q grows at most linearly. -/
theorem source_center_bound {T t : ℝ} (hT : 1≤T) (ht : t≤T) :
    |center T source t|≤(T+2)*sourceSize := by
  have hi := source_integrable T
  have H := sourceSize_nonneg
  by_cases hn : t≤0
  · have A := ScaleInner.center_inner_tail ht hn source_continuous hi
    have B := total_weight_mono ht source_continuous hi
    rw [sourceSize_total hT] at B
    nlinarith
  · have ht0 : 0≤t := by linarith
    have A : |total t (z*source)|≤sourceSize := by
      rw [←sourceSize_total hT]
      apply moment_abs_bound ht source_continuous (cz.mul source_continuous) hi
        (ScaleSource.moment_integrable source_continuous hi)
      intro s
      simp only [Pi.mul_apply,abs_mul,weight]
      exact mul_le_mul_of_nonneg_right ((abs_z s).trans (by linarith [abs_nonneg s])) (abs_nonneg _)
    have B : |total t (h*source)|≤sourceSize := by
      rw [←sourceSize_total hT]
      apply moment_abs_bound ht source_continuous (ch.mul source_continuous) hi
        (ScaleInner.h_moment_integrable source_continuous hi)
      intro s
      simpa [Pi.mul_apply,abs_mul,weight] using
        mul_le_mul_of_nonneg_right (abs_h s) (abs_nonneg (source s))
    have Ht : |h t|≤T+1 := by
      have Q := abs_h t
      rw [abs_of_nonneg ht0] at Q
      linarith
    have A' := mul_le_mul Ht A (abs_nonneg _) (by linarith : 0≤T+1)
    have B' := mul_le_mul (abs_z t) B (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    rw [ScaleInner.center_eq_improper ht source_continuous hi]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    nlinarith

/-- Genuine zero-trace response to q; no zero source-moment is required. -/
theorem zeroTrace_source_bound {T t : ℝ} (hT : 1≤T) (ht : t≤T) :
    |zeroTrace T source t|≤3*(T+2)*sourceSize := by
  have A := source_center_bound hT ht
  have B := source_center_bound hT (le_refl T)
  have Z := ScaleProfile.z_half hT
  have hp : 0<z T := by linarith
  have W : 0≤(T+2)*sourceSize := mul_nonneg (by linarith) sourceSize_nonneg
  have C : |center T source T/z T|≤2*((T+2)*sourceSize) := by
    rw [abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have D := mul_le_mul_of_nonneg_right C (abs_nonneg (z t))
  have E := mul_le_mul_of_nonneg_left (abs_z t) (show 0≤2*((T+2)*sourceSize) by positivity)
  unfold zeroTrace
  apply (abs_sub _ _).trans
  rw [abs_mul]
  nlinarith

end PDELibNextR13.ScaleGrowth
