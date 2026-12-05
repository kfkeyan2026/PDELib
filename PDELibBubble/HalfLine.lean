import PDELibBubble.Jacobi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Uniform inverse up to t=-∞ for continuous radial data of finite first absolute moment.
The range condition and the parameter source are treated separately. -/
noncomputable section
open MeasureTheory Real Filter Topology Set
namespace PDELibBubble.HalfLine
open Jacobi

def weight (g : ℝ → ℝ) (s : ℝ) := (1+|s|)*|g s|
def total (T : ℝ) (v : ℝ → ℝ) := ∫ s in Iic T, v s
def center (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  green T g t + h t*total T (z*g) - z t*total T (h*g)
def zeroTrace (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  center T g t - (center T g T/z T)*z t

private theorem moment_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    IntegrableOn (z*g) (Iic T) ∧ IntegrableOn (h*g) (Iic T) := by
  constructor
  · apply hi.mono' (cz.mul hg).aestronglyMeasurable
    refine ae_of_all _ fun s => ?_
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,weight]
    exact mul_le_mul_of_nonneg_right ((abs_z s).trans (by linarith [abs_nonneg s])) (abs_nonneg _)
  · apply hi.mono' (ch.mul hg).aestronglyMeasurable
    exact ae_of_all _ fun s => by simpa [weight,Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (abs_h s) (abs_nonneg (g s))

private theorem from_left {T : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Iic T)) :
    Tendsto (fun l => prim l v T) atBot (𝓝 (total T v)) :=
  intervalIntegral_tendsto_integral_Iic T hv tendsto_id

private theorem split {t T : ℝ} (ht : t≤T) {v : ℝ → ℝ} (hc : Continuous v)
    (hv : IntegrableOn v (Iic T)) :
    total t v = total T v + prim T v t := by
  have hl := from_left (hv.mono_set (Iic_subset_Iic.mpr ht))
  have hu := (from_left hv).add (tendsto_const_nhds (x := prim T v t))
  apply tendsto_nhds_unique hl
  apply hu.congr'
  exact Eventually.of_forall fun l => intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l T) (hc.intervalIntegrable T t)

theorem center_bound {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) (hm : total T (z*g)=0) :
    |center T g t| ≤ 2*total T (weight g) := by
  obtain ⟨iz,ih⟩ := moment_integrable hg hi
  have ctl (v : ℝ → ℝ) (hv : Continuous v) (iv : IntegrableOn v (Iic T)) (b : ℝ)
      (hld : ∀ s≤t, |b*v s| ≤ weight g s) : |b*total t v| ≤ total T (weight g) := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (from_left (iv.mono_set (Iic_subset_Iic.mpr ht)))).abs) (from_left hi)
    filter_upwards [eventually_le_atBot t] with l hl
    exact Jacobi.control le_rfl hl ht hg hv b fun s hs => hld s hs.2
  have growth (s : ℝ) (hs : |t|≤|s|) : |h t*(z*g) s|≤weight g s := by
    simp only [Pi.mul_apply,abs_mul,weight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (abs_z s)).trans
      ((abs_h t).trans (by linarith))) (abs_nonneg _)
  have A : |h t*total t (z*g)| ≤ total T (weight g) := by
    by_cases hn : t≤0
    · exact ctl _ (cz.mul hg) iz _ fun s hs => growth s (by rw [abs_of_nonpos hn,abs_of_nonpos (hs.trans hn)];linarith)
    · rw [split ht (cz.mul hg) iz,hm,zero_add]
      unfold prim; rw [intervalIntegral.integral_symm t T,mul_neg,abs_neg]
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (from_left hi)
      filter_upwards [eventually_le_atBot t] with l hl
      apply Jacobi.control hl ht le_rfl hg (cz.mul hg)
      exact fun s hs => growth s (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
  have B : |z t*total t (h*g)| ≤ total T (weight g) := by
    apply ctl _ (ch.mul hg) ih
    intro s _
    simp only [Pi.mul_apply,abs_mul,weight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (abs_z t)).trans (abs_h s)) (abs_nonneg _)
  have E : center T g t = h t *total t (z*g) - z t*total t (h*g) := by
    rw [split ht (cz.mul hg) iz,split ht (ch.mul hg) ih]
    unfold center green; ring
  rw [E]; exact (abs_sub _ _).trans (by linarith)

theorem right_inverse (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (zeroTrace T g)) t + 2*p t*zeroTrace T g t = g t := by
  let A := total T (z*g)
  let B := total T (h*g)
  let C := center T g T/z T
  have D (s : ℝ) : HasDerivAt (zeroTrace T g)
      (slope T g s+k s*A-p s*B-C*p s) s :=
    ((((dgreen T s hg).add ((dh s).mul_const A)).sub ((dz s).mul_const B)).sub ((dz s).const_mul C))
  have DD : HasDerivAt (fun s => slope T g s+k s*A-p s*B-C*p s) _ t :=
    ((((dslope T t hg).add ((dk t).mul_const A)).sub ((dp t).mul_const B)).sub ((dp t).const_mul C))
  rw [show deriv (zeroTrace T g)=_ from funext fun s => (D s).deriv,DD.deriv]
  unfold zeroTrace center; dsimp [A,B,C,center];ring

theorem boundary (T : ℝ) (g : ℝ → ℝ) (hz : z T≠0) : zeroTrace T g T=0 := by
  unfold zeroTrace;field_simp;ring

theorem uniform {t T : ℝ} (ht : t≤T) (hz : 1/2≤z T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) (hm : total T (z*g)=0) :
    |zeroTrace T g t| ≤ 6*total T (weight g) := by
  have A := center_bound ht hg hi hm
  have B := center_bound le_rfl hg hi hm
  have pos : 0<z T := by linarith
  have hc : |center T g T/z T| ≤ 4*total T (weight g) := by
    rw [abs_div,abs_of_pos pos]; apply (div_le_iff₀ pos).2
    nlinarith [mul_nonneg (show 0≤total T (weight g) by linarith [abs_nonneg (center T g T)]) (show 0≤z T-1/2 by linarith)]
  unfold zeroTrace;refine (abs_sub _ _).trans ?_;rw [abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg (center T g T/z T)) (abs_z t)]

end PDELibBubble.HalfLine
