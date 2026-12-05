import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Variation of parameters for radial Liouville in t=log(r/δ).
The data norm is the first absolute moment in log radius. -/
noncomputable section
open Real MeasureTheory Set
namespace PDELibBubble.Jacobi

def z (t : ℝ) := (Real.exp (2*t)-1)/(Real.exp (2*t)+1)
def p (t : ℝ) := 1-z t^2
def h (t : ℝ) := t*z t-1
def k (t : ℝ) := z t+t*p t

theorem dz (t : ℝ) : HasDerivAt z (p t) t := by
  have he := (((hasDerivAt_id t).const_mul 2).exp)
  have hn : Real.exp (2*t)+1 ≠ 0 := by positivity
  convert ((he.sub_const 1).div (he.add_const 1) hn) using 1
  all_goals first | rfl | (simp [z,p,id]; field_simp; ring)

theorem dp (t : ℝ) : HasDerivAt p (-2*p t*z t) t := by
  convert (hasDerivAt_const t (1:ℝ)).sub ((dz t).pow 2) using 1
  all_goals first | rfl | (simp [p]; ring)
theorem dh (t : ℝ) : HasDerivAt h (k t) t := by
  convert (((hasDerivAt_id t).mul (dz t)).sub_const 1) using 1
  all_goals first | rfl | simp [k,id]
theorem dk (t : ℝ) : HasDerivAt k (-2*p t*h t) t := by
  convert (dz t).add ((hasDerivAt_id t).mul (dp t)) using 1
  all_goals first | rfl | (simp [h,id,p]; ring)
theorem wronskian (t : ℝ) : k t*z t-p t*h t=1 := by unfold k h p; ring

def prim (L : ℝ) (g : ℝ → ℝ) (t : ℝ) := ∫ s in L..t, g s
theorem dprim (L t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (prim L g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
theorem cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
theorem ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt

def green (L : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  h t * prim L (z*g) t - z t * prim L (h*g) t
def slope (L : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  k t * prim L (z*g) t - p t * prim L (h*g) t
theorem dgreen (L t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (green L g) (slope L g t) t := by
  convert ((dh t).mul (dprim L t (cz.mul hg))).sub ((dz t).mul (dprim L t (ch.mul hg))) using 1
  all_goals first | rfl | (simp [slope]; ring)
theorem dslope (L t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (slope L g) (g t-2*p t*green L g t) t := by
  convert ((dk t).mul (dprim L t (cz.mul hg))).sub ((dp t).mul (dprim L t (ch.mul hg))) using 1
  all_goals first | rfl | (simp [green]; linear_combination -g t * wronskian t)

def inverse (L T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  green L g t - (green L g T/z T)*z t

theorem right_inverse (L T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    deriv (deriv (inverse L T g)) t + 2*p t*inverse L T g t = g t := by
  let c := green L g T/z T
  have D (s : ℝ) : deriv (inverse L T g) s = slope L g s-c*p s :=
    ((dgreen L s hg).sub ((dz s).const_mul c)).deriv
  rw [show deriv (inverse L T g)=(fun s => slope L g s-c*p s) from funext D]
  have d : HasDerivAt (fun s => slope L g s-c*p s) _ t := (dslope L t hg).sub ((dp t).const_mul c)
  rw [d.deriv]
  dsimp [inverse,c]; ring

theorem boundary (L T : ℝ) (g : ℝ → ℝ) (hz : z T ≠ 0) : inverse L T g T = 0 := by
  unfold inverse; field_simp; ring

theorem abs_z (s : ℝ) : |z s| ≤ 1 := by
  have he := Real.exp_pos (2*s)
  unfold z; apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity)).2; linarith
  · apply (div_le_iff₀ (by positivity)).2; linarith

theorem abs_h (s : ℝ) : |h s| ≤ 1+|s| := by
  calc
    |h s| ≤ |s*z s| + |(1:ℝ)| := abs_sub _ _
    _ ≤ 1+|s| := by rw [abs_mul,abs_one]; nlinarith [mul_le_mul_of_nonneg_left (abs_z s) (abs_nonneg s)]

def size (L T : ℝ) (g : ℝ → ℝ) := ∫ s in L..T, (1+|s|)*|g s|

theorem control {L T l u : ℝ} (hl : L≤l) (hlu : l≤u) (hu : u≤T)
    {g v : ℝ → ℝ} (hg : Continuous g) (hv : Continuous v) (b : ℝ)
    (h : ∀ s ∈ Icc l u, |b*v s|≤(1+|s|)*|g s|) :
    |b * prim l v u| ≤ size L T g := by
  have hw : Continuous (fun s : ℝ => (1+|s|)*|g s|) := by fun_prop
  unfold prim size
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hlu).trans ?_
  refine (intervalIntegral.integral_mono_on hlu ((continuous_const.mul hv).abs.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _) h).trans ?_
  exact intervalIntegral.integral_mono_interval hl hlu hu (Filter.Eventually.of_forall (fun s => by positivity)) (hw.intervalIntegrable _ _)

theorem green_bound {L T t : ℝ} (hl : L≤t) (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hm : prim L (z*g) T = 0) :
    |green L g t| ≤ 2*size L T g := by
  have aux (s : ℝ) (hs : |t|≤|s|) : |h t*(z*g) s|≤(1+|s|)*|g s| := by
    simp only [Pi.mul_apply,abs_mul]
    calc
      _ = (|h t| * |z s|)*|g s| := by ring
      _ ≤ (1+|s|)*|g s| := by
        gcongr
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_z s)).trans ((abs_h t).trans (by linarith))
  have A : |h t * prim L (z*g) t| ≤ size L T g := by
    by_cases hneg : t≤0
    · apply control le_rfl hl ht hg (cz.mul hg)
      exact fun s hs => aux s (by rw [abs_of_nonpos hneg,abs_of_nonpos (hs.2.trans hneg)]; linarith [hs.2])
    · have eqn := intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((cz.mul hg).intervalIntegrable L t) ((cz.mul hg).intervalIntegrable t T)
      change prim L (z*g) t + prim t (z*g) T = prim L (z*g) T at eqn
      rw [hm] at eqn
      rw [show prim L (z*g) t = -prim t (z*g) T by linarith,mul_neg,abs_neg]
      apply control hl ht le_rfl hg (cz.mul hg)
      exact fun s hs => aux s (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
  have B : |z t * prim L (h*g) t| ≤ size L T g := by
    apply control le_rfl hl ht hg (ch.mul hg)
    intro s _
    simp only [Pi.mul_apply,abs_mul]
    calc
      _ = (|z t| *|h s|)*|g s| := by ring
      _ ≤ (1+|s|)*|g s| := by
        gcongr
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_z t)).trans (abs_h s)
  unfold green
  exact (abs_sub _ _).trans (by linarith)

theorem uniform_bound {L T t : ℝ} (hl : L≤t) (ht : t≤T) (hT : 1/2 ≤ z T)
    {g : ℝ → ℝ} (hg : Continuous g) (hm : prim L (z*g) T = 0) :
    |inverse L T g t| ≤ 6*size L T g := by
  have A := green_bound hl ht hg hm
  have B := green_bound (hl.trans ht) le_rfl hg hm
  have pos : 0<z T := by linarith
  have hc : |green L g T/z T| ≤ 4*size L T g := by
    rw [abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).2
    nlinarith [mul_nonneg (show 0≤size L T g by linarith [abs_nonneg (green L g T)]) (show 0≤z T-1/2 by linarith)]
  unfold inverse
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg (green L g T / z T)) (abs_z t)]

end PDELibBubble.Jacobi
