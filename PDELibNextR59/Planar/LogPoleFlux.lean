import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Dilation flux of two planar Green poles

Original private research supplement for Proposition 2.8 of Qing Guo and Yixing Pu,
arXiv:2612.03324. The logarithmic term is differentiated in polar coordinates.
The two regular parts may be different. Mathlib supplies real differentiation,
interval integration and filter limits.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace PDELibNextR59.Planar.LogPoleFlux

abbrev PolarField := ℝ → ℝ → ℝ

def coefficient (mass : ℝ) : ℝ := mass / (2 * Real.pi)

def withPole (mass : ℝ) (h : PolarField) (r t : ℝ) : ℝ :=
  -coefficient mass * Real.log r + h r t

def radial (f : PolarField) (r t : ℝ) : ℝ := deriv (fun s => f s t) r
def angular (f : PolarField) (r t : ℝ) : ℝ := deriv (f r) t

/-- The integrand of r∫_{∂B_r} ν·Tν, including arclength.
The angular derivative already contains the factor r. -/
def density (u v : PolarField) (r t : ℝ) : ℝ :=
  (r * radial u r t) * (r * radial v r t) - angular u r t * angular v r t

def flux (u v : PolarField) (r : ℝ) : ℝ :=
  ∫ t in -Real.pi..Real.pi, density u v r t

/-- The bounds obtained by restricting a regular part with bounded gradient
to circles about the pole. Only the first derivatives enter the flux. -/
structure RegularTrace (h : PolarField) (R M : ℝ) : Prop where
  dr : ∀ r, 0 < r → r < R → ∀ t, DifferentiableAt ℝ (fun s => h s t) r
  dt : ∀ r, 0 < r → r < R → Differentiable ℝ (h r)
  radial_cont : ∀ r, 0 < r → r < R → Continuous (radial h r)
  angular_cont : ∀ r, 0 < r → r < R → Continuous (angular h r)
  radial_bound : ∀ r, 0 < r → r < R → ∀ t, |radial h r t| ≤ M
  angular_bound : ∀ r, 0 < r → r < R → ∀ t, |angular h r t| ≤ r * M

theorem scaled_radial_withPole {mass r t : ℝ} {h : PolarField}
    (hr : 0 < r) (hd : DifferentiableAt ℝ (fun s => h s t) r) :
    r * radial (withPole mass h) r t = -coefficient mass + r * radial h r t := by
  have D := ((Real.hasDerivAt_log hr.ne').const_mul (-coefficient mass)).add hd.hasDerivAt
  change r * deriv (fun s => -coefficient mass * Real.log s + h s t) r = _
  have DD := D.deriv
  change deriv (fun s => -coefficient mass * Real.log s + h s t) r = _ at DD
  rw [DD]
  unfold radial
  field_simp [hr.ne']

theorem angular_withPole {mass r t : ℝ} {h : PolarField}
    (hd : DifferentiableAt ℝ (h r) t) :
    angular (withPole mass h) r t = angular h r t := by
  have D := (hasDerivAt_const t (-coefficient mass * Real.log r)).add hd.hasDerivAt
  have DD := D.deriv
  change angular (withPole mass h) r t = 0 + angular h r t at DD
  simpa only [zero_add] using DD

theorem density_withPole {m n R M r : ℝ} {h k : PolarField}
    (H : RegularTrace h R M) (K : RegularTrace k R M)
    (hr : 0 < r) (hs : r < R) (t : ℝ) :
    density (withPole m h) (withPole n k) r t =
      (-coefficient m + r * radial h r t) * (-coefficient n + r * radial k r t) -
        angular h r t * angular k r t := by
  simp only [density, scaled_radial_withPole hr (H.dr r hr hs t),
    scaled_radial_withPole hr (K.dr r hr hs t), angular_withPole (H.dt r hr hs t),
    angular_withPole (K.dt r hr hs t)]

private theorem cross_error {a b x y z w d : ℝ} (hd : 0 ≤ d)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) (hw : |w| ≤ d) :
    |(-a+x)*(-b+y)-z*w-a*b| ≤ (|a|+|b|)*d + 2*d^2 := by
  rw [show (-a+x)*(-b+y)-z*w-a*b = (-a*y + -b*x) + (x*y + -(z*w)) by ring]
  calc
    _ ≤ (|-a*y| + |-b*x|) + (|x*y| + |-(z*w)|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ = (|a| *|y| + |b| *|x|) + (|x| *|y| + |z| *|w|) := by simp only [abs_mul, abs_neg]
    _ ≤ (|a| *d + |b| *d) + (d*d + d*d) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg a))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg b)))
        (add_le_add (mul_le_mul hx hy (abs_nonneg y) hd)
          (mul_le_mul hz hw (abs_nonneg w) hd))
    _ = _ := by ring

private theorem constant_flux (m n : ℝ) :
    (∫ _t in -Real.pi..Real.pi, coefficient m * coefficient n) =
      m * n / (2 * Real.pi) := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, coefficient]
  field_simp [Real.pi_ne_zero]
  ring

theorem density_continuous {m n R M r : ℝ} {h k : PolarField}
    (H : RegularTrace h R M) (K : RegularTrace k R M)
    (hr : 0 < r) (hs : r < R) :
    Continuous (density (withPole m h) (withPole n k) r) := by
  rw [show density (withPole m h) (withPole n k) r =
    (fun t => (-coefficient m + r * radial h r t) * (-coefficient n + r * radial k r t) -
      angular h r t * angular k r t) from funext (density_withPole H K hr hs)]
  exact ((continuous_const.add (continuous_const.mul (H.radial_cont r hr hs))).mul
    (continuous_const.add (continuous_const.mul (K.radial_cont r hr hs)))).sub
    ((H.angular_cont r hr hs).mul (K.angular_cont r hr hs))

/-- A finite-radius estimate. In particular it controls circles on which the
two regular parts have nonzero normal and tangential derivatives. -/
theorem flux_error_bound {m n R M r : ℝ} {h k : PolarField}
    (H : RegularTrace h R M) (K : RegularTrace k R M) (hM : 0 ≤ M)
    (hr : 0 < r) (hs : r < R) :
    |flux (withPole m h) (withPole n k) r - m*n/(2*Real.pi)| ≤
      ((|coefficient m| + |coefficient n|)*(r*M) + 2*(r*M)^2) *
        |Real.pi - (-Real.pi)| := by
  have hD := density_continuous (m := m) (n := n) H K hr hs
  rw [flux, ← constant_flux m n, ← intervalIntegral.integral_sub
    (hD.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs, density_withPole H K hr hs t]
  apply cross_error (mul_nonneg hr.le hM)
  · simpa only [abs_mul, abs_of_pos hr] using mul_le_mul_of_nonneg_left (H.radial_bound r hr hs t) hr.le
  · simpa only [abs_mul, abs_of_pos hr] using mul_le_mul_of_nonneg_left (K.radial_bound r hr hs t) hr.le
  · exact H.angular_bound r hr hs t
  · exact K.angular_bound r hr hs t

theorem flux_tendsto {m n R M : ℝ} {h k : PolarField}
    (hR : 0 < R) (hM : 0 ≤ M) (H : RegularTrace h R M) (K : RegularTrace k R M) :
    Tendsto (flux (withPole m h) (withPole n k)) (𝓝[>] 0) (𝓝 (m*n/(2*Real.pi))) := by
  let bound (r : ℝ) :=
    ((|coefficient m| + |coefficient n|)*(r*M) + 2*(r*M)^2) * |Real.pi - (-Real.pi)|
  have c : Continuous bound := by dsimp [bound]; fun_prop
  have z : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    simpa [bound] using (c.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  have e : Tendsto (fun r => flux (withPole m h) (withPole n k) r -
      m*n/(2*Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono inf_le_left]
      with r hr hs
    rw [Real.norm_eq_abs]
    exact flux_error_bound H K hM hr hs
  simpa only [sub_add_cancel, zero_add] using e.add_const (m*n/(2*Real.pi))

/-- The source weights are nonnegative from weak convergence. Once the disk
identity has supplied the fixed-radius value, both become strictly positive. -/
theorem mass_product_of_disk_flux {m n E R M : ℝ} {h k : PolarField}
    (hR : 0 < R) (hM : 0 ≤ M) (H : RegularTrace h R M) (K : RegularTrace k R M)
    (hE : 0 < E) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hflux : ∀ᶠ r in 𝓝[>] 0, flux (withPole m h) (withPole n k) r = 4*E) :
    m*n = 8*Real.pi*E ∧ 0 < m ∧ 0 < n := by
  have hfix : Tendsto (flux (withPole m h) (withPole n k)) (𝓝[>] 0) (𝓝 (4*E)) :=
    tendsto_const_nhds.congr' (hflux.mono fun _ hx => hx.symm)
  have heq := tendsto_nhds_unique (flux_tendsto hR hM H K) hfix
  have hprod : m*n = 8*Real.pi*E := by
    have hh := (div_eq_iff (show 2*Real.pi ≠ 0 by positivity)).mp heq
    linarith
  have hpos : 0 < m*n := by rw [hprod]; positivity
  exact ⟨hprod, lt_of_le_of_ne hm (fun z => by simp [← z] at hpos),
    lt_of_le_of_ne hn (fun z => by simp [← z] at hpos)⟩

end PDELibNextR59.Planar.LogPoleFlux
