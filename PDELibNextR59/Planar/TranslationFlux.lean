import PDELibNextR59.Planar.LogPoleFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Translation flux at a planar Green pole

Private PDELib research supplement to Proposition 2.8 of Qing Guo and Yixing Pu,
arXiv:2612.03324. Written for PDELib using Mathlib's derivative, integral and
limit theorems. The stress convention is twice the polarized Dirichlet stress.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
open PDELibNextR59.Planar.LogPoleFlux
namespace PDELibNextR59.Planar.TranslationFlux

/-- Components of a fixed Cartesian test direction in the normal/tangent frame.
Only the properties used by the flux estimate are recorded. -/
structure Direction where
  normal : ℝ → ℝ
  tangent : ℝ → ℝ
  cn : Continuous normal
  ct : Continuous tangent
  bn : ∀ t, |normal t| ≤ 1
  bt : ∀ t, |tangent t| ≤ 1
  mean_zero : (∫ t in -Real.pi..Real.pi, normal t) = 0

def xDir : Direction where
  normal := Real.cos
  tangent := fun t => -Real.sin t
  cn := Real.continuous_cos
  ct := Real.continuous_sin.neg
  bn := Real.abs_cos_le_one
  bt := fun t => by simpa using Real.abs_sin_le_one t
  mean_zero := by simp [integral_cos]

def yDir : Direction where
  normal := Real.sin
  tangent := Real.cos
  cn := Real.continuous_sin
  ct := Real.continuous_cos
  bn := Real.abs_sin_le_one
  bt := Real.abs_cos_le_one
  mean_zero := by simp [integral_sin]

def tangential (h : PolarField) (r t : ℝ) : ℝ := angular h r t / r

/-- The actual directional derivative of the regular remainder in the polar frame. -/
def jet (d : Direction) (h : PolarField) (r t : ℝ) : ℝ :=
  radial h r t * d.normal t + tangential h r t * d.tangent t

/-- The boundary stress evaluated against a fixed translation, including arclength. -/
def density (d : Direction) (u v : PolarField) (r t : ℝ) : ℝ :=
  (((r * radial u r t) * (r * radial v r t) - angular u r t * angular v r t) * d.normal t +
   ((r * radial u r t) * angular v r t + angular u r t * (r * radial v r t)) * d.tangent t) / r

def integral (d : Direction) (u v : PolarField) (r : ℝ) : ℝ :=
  ∫ t in -Real.pi..Real.pi, density d u v r t

def regularStress (d : Direction) (h k : PolarField) (r t : ℝ) : ℝ :=
  (radial h r t * radial k r t - tangential h r t * tangential k r t) * d.normal t +
  (radial h r t * tangential k r t + tangential h r t * radial k r t) * d.tangent t

/-- Exact cancellation of the cross terms with the pole isolates the two regular gradients. -/
theorem density_expansion {m n R M r : ℝ} {h k : PolarField}
    (H : RegularTrace h R M) (K : RegularTrace k R M) (hr : 0 < r) (hs : r < R)
    (d : Direction) (t : ℝ) :
    density d (withPole m h) (withPole n k) r t =
      coefficient m * coefficient n / r * d.normal t -
      coefficient m * jet d k r t - coefficient n * jet d h r t + r * regularStress d h k r t := by
  simp only [density, scaled_radial_withPole hr (H.dr r hr hs t),
    scaled_radial_withPole hr (K.dr r hr hs t), angular_withPole (H.dt r hr hs t),
    angular_withPole (K.dt r hr hs t), jet, regularStress, tangential]
  field_simp [hr.ne']
  ring

private theorem tangential_bound {R M r : ℝ} {h : PolarField} (H : RegularTrace h R M)
    (hr : 0 < r) (hs : r < R) (t : ℝ) : |tangential h r t| ≤ M := by
  rw [tangential, abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm]
  exact H.angular_bound r hr hs t

private theorem stress_bound {R M r : ℝ} {h k : PolarField}
    (H : RegularTrace h R M) (K : RegularTrace k R M) (hM : 0 ≤ M)
    (hr : 0 < r) (hs : r < R) (d : Direction) (t : ℝ) :
    |regularStress d h k r t| ≤ 4 * M^2 := by
  have prod {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a*b| ≤ M^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul ha hb (abs_nonneg b) hM
  have Ha := H.radial_bound r hr hs t
  have Hb := tangential_bound H hr hs t
  have Ka := K.radial_bound r hr hs t
  have Kb := tangential_bound K hr hs t
  unfold regularStress
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (M^2+M^2)*1 + (M^2+M^2)*1 := by
      apply add_le_add
      · apply mul_le_mul ((abs_sub _ _).trans (add_le_add (prod Ha Ka) (prod Hb Kb))) (d.bn t)
          (abs_nonneg _) (by positivity)
      · apply mul_le_mul ((abs_add_le _ _).trans (add_le_add (prod Ha Kb) (prod Hb Ka))) (d.bt t)
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Continuity of the actual projected gradient at the centre, uniformly on shrinking circles. -/
def HasJet (d : Direction) (h : PolarField) (value : ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] 0, ∀ t, |jet d h r t - value| ≤ e r

private theorem reference_integral (d : Direction) (a b : ℝ) :
    (∫ t in -Real.pi..Real.pi, a * d.normal t + b) = (2*Real.pi)*b := by
  rw [intervalIntegral.integral_add ((d.cn.const_mul a).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    d.mean_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The singular order 1/r term has zero circle mean, and the regular-regular
stress tends to zero with the radius. The mixed terms yield the centre force. -/
theorem tendsto_translation {m n R M H₀ K₀ : ℝ} {h k : PolarField}
    (hR : 0 < R) (hM : 0 ≤ M) (H : RegularTrace h R M) (K : RegularTrace k R M)
    (d : Direction) (jh : HasJet d h H₀) (jk : HasJet d k K₀) :
    Tendsto (integral d (withPole m h) (withPole n k)) (𝓝[>] 0) (𝓝 (-m*K₀-n*H₀)) := by
  obtain ⟨eh, teh, beh⟩ := jh
  obtain ⟨ek, tek, bek⟩ := jk
  let a := coefficient m
  let b := coefficient n
  let v := -a*K₀-b*H₀
  have target : 2*Real.pi*v = -m*K₀-n*H₀ := by
    dsimp [v, a, b, coefficient]
    field_simp [Real.pi_ne_zero]
  let err (r : ℝ) := (|a| * ek r + |b| * eh r + r * (4*M^2)) * |Real.pi - (-Real.pi)|
  have tr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left inf_le_left
  have terr : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [err] using (((tek.const_mul |a|).add (teh.const_mul |b|)).add
      (tr.mul_const (4*M^2))).mul_const |Real.pi - (-Real.pi)|
  have diff : Tendsto (fun r => integral d (withPole m h) (withPole n k) r - (2*Real.pi)*v)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ terr
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono inf_le_left,
      beh, bek] with r hr hs heh hek
    have Hr : 0 < r := hr
    have C (f : PolarField) (F : RegularTrace f R M) : Continuous (tangential f r) :=
      (F.angular_cont r Hr hs).div_const _
    have J (f : PolarField) (F : RegularTrace f R M) : Continuous (jet d f r) :=
      ((F.radial_cont r Hr hs).mul d.cn).add ((C f F).mul d.ct)
    have S : Continuous (regularStress d h k r) :=
      ((((H.radial_cont r Hr hs).mul (K.radial_cont r Hr hs)).sub ((C h H).mul (C k K))).mul
       d.cn).add (((((H.radial_cont r Hr hs).mul (C k K)).add ((C h H).mul
       (K.radial_cont r Hr hs)))).mul d.ct)
    have D : Continuous (density d (withPole m h) (withPole n k) r) := by
      rw [funext (density_expansion H K Hr hs d)]
      exact ((((d.cn.const_mul _).sub ((J k K).const_mul _)).sub ((J h H).const_mul _))).add
        (S.const_mul _)
    have RC : Continuous (fun t => (a*b/r) * d.normal t + v) := (d.cn.const_mul _).add continuous_const
    unfold integral
    rw [← reference_integral d (a*b/r) v, ← intervalIntegral.integral_sub
      (D.intervalIntegrable _ _) (RC.intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [Real.norm_eq_abs, density_expansion H K Hr hs d t]
    change |a*b/r*d.normal t-a*jet d k r t-b*jet d h r t+r*regularStress d h k r t -
      (a*b/r*d.normal t+(-a*K₀-b*H₀))| ≤ _
    rw [show a*b/r*d.normal t-a*jet d k r t-b*jet d h r t+r*regularStress d h k r t -
      (a*b/r*d.normal t+(-a*K₀-b*H₀)) =
      ((-a)*(jet d k r t-K₀)+(-b)*(jet d h r t-H₀)) + r*regularStress d h k r t by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · simp only [abs_mul, abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (hek t) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (heh t) (abs_nonneg _))
    · rw [abs_mul, abs_of_pos Hr]
      exact mul_le_mul_of_nonneg_left (stress_bound H K hM Hr hs d t) Hr.le
  rw [← target]
  simpa only [sub_add_cancel, zero_add] using diff.add_const ((2*Real.pi)*v)

/-- Vanishing translation flux forces a weighted balance of the actual regular gradients. -/
theorem force_balance {m n R M H₀ K₀ : ℝ} {h k : PolarField}
    (hR : 0 < R) (hM : 0 ≤ M) (H : RegularTrace h R M) (K : RegularTrace k R M)
    (d : Direction) (jh : HasJet d h H₀) (jk : HasJet d k K₀)
    (hz : ∀ᶠ r in 𝓝[>] 0, integral d (withPole m h) (withPole n k) r = 0) :
    m*K₀+n*H₀=0 := by
  have t0 : Tendsto (integral d (withPole m h) (withPole n k)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun _ hx => hx.symm)
  linarith [tendsto_nhds_unique (tendsto_translation hR hM H K d jh jk) t0]

end PDELibNextR59.Planar.TranslationFlux
