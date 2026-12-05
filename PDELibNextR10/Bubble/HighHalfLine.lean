import PDELibNextR9.Bubble.HighModeBounds
import PDELibNextR8.Bubble.TranslationHalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Actual high angular Green inverse on the logarithmic halfline

Original private PDELib R10 proofs, 2026. The R6 fundamental solutions and
finite Green inverse are reused with their recorded provenance. Mathlib's
improper-integral convergence (including David Loeffler's exponential integral
lemmas) supplies the infinite inner endpoint. The load is continuous and bounded
only on the relevant halfline; no inner vanishing or assumed inverse is used.
These are channel equations, not a completed multidimensional PDE inverse.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR10.HighHalfLine
open PDELibBubble.Jacobi (prim p z abs_z)
open PDELibNextR6.AngularGreen

open PDELibNextR8.TranslationHalfLine (total)

/-- An anchored expression for a genuinely improper Green source. -/
def source (T n : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  PDELibNextR6.AngularGreen.source T T n g t +
    q (-n) t * total T (q n*g) / W n

def slope (T n : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  sourceSlope T T n g t + dq (-n) t * total T (q n*g) / W n

/-- The outer Dirichlet correction is made with the regular homogeneous mode. -/
def inverse (T n : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  source T n g t - (source T n g T / q n T) * q n t

theorem q_continuous (n : ℝ) : Continuous (q n) :=
  continuous_iff_continuousAt.mpr fun t => (q_deriv n t).continuousAt

theorem q_bound {n : ℝ} (hn : 0≤n) (t : ℝ) :
    |q n t|≤(n+1)*Real.exp (n*t) := by
  have H : |n-z t|≤n+1 := (abs_sub _ _).trans (by
    rw [abs_of_nonneg hn]; linarith [abs_z t])
  unfold q
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- The improper integral is proved convergent from the actual exponential
fundamental solution and a bound on the permitted halfline. -/
theorem moment_integrable {T n M : ℝ} (hn : 0<n) (_hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t≤T, |g t|≤M) :
    IntegrableOn (q n*g) (Iic T) := by
  apply ((integrableOn_exp_mul_Iic hn T).const_mul ((n+1)*M)).mono'
    ((q_continuous n).mul hg).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  have H := mul_le_mul (q_bound hn.le t) (hb t ht) (abs_nonneg _) (by positivity : 0≤(n+1)*Real.exp (n*t))
  nlinarith

/-- Exact formula with integral from minus infinity at each interior radius. -/
theorem source_eq_improper {T n t : ℝ} (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (q n*g) (Iic T)) :
    source T n g t =
      (q (-n) t*total t (q n*g)+q n t*prim t (q (-n)*g) T)/W n := by
  rw [PDELibNextR8.TranslationHalfLine.split ht ((q_continuous n).mul hg) hi]
  unfold source PDELibNextR6.AngularGreen.source
  ring

theorem source_deriv (T n t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (source T n g) (slope T n g t) t :=
  (PDELibNextR6.AngularGreen.source_deriv T T n t hg).add
    (((q_deriv (-n) t).mul_const _).div_const _)

theorem slope_deriv {n : ℝ} (hn : 1<n) (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (slope T n g) ((n^2-2*p t)*source T n g t+g t) t := by
  convert (PDELibNextR6.AngularGreen.slope_deriv hn T T t hg).add
    (((dq_deriv (-n) t).mul_const (total T (q n*g))).div_const (W n)) using 1
  · rfl
  · simp only [source,neg_sq]
    ring

theorem inverse_deriv (T n t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (inverse T n g)
      (slope T n g t-(source T n g T/q n T)*dq n t) t :=
  (source_deriv T n t hg).sub ((q_deriv n t).const_mul _)

theorem inverse_second_deriv {n : ℝ} (hn : 1<n) (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s => slope T n g s-(source T n g T/q n T)*dq n s)
      ((n^2-2*p t)*inverse T n g t+g t) t := by
  convert (slope_deriv hn T t hg).sub ((dq_deriv n t).const_mul (source T n g T/q n T)) using 1
  unfold inverse
  ring

/-- Actual differential equation of the constructed improper inverse. -/
theorem right_inverse {n : ℝ} (hn : 1<n) (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (inverse T n g)) t+(2*p t-n^2)*inverse T n g t=g t := by
  rw [show deriv (inverse T n g)=_ from funext fun s => (inverse_deriv T n s hg).deriv,
    (inverse_second_deriv hn T t hg).deriv]
  ring

theorem trace {n : ℝ} (hn : 1<n) (T : ℝ) (g : ℝ → ℝ) : inverse T n g T=0 := by
  unfold inverse
  field_simp [(q_positive hn T).ne']
  ring

theorem inverse_continuous (T n : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (inverse T n g) :=
  continuous_iff_continuousAt.mpr fun t => (inverse_deriv T n t hg).continuousAt

/-- The finite-endpoint primitives converge to the anchored improper primitive. -/
theorem primitive_limit {T n : ℝ} (t : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (q n*g) (Iic T)) :
    Tendsto (fun L => prim L (q n*g) t) atBot
      (𝓝 (total T (q n*g)+prim T (q n*g) t)) := by
  have H := (PDELibNextR8.TranslationHalfLine.from_left hi).add
    (tendsto_const_nhds (x:=prim T (q n*g) t))
  apply H.congr'
  exact Eventually.of_forall fun L => intervalIntegral.integral_add_adjacent_intervals
    (((q_continuous n).mul hg).intervalIntegrable L T)
    (((q_continuous n).mul hg).intervalIntegrable T t)

/-- The actual finite Green sources converge to this constructed source. -/
theorem source_limit {T n : ℝ} (t : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (q n*g) (Iic T)) :
    Tendsto (fun L => PDELibNextR6.AngularGreen.source L T n g t) atBot
      (𝓝 (source T n g t)) := by
  convert (((primitive_limit t hg hi).const_mul (q (-n) t)).add
    (tendsto_const_nhds (x:=q n t*prim t (q (-n)*g) T))).div_const (W n) using 1
  · rfl
  · congr 1
    unfold source PDELibNextR6.AngularGreen.source
    ring

/-- No finite inner cutoff is retained: the actual R6 inverses converge as
L tends to minus infinity. -/
theorem inverse_limit {T n : ℝ} (t : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (q n*g) (Iic T)) :
    Tendsto (fun L => PDELibNextR6.AngularGreen.inverse L T n g t) atBot
      (𝓝 (inverse T n g t)) :=
  (source_limit t hg hi).sub (((source_limit T hg hi).div_const (q n T)).mul_const (q n t))

/-- The summable high-frequency bound now holds on the entire permitted
halfline, with no finite inner endpoint or inner-zero forcing hypothesis. -/
theorem inverse_bound {T n t M : ℝ} (hn : 2≤n) (ht : t≤T) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ s≤T, |g s|≤M) :
    |inverse T n g t|≤12*M/n^2 := by
  have hi := moment_integrable (by linarith : 0<n) hM hg hb
  apply le_of_tendsto_of_tendsto (inverse_limit t hg hi).abs tendsto_const_nhds
  filter_upwards [eventually_le_atBot t] with L hL
  exact PDELibNextR9.HighModeBounds.inverse_sup_bound hn hL ht hM hg (fun s hs => hb s hs.2)

end PDELibNextR10.HighHalfLine
