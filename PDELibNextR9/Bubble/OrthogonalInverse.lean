import PDELibNextR9.Bubble.OrthogonalKernel

/-!
# A genuine solution-orthogonal augmented translation inverse

Original private PDELib proofs, 2026. The Green inverses and their original
provenance are inherited from R7/R8. For the explicit two-dimensional n=1
log-radius channel and outer endpoint T≥1, this constructs a solution of the
augmented differential equation with compact cutoff multiplier, zero outer
trace, regular inner limit, and an actual zero moment of the solution. The
multiplier denominator is proved negative in OrthogonalKernel. This does not
claim a general-domain inverse or a parameter-uniform operator norm.
-/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace PDELibNextR9.OrthogonalInverse
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen (w dw h dh green slope)
open PDELibNextR7.TranslationCutoff (source source_continuous)
open PDELibNextR9.OrthogonalKernel

/-- The response coefficient is defined from the moment of the actual solution. -/
def coefficient (T : ℝ) (g : ℝ → ℝ) :=
  pairing (PDELibNextR8.TranslationHalfLine.inverse T g)/responseGram T

/-- Augmented inverse: remove the actual response to χw, rather than χw itself. -/
def projected (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  PDELibNextR8.TranslationHalfLine.inverse T g t-coefficient T g*response T t

def projectedSlope (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  slope T g t + dh t*PDELibNextR8.TranslationHalfLine.total T (w*g)
    - dw t*PDELibNextR8.TranslationHalfLine.total T (h*g)
    - (PDELibNextR8.TranslationHalfLine.center T g T/w T)*dw t
    - coefficient T g*(slope (-1) source t-(green (-1) source T/w T)*dw t)

theorem projected_deriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (projected T g) (projectedSlope T g t) t :=
  (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hg).sub
    ((PDELibNextR7.TranslationGreen.inverse_deriv (-1) T t source_continuous).const_mul _)

theorem projected_second_deriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (projectedSlope T g)
      ((1-2*p t)*projected T g t+g t-coefficient T g*source t) t := by
  convert (PDELibNextR8.TranslationHalfLine.inverse_second_deriv T t hg).sub
    ((PDELibNextR7.TranslationGreen.inverse_second_deriv (-1) T t source_continuous).const_mul
      (coefficient T g)) using 1
  · rfl
  · unfold projected response
    ring

/-- The actual differential equation, with a derived compact multiplier. -/
theorem right_inverse (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (projected T g)) t+(2*p t-1)*projected T g t=
      g t-coefficient T g*source t := by
  rw [show deriv (projected T g)=projectedSlope T g from
    funext fun s => (projected_deriv T s hg).deriv,
    (projected_second_deriv T t hg).deriv]
  ring

theorem projected_continuous (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (projected T g) :=
  continuous_iff_continuousAt.mpr fun t => (projected_deriv T t hg).continuousAt

theorem pairing_sub {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (c : ℝ) :
    pairing (fun t => u t-c*v t)=pairing u-c*pairing v := by
  unfold pairing prim
  have I : IntervalIntegrable (fun t => c*(source t*v t)) volume (-1) 1 :=
    (continuous_const.mul (source_continuous.mul hv)).intervalIntegrable _ _
  have J : IntervalIntegrable (fun t => source t*u t) volume (-1) 1 :=
    (source_continuous.mul hu).intervalIntegrable _ _
  calc
    _ = ∫ t in (-1:ℝ)..1, (source t*u t-c*(source t*v t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Pi.mul_apply]
      ring
    _ = (∫ t in (-1:ℝ)..1, source t*u t)-(∫ t in (-1:ℝ)..1, c*(source t*v t)) :=
      intervalIntegral.integral_sub J I
    _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl

/-- This is a moment of the resulting solution, not of the forcing. -/
theorem solution_orthogonal {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    pairing (projected T g)=0 := by
  have C : Continuous (PDELibNextR8.TranslationHalfLine.inverse T g) :=
    continuous_iff_continuousAt.mpr fun t =>
      (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hg).continuousAt
  change pairing (fun t => PDELibNextR8.TranslationHalfLine.inverse T g t-
    coefficient T g*response T t)=0
  rw [pairing_sub C (response_continuous T)]
  change pairing (PDELibNextR8.TranslationHalfLine.inverse T g)-
    (pairing (PDELibNextR8.TranslationHalfLine.inverse T g)/responseGram T)*responseGram T=0
  field_simp [(responseGram_neg hT).ne]
  ring

/-- The solution constraint determines the compact-response multiplier uniquely. -/
theorem multiplier_unique {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    {c : ℝ} (hz : pairing (fun t => PDELibNextR8.TranslationHalfLine.inverse T g t-
      c*response T t)=0) : c=coefficient T g := by
  have C : Continuous (PDELibNextR8.TranslationHalfLine.inverse T g) :=
    continuous_iff_continuousAt.mpr fun t =>
      (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hg).continuousAt
  rw [pairing_sub C (response_continuous T)] at hz
  apply (eq_div_iff (responseGram_neg hT).ne).mpr
  change c*pairing (response T)=pairing (PDELibNextR8.TranslationHalfLine.inverse T g)
  linarith

theorem trace (T : ℝ) (g : ℝ → ℝ) : projected T g T=0 := by
  simp [projected,response,PDELibNextR8.TranslationHalfLine.trace,
    PDELibNextR7.TranslationGreen.trace]

/-- The fixed correction response has the regular inner limit. -/
theorem response_tendsto_zero (T : ℝ) : Tendsto (response T) atBot (𝓝 0) := by
  have H : Tendsto (fun t => -(green (-1) source T/w T)*w t) atBot (𝓝 0) := by
    simpa using PDELibNextR8.TranslationHalfLine.w_tendsto_zero.const_mul
      (-(green (-1) source T/w T))
  apply H.congr'
  filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht
  symm
  apply PDELibNextR7.TranslationGreen.inverse_inner T ht
  intro s hs
  exact PDELibNextR7.TranslationCutoff.source_zero (by linarith [neg_le_abs s])

/-- Full admissible weighted halfline forcing, with no source-moment premise. -/
theorem projected_tendsto_zero {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (PDELibNextR8.TranslationHalfLine.sourceWeight g) (Iic T)) :
    Tendsto (projected T g) atBot (𝓝 0) := by
  change Tendsto (fun t => PDELibNextR8.TranslationHalfLine.inverse T g t-
    coefficient T g*response T t) atBot (𝓝 0)
  simpa only [mul_zero,sub_zero] using
    (PDELibNextR8.TranslationHalfLine.inverse_tendsto_zero hg hi).sub
      ((response_tendsto_zero T).const_mul (coefficient T g))

/-- Nonzero forcing outside the cutoff cannot produce an identically zero
corrected solution. This gives a direct nonvacuity test for real sources. -/
theorem projected_nonzero (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (hq : source t=0) (hgt : g t≠0) : projected T g≠fun _ => 0 := by
  intro H
  have E := right_inverse T t hg
  have D : deriv (fun _ : ℝ => (0:ℝ))=fun _ => 0 := funext fun t => deriv_const t 0
  rw [H,D,D] at E
  simp only [mul_zero,add_zero,hq,sub_zero] at E
  exact hgt E.symm

/-- End-to-end augmented single-channel inverse: actual ODE, both boundary
conditions, and solution-space orthogonality. Every displayed condition is
proved from continuity and weighted integrability of the source. -/
theorem augmented_solution {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (PDELibNextR8.TranslationHalfLine.sourceWeight g) (Iic T)) :
    (∀t, deriv (deriv (projected T g)) t+(2*p t-1)*projected T g t=
      g t-coefficient T g*source t) ∧
    projected T g T=0 ∧ Tendsto (projected T g) atBot (𝓝 0) ∧
    pairing (projected T g)=0 :=
  ⟨fun t => right_inverse T t hg,trace T g,projected_tendsto_zero hg hi,
    solution_orthogonal hT hg⟩

end PDELibNextR9.OrthogonalInverse
