import PDELibNextR8.Bubble.WeightedSource

/-!
# The actual whole-bubble coefficient in the physical weighted source norm

Original private PDELib R18 proofs by OpenAI Codex /nonlinear_r18.
The source weight and whole bubble are the attributed R7 construction; the
exponential remainder is the attributed R7 nonlinear analysis. These proofs
compute the coefficient itself and its uniform bound, with no supplied inverse
or nonlinear estimate. Preserve inherited authorship and private research use.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR18.NonlinearCoefficient
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR7.Nonlinear.Exponential

/-- The potential of the actual local linearized whole-bubble equation. -/
def potential (δ : ℝ) (ξ x : ℂ) : ℝ := Real.exp (wholeBubble (δ^2) ξ x)

theorem potential_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (potential δ ξ) :=
  Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)

theorem potential_pos (δ : ℝ) (ξ x : ℂ) : 0<potential δ ξ x := Real.exp_pos _

/-- The normalized coefficient is bounded by 8, independent of center and scale. -/
theorem weighted_potential_bound {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    |sourceWeight (δ^2) ξ x*potential δ ξ x|≤8 := by
  have ha := sq_pos_of_pos hδ
  rw [abs_of_pos (mul_pos (weight_positive ha ξ x) (potential_pos δ ξ x))]
  unfold potential
  rw [wholeBubble_density ha,weighted_density ha]
  have hp : 0<Real.sqrt (δ^2+sqDist ξ x) := by
    apply Real.sqrt_pos.mpr
    unfold sqDist
    positivity
  apply (div_le_iff₀ hp).2
  have H : Real.sqrt (δ^2)≤Real.sqrt (δ^2+sqDist ξ x) :=
    Real.sqrt_le_sqrt (by unfold sqDist; nlinarith [sq_nonneg ‖x-ξ‖])
  linarith

/-- A true bounded source coordinate, not an abstract coefficient bound. -/
def coefficient (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : Space D :=
  encode D (δ^2) ξ (fun x => potential δ ξ x)
    ((potential_continuous hδ ξ).comp continuous_subtype_val) 8
    (fun x => weighted_potential_bound hδ ξ x)

@[simp] theorem coefficient_apply (D : Domain) {δ : ℝ} (hδ : 0<δ)
    (ξ : ℂ) (x : D.region) :
    coefficient D hδ ξ x=sourceWeight (δ^2) ξ x*potential δ ξ x := rfl

theorem coefficient_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    ‖coefficient D hδ ξ‖≤8 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ)≤8)).2
  intro x
  exact weighted_potential_bound hδ ξ x

theorem coefficient_decode (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    decode D (δ^2) ξ (coefficient D hδ ξ)=fun x : D.region => potential δ ξ x :=
  decode_encode D (sq_pos_of_pos hδ) ξ _ _ _ _

/-- A signed nonlinear correction source for the operator Δ + V. -/
def nonlinear (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (v : Space D) (hv : ‖v‖≤1) : Space D :=
  nonlinearMap (-coefficient D hδ ξ) v hv

@[simp] theorem nonlinear_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (v : Space D) (hv : ‖v‖≤1) (x : D.region) :
    nonlinear D hδ ξ v hv x=
      -(sourceWeight (δ^2) ξ x*potential δ ξ x*remainder (v x)) := by
  simp [nonlinear,coefficient_apply]

@[simp] theorem nonlinear_zero (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hzero : ‖(0 : Space D)‖≤1) : nonlinear D hδ ξ 0 hzero=0 := by
  ext x
  simp [nonlinear_apply]

theorem nonlinear_decode (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (v : Space D) (hv : ‖v‖≤1) (x : D.region) :
    decode D (δ^2) ξ (nonlinear D hδ ξ v hv) x=
      -potential δ ξ x*(Real.exp (v x)-1-v x) := by
  unfold decode
  rw [nonlinear_apply]
  unfold remainder
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

theorem nonlinear_quadratic (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (v : Space D) (hv : ‖v‖≤1) :
    ‖nonlinear D hδ ξ v hv‖≤8*Real.exp 1*‖v‖^2 := by
  have H := nonlinearMap_quadratic (-coefficient D hδ ξ) v hv
  rw [norm_neg] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coefficient_norm D hδ ξ) (Real.exp_pos 1).le)
    (sq_nonneg _))

theorem nonlinear_difference (D : Domain) {δ θ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hθ : 0≤θ) (hθ1 : θ≤1) (v w : Space D) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖nonlinear D hδ ξ v (hv.trans hθ1)-nonlinear D hδ ξ w (hw.trans hθ1)‖≤
      (8*Real.exp 1*θ)*‖v-w‖ := by
  have H := nonlinearMap_difference hθ hθ1 (-coefficient D hδ ξ) v w hv hw
  rw [norm_neg] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coefficient_norm D hδ ξ) (Real.exp_pos 1).le) hθ)
    (norm_nonneg _))

end PDELibNextR18.NonlinearCoefficient
