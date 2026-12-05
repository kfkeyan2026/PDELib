import PDELibNextR19.Bubble.ClassicalFourierCalculus

/-!
# Actual angular coefficient bounds and outer traces

Original private PDELib R19 proofs by OpenAI Codex, 2026. The actual coefficients
are normalized angular integrals from ClassicalFourierCalculus. A physical
closed-disk bound and physical outer-sphere trace imply the corresponding modal
properties; neither coefficient boundedness nor its trace is assumed. Reuses
the R8 circle geometry and mathlib integration with their original authorship
and acknowledgments. Private research use; no external publication.
-/

noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR19.ClassicalFourierBounds
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR19.ClassicalFourier
open PDELibNextR13.PolarDifferential

theorem trig_abs_le_one (b : Bool) (n : ℕ) (θ : ℝ) : |trig b n θ|≤1 := by
  cases b
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- The normalization `1/π` gives the explicit factor two. -/
theorem average_bound {Φ : ℝ×ℝ → ℝ} {k : ℝ → ℝ} {M t : ℝ}
    (hM : 0≤M) (hk : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hb : ∀θ∈Icc (0:ℝ) (2*Real.pi), |Φ (t,θ)|≤M) :
    |average Φ k t|≤2*M := by
  have hp : 0<2*Real.pi := by positivity
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 2*Real.pi) (C := M)
    (f := fun θ => Φ (t,θ)*k θ) (fun θ hθ => by
      have hi' : θ∈Ioc (0:ℝ) (2*Real.pi) := by
        simpa only [uIoc_of_le hp.le] using hθ
      have hi : θ∈Icc (0:ℝ) (2*Real.pi) := ⟨hi'.1.le,hi'.2⟩
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hb θ hi) (hk θ hi) (abs_nonneg _) hM).trans_eq (mul_one _))
  simp only [Real.norm_eq_abs,sub_zero,abs_of_pos hp] at H
  unfold ClassicalFourierCalculus.average
  rw [abs_mul,abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have H' := mul_le_mul_of_nonneg_left H (one_div_nonneg.mpr Real.pi_pos.le)
  apply H'.trans_eq
  field_simp

/-- Every inward logarithmic circle lies in the actual outer closed disk. -/
theorem point_mem_closedBall {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (θ : ℝ)
    (ht : t≤T) : point δ ξ t θ∈Metric.closedBall ξ (δ*Real.exp T) := by
  rw [Metric.mem_closedBall,dist_eq_norm,point_eq_circlePoint,
    PDELibNextR8.FourierSource.circle_distance hδ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hδ.le

/-- The terminal logarithmic circle is the actual boundary sphere. -/
theorem point_mem_sphere {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T θ : ℝ) :
    point δ ξ T θ∈Metric.sphere ξ (δ*Real.exp T) := by
  rw [Metric.mem_sphere,dist_eq_norm,point_eq_circlePoint,
    PDELibNextR8.FourierSource.circle_distance hδ]

/-- Physical closed-disk boundedness gives a uniform bound on every actual
cosine/sine coefficient, including the constant coefficient. -/
theorem coefficient_bound {δ T t M : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hb : ∀x∈Metric.closedBall ξ (δ*Real.exp T), |u x|≤M)
    (b : Bool) (n : ℕ) (ht : t≤T) : |coefficient δ ξ u b n t|≤2*M := by
  have hM : 0≤M := (abs_nonneg (u ξ)).trans (hb ξ (by
    rw [Metric.mem_closedBall,dist_self]
    positivity))
  apply average_bound hM (fun θ _ => trig_abs_le_one b n θ)
  intro θ _
  exact hb _ (point_mem_closedBall hδ ξ θ ht)

/-- A genuine zero Dirichlet trace on the physical outer circle makes every
actual terminal Fourier coefficient zero. -/
theorem coefficient_trace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (htrace : ∀x∈Metric.sphere ξ (δ*Real.exp T), u x=0)
    (b : Bool) (n : ℕ) : coefficient δ ξ u b n T=0 := by
  unfold coefficient ClassicalFourierCalculus.average pullback
  have H : (fun θ : ℝ => u (point δ ξ T θ)*trig b n θ) = fun _ => 0 := by
    funext θ
    rw [htrace _ (point_mem_sphere hδ ξ T θ),zero_mul]
  rw [H]
  simp

/-- Continuity on the physical compact disk supplies an actual uniform bound;
no a priori bound needs to be assumed in a classical kernel theorem. -/
theorem exists_closedBall_bound (ξ : ℂ) (R : ℝ) {u : ℂ → ℝ}
    (hu : Continuous u) : ∃M : ℝ, ∀x∈Metric.closedBall ξ R, |u x|≤M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hu.continuousOn
  exact ⟨M,fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx⟩

end PDELibNextR19.ClassicalFourierBounds
