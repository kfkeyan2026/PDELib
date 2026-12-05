import PDELibNextR11.Bubble.PhysicalTranslations
import PDELibNextR11.Bubble.TranslationDomain
import PDELibNextR10.Bubble.HighHalfCartesian

/-!
# Continuous physical realization of the actual translation channels

Private PDELib R16 proofs by OpenAI Codex. The physical fields are the already
constructed R11 dipoles, now proved continuous through their genuine zero center
limit and retaining their exact circular trace. This is local channel analysis,
not a complete noncircular-domain inverse. Inherited provenance is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.TranslationCartesian
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.OrthogonalInverse (projected)
open PDELibNextR11 TranslationDomain TranslationPhysical

/-- The cosine or sine Cartesian direction factor, without a branch of arg. -/
def coordinate (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

theorem coordinate_continuous (b : Bool) : Continuous (coordinate b) := by
  cases b
  · exact Complex.continuous_im
  · exact Complex.continuous_re

theorem coordinate_abs_bound (b : Bool) (z : ℂ) : |coordinate b z|≤‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem direction_bound (b : Bool) (z : ℂ) : |coordinate b z/‖z‖|≤1 := by
  rw [abs_div,abs_of_nonneg (norm_nonneg z)]
  exact div_le_one_of_le₀ (coordinate_abs_bound b z) (norm_nonneg z)

/-- The actual dipole in one Cartesian direction. -/
def component (b : Bool) (δ : ℝ) (ξ : ℂ) (v : ℝ → ℝ) (x : ℂ) : ℝ :=
  v (Real.log (‖x-ξ‖/δ))*(coordinate b (x-ξ)/‖x-ξ‖)

@[simp] theorem component_center (b : Bool) (δ : ℝ) (ξ : ℂ) (v : ℝ → ℝ) :
    component b δ ξ v ξ=0 := by simp [component,coordinate]

theorem component_eq_dipole (b : Bool) (δ : ℝ) (ξ : ℂ) (v : ℝ → ℝ) (x : ℂ) :
    component b δ ξ v x=PDELibNextR11.PhysicalTranslations.dipole δ v
      (if b then 1 else Complex.I) (x-ξ) := by
  cases b <;> simp [component,coordinate,PDELibNextR11.PhysicalTranslations.dipole,
    PDELibNextR10.PhysicalOrthogonality.logRadius]

theorem component_bound (b : Bool) (δ : ℝ) (ξ : ℂ) (v : ℝ → ℝ) (x : ℂ) :
    |component b δ ξ v x|≤|v (Real.log (‖x-ξ‖/δ))| := by
  rw [component,abs_mul]
  exact (mul_le_mul_of_nonneg_left (direction_bound b (x-ξ)) (abs_nonneg _)).trans_eq (mul_one _)

/-- A genuine radial zero limit suffices for the full Cartesian center. -/
theorem component_continuousAt_center (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v : ℝ → ℝ} (hv : Tendsto v atBot (𝓝 0)) :
    ContinuousAt (component b δ ξ v) ξ := by
  rw [continuousAt_iff_punctured_nhds,component_center]
  have H := (hv.comp (PDELibNextR10.HighHalfCartesian.log_radius_limit hδ ξ)).norm
  apply squeeze_zero_norm' _ H
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using component_bound b δ ξ v x

theorem component_continuousAt_off_center (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v : ℝ → ℝ} (hv : Continuous v) {x : ℂ} (hx : x≠ξ) :
    ContinuousAt (component b δ ξ v) x := by
  have hn : ‖x-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hl : ContinuousAt (fun y : ℂ => Real.log (‖y-ξ‖/δ)) x :=
    (by fun_prop : ContinuousAt (fun y : ℂ => ‖y-ξ‖/δ) x).log (div_ne_zero hn hδ.ne')
  have hd : ContinuousAt (fun y : ℂ => coordinate b (y-ξ)/‖y-ξ‖) x :=
    ((coordinate_continuous b).continuousAt.comp (by fun_prop)).div (by fun_prop) hn
  exact (hv.continuousAt.comp hl).mul hd

theorem component_continuous (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v : ℝ → ℝ} (hv : Continuous v) (hv0 : Tendsto v atBot (𝓝 0)) :
    Continuous (component b δ ξ v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=ξ
  · subst x;exact component_continuousAt_center b hδ ξ hv0
  · exact component_continuousAt_off_center b hδ ξ hv hx

/-- The same already constructed two-direction translation field. -/
def field (δ : ℝ) (ξ : ℂ) (v₀ v₁ : ℝ → ℝ) : ℂ → ℝ :=
  fun x => component true δ ξ v₀ x+component false δ ξ v₁ x

theorem field_eq_existing (δ : ℝ) (ξ : ℂ) (v₀ v₁ : ℝ → ℝ) (x : ℂ) :
    field δ ξ v₀ v₁ x=PDELibNextR11.PhysicalTranslations.field δ v₀ v₁ (x-ξ) := by
  simp only [field,component_eq_dipole,PDELibNextR11.PhysicalTranslations.field]
  rfl

@[simp] theorem field_center (δ : ℝ) (ξ : ℂ) (v₀ v₁ : ℝ → ℝ) :
    field δ ξ v₀ v₁ ξ=0 := by simp [field]

theorem field_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {v₀ v₁ : ℝ → ℝ}
    (h₀ : Continuous v₀) (h₁ : Continuous v₁)
    (hz₀ : Tendsto v₀ atBot (𝓝 0)) (hz₁ : Tendsto v₁ atBot (𝓝 0)) :
    Continuous (field δ ξ v₀ v₁) :=
  (component_continuous true hδ ξ h₀ hz₀).add (component_continuous false hδ ξ h₁ hz₁)

/-- The exact field of the actual original-domain translation inverse. -/
def physicalField (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) : ℂ → ℝ :=
  field δ ξ (solution D hδ ξ S hball T Real.cos) (solution D hδ ξ S hball T Real.sin)

theorem physical_continuous (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) : Continuous (physicalField D hδ ξ S hball T) :=
  field_continuous hδ ξ
    (PDELibNextR9.OrthogonalInverse.projected_continuous T (data_continuous D hδ ξ S hball Real.continuous_cos))
    (PDELibNextR9.OrthogonalInverse.projected_continuous T (data_continuous D hδ ξ S hball Real.continuous_sin))
    (solution_inner_limit D hδ ξ S hball hr Real.continuous_cos (fun θ _ => Real.abs_cos_le_one θ))
    (solution_inner_limit D hδ ξ S hball hr Real.continuous_sin (fun θ _ => Real.abs_sin_le_one θ))

/-- The uniform physical-profile estimate applies on the entire closed disk. -/
theorem physical_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) {x : ℂ}
    (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    |physicalField D hδ ξ S hball T x|≤(4*physicalConstant)*‖S‖ := by
  by_cases he : x=ξ
  · subst x
    simp only [physicalField,field_center,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) physicalConstant_pos.le) (norm_nonneg S)
  · have hp : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hδ
    have H : ‖x-ξ‖≤δ*Real.exp T := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have ht : Real.log (‖x-ξ‖/δ)≤T :=
      (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using H))
    have A := (component_bound true δ ξ (solution D hδ ξ S hball T Real.cos) x).trans
      (solution_bound D hδ ξ S hball hr hT ht Real.continuous_cos (fun θ _ => Real.abs_cos_le_one θ))
    have B := (component_bound false δ ξ (solution D hδ ξ S hball T Real.sin) x).trans
      (solution_bound D hδ ξ S hball hr hT ht Real.continuous_sin (fun θ _ => Real.abs_sin_le_one θ))
    exact (abs_add_le _ _).trans ((add_le_add A B).trans_eq (by ring))

theorem physical_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    {x : ℂ} (hx : ‖x-ξ‖=δ*Real.exp T) : physicalField D hδ ξ S hball T x=0 := by
  simp only [physicalField,field,component,hx,mul_div_cancel_left₀ (Real.exp T) hδ.ne',
    Real.log_exp,solution_trace,zero_mul,add_zero]

end PDELibNextR16.TranslationCartesian
