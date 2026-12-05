import PDELibNextR14.Bubble.PhysicalSourceCenter

/-!+# Exact low/high reconstruction of the actual physical source

Original private PDELib R16 proofs by OpenAI Codex. The circle coefficients
are the inherited actual integrals. First harmonics have a proved continuous
zero center, and reconstruction agrees with the original physical source
almost everywhere; no arbitrary extension linearity is assumed.
Inherited authors and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.FullSource
open PDELibNextR14 PhysicalSourceCenter PhysicalWeakGeometry
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource

def trig (b : Bool) : ℝ → ℝ := if b then Real.cos else Real.sin
def direction (b : Bool) (ξ x : ℂ) : ℝ :=
  (if b then (x-ξ).re else (x-ξ).im)/‖x-ξ‖
def firstSource (b : Bool) (ξ : ℂ) (F : ℂ → ℝ) (x : ℂ) : ℝ :=
  radiusCoefficient ξ F (trig b) ‖x-ξ‖*direction b ξ x

theorem trig_continuous (b : Bool) : Continuous (trig b) := by
  cases b <;> simp only [trig,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem direction_bound (b : Bool) (ξ x : ℂ) : |direction b ξ x|≤1 := by
  unfold direction
  rw [abs_div,abs_of_nonneg (norm_nonneg _)]
  apply div_le_one_of_le₀ _ (norm_nonneg _)
  cases b
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

@[simp] theorem firstSource_center (b : Bool) (ξ : ℂ) (F : ℂ → ℝ) :
    firstSource b ξ F ξ=0 := by simp [firstSource,direction]

theorem coefficient_zero (b : Bool) (ξ : ℂ) (F : ℂ → ℝ) :
    radiusCoefficient ξ F (trig b) 0=0 := by
  cases b
  · exact radiusCoefficient_zero_sin ξ F
  · exact radiusCoefficient_zero_cos ξ F

theorem firstSource_continuous (b : Bool) (ξ : ℂ) (F : C(ℂ,ℝ)) :
    Continuous (firstSource b ξ F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=ξ
  · subst x
    have hR : Tendsto (fun x : ℂ => ‖x-ξ‖) (𝓝 ξ) (𝓝 0) := by
      simpa using (by fun_prop : Continuous (fun x : ℂ => ‖x-ξ‖)).continuousAt (x:=ξ) |>.tendsto
    have hc : Tendsto (fun x : ℂ => radiusCoefficient ξ F (trig b) ‖x-ξ‖)
        (𝓝 ξ) (𝓝 0) := by
      simpa only [Function.comp_def,coefficient_zero] using
        ((radiusCoefficient_continuous ξ F.continuous (trig_continuous b)).continuousAt.tendsto.comp hR)
    rw [ContinuousAt,firstSource_center]
    apply squeeze_zero_norm' _ hc.norm
    exact Filter.Eventually.of_forall fun x => by
      rw [firstSource,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (direction_bound b ξ x)
  · have hn : ‖x-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    have hc := (radiusCoefficient_continuous ξ F.continuous (trig_continuous b)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun x : ℂ => ‖x-ξ‖) x)
    apply hc.mul
    unfold direction
    exact (by cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop : ContinuousAt (fun y : ℂ => if b then (y-ξ).re else (y-ξ).im) x).div
      (by fun_prop : ContinuousAt (fun y : ℂ => ‖y-ξ‖) x) hn

/-- Agreement of actual circle coefficients, including radius zero. -/
theorem physical_coefficient_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T))
    (k : ℝ → ℝ) :
    radiusCoefficient ξ (physicalData D (δ^2) ξ S) k ‖x-ξ‖=
      radiusCoefficient ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k ‖x-ξ‖ := by
  have hxr : ‖x-ξ‖≤r :=
    (show ‖x-ξ‖≤δ*Real.exp T by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx).trans hr
  unfold radiusCoefficient
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hp : ξ+(‖x-ξ‖:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)∈Metric.closedBall ξ r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul]
    simpa using hxr
  dsimp only
  rw [physicalData_inside D (δ^2) ξ S (hball hp),
    extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,hp⟩]

theorem physical_first_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T))
    (b : Bool) : firstSource b ξ (physicalData D (δ^2) ξ S) x=
      firstSource b ξ (extension D (sq_pos_of_pos hδ) ξ S hball) x := by
  unfold firstSource
  rw [physical_coefficient_eq D hδ ξ S hball hr hx]

theorem physical_first_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (b : Bool) :
    ContinuousOn (firstSource b ξ (physicalData D (δ^2) ξ S))
      (Metric.closedBall ξ (δ*Real.exp T)) := by
  apply (firstSource_continuous b ξ (extension D (sq_pos_of_pos hδ) ξ S hball)).continuousOn.congr
  intro x hx
  exact physical_first_eq D hδ ξ S hball hr hx b

/-- The actual mean, first harmonics and high source reconstruct F off center. -/
theorem reconstruct_off_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ)
    {x : ℂ} (hx : x≠ξ) :
    radiusCoefficient ξ F (fun _ => 1) ‖x-ξ‖/2+
      firstSource true ξ F x+firstSource false ξ F x+cartesianSource δ ξ F x=F x := by
  rw [cartesianSource_eq hδ ξ F hx]
  simp only [firstSource,trig,direction,Bool.false_eq_true,↓reduceIte]
  ring

theorem reconstruct_ae {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ) :
    (fun x => radiusCoefficient ξ F (fun _ => 1) ‖x-ξ‖/2+
      firstSource true ξ F x+firstSource false ξ F x+cartesianSource δ ξ F x)=ᵐ[volume] F := by
  filter_upwards [volume.ae_ne ξ] with x hx
  exact reconstruct_off_center hδ ξ F hx

theorem direction_pullback (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    direction b ξ (PDELibNextR13.PolarDifferential.point δ ξ t θ)=
      PDELibNextR11.HighWeakTensor.angular b 1 θ := by
  have hr : δ*Real.exp t≠0 := mul_ne_zero hδ.ne' (Real.exp_ne_zero _)
  unfold direction
  rw [point_distance hδ ξ t θ]
  cases b
  · rw [ite_eq_right Bool.false_ne_true,point_im]
    simp [PDELibNextR11.HighWeakTensor.angular,hr]
  · rw [ite_eq_left rfl,point_re]
    simp [PDELibNextR11.HighWeakTensor.angular,hr]

theorem firstSource_pullback (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (F : ℂ → ℝ) (t θ : ℝ) :
    (δ*Real.exp t)^2*firstSource b ξ F (PDELibNextR13.PolarDifferential.point δ ξ t θ)=
      angularSource δ ξ F (trig b) t*PDELibNextR11.HighWeakTensor.angular b 1 θ := by
  rw [firstSource,point_distance hδ ξ t θ,direction_pullback b hδ ξ t θ,
    angularSource_radius]
  ring

end PDELibNextR16.FullSource
