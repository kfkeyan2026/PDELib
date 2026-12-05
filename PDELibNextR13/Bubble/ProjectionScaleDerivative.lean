import PDELibNextR13.Bubble.ProjectionScale

/-!
# Scale derivative of the actual zero-trace projected bubble

Original private PDELib R13 proofs, 2026. The Perron correction is identified
with the inherited regular-plus-error projection, and its derivative is the
actual harmonic extension of 2/(a+|x-ξ|²). Boundary separation gives a derivative
bound independent of a>0. These are parameter derivatives, not a nonlinear
solution branch or a complete Robin Hessian. All inherited attributions remain.
-/
noncomputable section
open Set Real Filter Topology InnerProductSpace
namespace PDELibNextR13.ProjectionScaleDerivative
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift
open PDELibNextR13.ProjectionScale
open PDELib.Elliptic.DomainPerron

theorem data_split {a d : ℝ} {ξ z : ℂ} (ha : 0≤a) (hd : 0<d)
    (hsep : d≤‖z-ξ‖) : data a ξ z = regularData ξ z+defectData a ξ z := by
  have hr : 0<sqDist ξ z := sq_pos_of_pos (hd.trans_le hsep)
  have he : a+sqDist ξ z=sqDist ξ z*(1+a/sqDist ξ z) := by field_simp; ring
  unfold data regularData defectData
  rw [he,Real.log_mul hr.ne' (by positivity : 1+a/sqDist ξ z≠0)]
  ring

theorem correction_split {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ∀ z ∈ closure D.region,
      correction D a ξ z=regularLift D ξ z+error D a ξ z := by
  have hR := lift_spec D (regularData_continuous hd hsep)
  have hE := lift_spec D (defectData_continuous hd ha.le hsep)
  have he := envelope_eq D.isOpen D.compact (hR.1.add hE.1)
    (g := data a ξ) (fun z hz => by
      simp only [Pi.add_apply,hR.2 hz,hE.2 hz]
      exact (data_split ha.le hd (hsep z hz)).symm)
  exact he

/-- The differentiated object is exactly the inherited general-domain
Dirichlet projection, rather than a new surrogate bubble. -/
theorem projected_eq {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) {z : ℂ}
    (hz : z∈closure D.region) :
    projected D a ξ z=core a ξ z+correction D a ξ z := by
  rw [correction_split ha hd hsep z hz]
  simp only [projected]
  ring

theorem correction_hasDerivAt {D : Domain} {a : ℝ} (ha : 0<a)
    (ξ : ℂ) {z : ℂ} (hz : z∈closure D.region) :
    HasDerivAt (fun b => correction D b ξ z) (derivative D a ξ z) a := by
  have H := (ContinuousMap.evalCLM ℝ (⟨z,hz⟩ : closure D.region)).hasFDerivAt.comp_hasDerivAt a
    (family_hasDerivAt D ξ ha)
  change HasDerivAt (fun b => family D ξ b ⟨z,hz⟩) (derivativeFunction D ξ ha ⟨z,hz⟩) a at H
  rw [derivativeFunction_apply] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with b hb
  exact (family_apply D ξ hb ⟨z,hz⟩).symm

theorem core_hasDerivAt {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    HasDerivAt (fun b => core b ξ z) (-ProjectionScale.slope a ξ z) a := by
  convert (((hasDerivAt_id a).add_const (sqDist ξ z)).log
    (denominator_pos ha ξ z).ne').const_mul (-2) using 1
  · rfl
  · simp [ProjectionScale.slope]
    ring

/-- Exact squared-scale derivative of the actual zero-Dirichlet projection. -/
theorem projected_hasDerivAt {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hz : z∈closure D.region) :
    HasDerivAt (fun b => projected D b ξ z)
      (-ProjectionScale.slope a ξ z+derivative D a ξ z) a := by
  apply ((core_hasDerivAt ha ξ z).add (correction_hasDerivAt ha ξ hz)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with b hb
  exact projected_eq hb hd hsep hz

/-- The parameter derivative itself has exactly zero boundary trace. -/
theorem projected_derivative_trace {D : Domain} {a : ℝ} (ha : 0<a)
    (ξ : ℂ) {z : ℂ} (hz : z∈frontier D.region) :
    -ProjectionScale.slope a ξ z+derivative D a ξ z=0 := by
  have H := (lift_spec D (slope_continuous ha ξ).continuousOn).2 hz
  change derivative D a ξ z=ProjectionScale.slope a ξ z at H
  rw [H]
  ring

theorem slope_bounds {a d : ℝ} {ξ z : ℂ} (ha : 0≤a) (hd : 0<d)
    (hsep : d≤‖z-ξ‖) : 0≤ProjectionScale.slope a ξ z ∧ ProjectionScale.slope a ξ z≤2/d^2 := by
  have hr : d^2≤sqDist ξ z := (sq_le_sq₀ hd.le (norm_nonneg _)).mpr hsep
  have hp : 0<d^2 := sq_pos_of_pos hd
  unfold ProjectionScale.slope
  constructor
  · exact div_nonneg (by norm_num) (by linarith)
  · apply div_le_div_of_nonneg_left (by norm_num) hp
    linarith

/-- Scale-independent derivative estimate on the WHOLE closed domain. -/
theorem derivative_bounds {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ∀ z ∈ closure D.region, 0≤derivative D a ξ z ∧ derivative D a ξ z≤2/d^2 :=
  lift_bounds D (slope_continuous ha ξ).continuousOn
    (fun z hz => slope_bounds ha.le hd (hsep z hz))

/-- The derivative is a genuine harmonic function with the prescribed rational trace. -/
theorem derivative_harmonic (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ) :
    HarmonicContOnCl (derivative D a ξ) D.region :=
  (lift_spec D (slope_continuous ha ξ).continuousOn).1

/-- Physical radius derivative, with the factor from a=δ² retained. -/
theorem projected_radius_hasDerivAt {D : Domain} {δ d : ℝ} {ξ z : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hz : z∈closure D.region) :
    HasDerivAt (fun s => projected D (s^2) ξ z)
      ((-ProjectionScale.slope (δ^2) ξ z+derivative D (δ^2) ξ z)*(2*δ)) δ := by
  simpa [Function.comp_def,Pi.pow_apply] using (projected_hasDerivAt (sq_pos_of_pos hδ) hd hsep hz).comp δ
    ((hasDerivAt_id δ).pow 2)

end PDELibNextR13.ProjectionScaleDerivative
