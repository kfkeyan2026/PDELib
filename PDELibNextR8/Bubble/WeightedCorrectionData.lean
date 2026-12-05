import PDELibNextR8.Bubble.WeightedSource

/-!
# Nonlinear data in exactly the physical residual space

Original private PDELib proofs, 2026. Reuses the attributed R7 projected bubble,
exponential remainder, and Banach contraction theorem. The actual linearization
coefficient is normalized by the same physical source weight as the residual.
Its norm stays bounded as the bubble shrinks. This supplies compatible data for
a future general-domain inverse; the inverse itself remains an explicit input.
-/
noncomputable section
open Set Metric Real BoundedContinuousFunction
namespace PDELibNextR8.WeightedCorrectionData
open PDELibNextR7.MovingProjection PDELibNextR8.WeightedSource
open PDELibNextR7.Nonlinear.Exponential

/-- The actual zeroth-order coefficient in the Gelfand linearization. -/
def coefficient (D : Domain) (a : ℝ) (ξ z : ℂ) : ℝ :=
  matchingLoad D a ξ*Real.exp (projected D a ξ z)

theorem coefficient_density {D : Domain} {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    coefficient D a ξ z=(8*a/(a+sqDist ξ z)^2)*
      Real.exp (regularLift D ξ z-regularLift D ξ ξ+error D a ξ z) := by
  unfold coefficient matchingLoad
  rw [projected_density ha]
  rw [show regularLift D ξ z-regularLift D ξ ξ+error D a ξ z=
    -regularLift D ξ ξ+(regularLift D ξ z+error D a ξ z) by ring]
  simp only [Real.exp_add]
  ring

theorem coefficient_continuous {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    Continuous (fun z : D.region => coefficient D a ξ z) := by
  have hH : Continuous (fun z : D.region => regularLift D ξ z) :=
    ((regularLift_harmonic hd hsep).2.mono subset_closure).domRestrict
  have hE : Continuous (fun z : D.region => error D a ξ z) :=
    (((error_harmonic_bounds ha.le hd hsep).1.2).mono subset_closure).domRestrict
  have hc : Continuous (core a ξ) := continuous_iff_continuousAt.mpr
    fun z => (core_smooth ha ξ z).continuousAt
  have hP : Continuous (fun z : D.region => projected D a ξ z) :=
    ((hc.comp continuous_subtype_val).add hH).add hE
  exact continuous_const.mul (Real.continuous_exp.comp hP)

/-- Unlike the unweighted coefficient, this is bounded independently of a. -/
theorem weighted_coefficient_bound {D : Domain} {a d R : ℝ} {ξ z : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (hz : z ∈ closure D.region) :
    |sourceWeight a ξ z*coefficient D a ξ z|≤8*Real.exp (exponentCap d R) := by
  have hc : 0≤coefficient D a ξ z := by unfold coefficient matchingLoad; positivity
  rw [abs_of_nonneg (mul_nonneg (sourceWeight_nonneg ha ξ z) hc),
    coefficient_density ha,←mul_assoc,weighted_density ha]
  have he := exponent_defect_global ha.le ha1 hd hsep houter hξ hz
  have he' := Real.exp_le_exp.mpr (le_abs_self _ |>.trans he)
  have hsqrt : 0<Real.sqrt (a+sqDist ξ z) := by
    apply Real.sqrt_pos.mpr
    unfold sqDist
    positivity
  have hratio : 8*Real.sqrt a/Real.sqrt (a+sqDist ξ z)≤8 := by
    apply (div_le_iff₀ hsqrt).2
    have hs : Real.sqrt a≤Real.sqrt (a+sqDist ξ z) :=
      Real.sqrt_le_sqrt (by unfold sqDist; nlinarith [sq_nonneg ‖z-ξ‖])
    linarith
  exact mul_le_mul hratio he' (Real.exp_pos _).le (by norm_num)

/-- The coefficient as a normalized source multiplier. -/
def weightedCoefficient {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) : Space D :=
  encode D a ξ (fun z : D.region => coefficient D a ξ z)
    (coefficient_continuous ha hd hsep) (8*Real.exp (exponentCap d R))
    (fun z => weighted_coefficient_bound ha ha1 hd hsep houter hξ (subset_closure z.property))

@[simp] theorem weightedCoefficient_apply {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (z : D.region) :
    weightedCoefficient ha ha1 hd hsep houter hξ z=sourceWeight a ξ z*coefficient D a ξ z := rfl

theorem weightedCoefficient_norm {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) :
    ‖weightedCoefficient ha ha1 hd hsep houter hξ‖≤8*Real.exp (exponentCap d R) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  exact weighted_coefficient_bound ha ha1 hd hsep houter hξ (subset_closure z.property)

/-- Decode the normalized nonlinear source back into the original exponential. -/
theorem nonlinear_decode {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (v : D.region →ᵇ ℝ) (hv : ‖v‖≤1) (z : D.region) :
    decode D a ξ (nonlinearMap (weightedCoefficient ha ha1 hd hsep houter hξ) v hv) z=
      matchingLoad D a ξ*Real.exp (projected D a ξ z+v z)-
        matchingLoad D a ξ*Real.exp (projected D a ξ z)-coefficient D a ξ z*v z := by
  conv_rhs => unfold coefficient
  rw [physical_remainder]
  change (sourceWeight a ξ z*coefficient D a ξ z*remainder (v z))/sourceWeight a ξ z=
    coefficient D a ξ z*remainder (v z)
  field_simp [(weight_positive ha ξ z).ne']

theorem nonlinear_quadratic {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (v : D.region →ᵇ ℝ) (hv : ‖v‖≤1) :
    ‖nonlinearMap (weightedCoefficient ha ha1 hd hsep houter hξ) v hv‖≤
      (8*Real.exp (exponentCap d R))*Real.exp 1*‖v‖^2 := by
  apply (nonlinearMap_quadratic _ v hv).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weightedCoefficient_norm ha ha1 hd hsep houter hξ)
      (Real.exp_pos 1).le) (sq_nonneg _)

theorem nonlinear_difference {D : Domain} {a d R θ : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (hθ : 0≤θ) (hθ1 : θ≤1)
    (v w : D.region →ᵇ ℝ) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖nonlinearMap (weightedCoefficient ha ha1 hd hsep houter hξ) v (hv.trans hθ1)-
      nonlinearMap (weightedCoefficient ha ha1 hd hsep houter hξ) w (hw.trans hθ1)‖≤
      ((8*Real.exp (exponentCap d R))*Real.exp 1*θ)*‖v-w‖ := by
  apply (nonlinearMap_difference hθ hθ1 _ v w hv hw).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weightedCoefficient_norm ha ha1 hd hsep houter hξ)
      (Real.exp_pos 1).le) hθ) (norm_nonneg _)

/-- Conditional assembly with *actual* residual and coefficient in the SAME
source norm. `L` still must be constructed and proved a physical projected inverse.
Its codomain is the unweighted correction space, its domain normalized sources.
The minus sign is for the linearization `-Δ - λ exp(P)`. -/
theorem exists_weighted_correction {D : Domain} {a d R r θ : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) (hθ : 0≤θ) (hθ1 : θ≤1)
    (L : Space D →L[ℝ] (D.region →ᵇ ℝ))
    (hL : ‖L‖*(8*Real.exp (exponentCap d R))*Real.exp 1*θ≤1/2)
    (hsmall : ‖L‖*(residualConstant d R r*Real.sqrt a)≤θ/2) :
    ∃ v : D.region →ᵇ ℝ, ∃ hv : ‖v‖≤θ,
      v= -L (residual ha ha1 hd hr hsep houter hball)+
        L (nonlinearMap (weightedCoefficient ha ha1 hd hsep houter
          (subset_closure (hball (mem_closedBall_self hr.le)))) v (hv.trans hθ1)) ∧
      ‖v‖≤2*‖L‖*(residualConstant d R r*Real.sqrt a) := by
  let hξ := subset_closure (hball (mem_closedBall_self hr.le))
  let c := weightedCoefficient ha ha1 hd hsep houter hξ
  let f := residual ha ha1 hd hr hsep houter hball
  have hcn : ‖c‖≤8*Real.exp (exponentCap d R) :=
    weightedCoefficient_norm ha ha1 hd hsep houter hξ
  have hfn : ‖f‖≤residualConstant d R r*Real.sqrt a :=
    residual_norm ha ha1 hd hr hsep houter hball
  have hLc : ‖L‖*‖c‖*Real.exp 1*θ≤1/2 := by
    apply le_trans _ hL
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (norm_nonneg L))
        (Real.exp_pos 1).le) hθ
  have hfree : ‖-L f‖≤θ/2 := by
    rw [norm_neg]
    exact (L.le_opNorm f).trans ((mul_le_mul_of_nonneg_left hfn (norm_nonneg L)).trans hsmall)
  obtain ⟨v,hv,H,_⟩ := exists_unique_correction hθ hθ1 L c (-L f) hLc hfree
  refine ⟨v,hv,H,?_⟩
  have hn := correction_norm hθ1 L c (-L f) v hv hLc H
  rw [norm_neg] at hn
  calc
    ‖v‖≤2*‖L f‖ := hn
    _ ≤ 2*(‖L‖*‖f‖) := mul_le_mul_of_nonneg_left (L.le_opNorm f) (by norm_num)
    _ ≤ 2*(‖L‖*(residualConstant d R r*Real.sqrt a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfn (norm_nonneg L)) (by norm_num)
    _ = _ := by ring

end PDELibNextR8.WeightedCorrectionData
