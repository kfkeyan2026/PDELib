import PDELibNextR11.Bubble.PhysicalWeakSource

/-!
# Actual Fourier pairing in every angular chart

Original private PDELib R13 proofs, 2026. Generalizes the inherited R11 chart
lift using Mathlib's AddCircle measure on an arbitrary interval of length 2π.
The source and Fourier coefficients are unchanged. In particular, charts can
cross the principal-argument seam. Inherited authors and private provenance
are retained. This file does not assert a Cartesian change of variables.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR13.AngularChart
open PDELibNextR11 FourierReconstruction FourierRealHigh PhysicalWeakSource
open PDELibNextR11.HighWeakTensor
open PDELibNextR8.FourierSource

private theorem test_endpoints {a : ℝ} {ψ : ℝ → ℝ}
    (hs : tsupport ψ ⊆ Ioo a (a+2*Real.pi)) : ψ a=ψ (a+2*Real.pi) := by
  have hl : a ∉ tsupport ψ := fun h => (lt_irrefl _ (hs h).1)
  have hr : a+2*Real.pi ∉ tsupport ψ := fun h => (lt_irrefl _ (hs h).2)
  rw [image_eq_zero_of_notMem_tsupport hl,image_eq_zero_of_notMem_tsupport hr]

/-- The same real test lifted through an arbitrary circle chart. -/
def circleTest {a : ℝ} {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo a (a+2*Real.pi)) : C(Angle,ℝ) where
  toFun := AddCircle.liftIoc (2*Real.pi) a ψ
  continuous_toFun := AddCircle.liftIoc_continuous (test_endpoints hs) hc.continuousOn

theorem circleTest_coe {a : ℝ} {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo a (a+2*Real.pi)) {θ : ℝ}
    (hθ : θ∈Ioc a (a+2*Real.pi)) : circleTest hc hs (θ:Angle)=ψ θ :=
  AddCircle.liftIoc_coe_apply hθ

/-- Exact normalized-circle to real-line pairing on any angular chart. -/
theorem haar_pairing (f : C(Angle,ℝ)) {a : ℝ} {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo a (a+2*Real.pi)) :
    (∫θ : Angle, f θ*circleTest hc hs θ ∂AddCircle.haarAddCircle)=
      (2*Real.pi)⁻¹*(∫θ : ℝ, f (θ:Angle)*ψ θ) := by
  rw [AddCircle.integral_haarAddCircle]
  change (2*Real.pi)⁻¹*(∫θ : Angle, f θ*circleTest hc hs θ)=_
  congr 1
  rw [←AddCircle.integral_preimage (2*Real.pi) a]
  calc
    _ = ∫θ in Ioc a (a+2*Real.pi), f (θ:Angle)*ψ θ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      dsimp only
      rw [circleTest_coe hc hs hθ]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro θ hθ
      have hz : ψ θ=0 := image_eq_zero_of_notMem_tsupport (fun ht =>
        hθ ⟨(hs ht).1,(hs ht).2.le⟩)
      simp [hz])

/-- Actual physical source reconstruction in an arbitrary chart. The Fourier
coefficients still use the inherited fixed normalization and original source. -/
theorem angular_hasSum (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ)
    {a : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hchart : tsupport ψ ⊆ Ioo a (a+2*Real.pi)) :
    HasSum (fun k : ℕ =>
      angularSource δ ξ F (angularFamily true k) t*(∫θ : ℝ, angularFamily true k θ*ψ θ)+
      angularSource δ ξ F (angularFamily false k) t*(∫θ : ℝ, angularFamily false k θ*ψ θ))
      (∫θ : ℝ, highSource δ ξ F t θ*ψ θ) := by
  have H := (real_high_test δ ξ F t (circleTest hψ hchart)).mul_left (2*Real.pi)
  simp_rw [haar_pairing _ hψ hchart,cosineReal_coe,sineReal_coe,realHigh_eq] at H
  have hp : 2*Real.pi≠0 := by positivity
  convert H using 1
  · funext k
    have ac : angularFamily true k = fun θ => Real.cos (((k:ℝ)+2)*θ) := by
      funext θ;rfl
    have asi : angularFamily false k = fun θ => Real.sin (((k:ℝ)+2)*θ) := by
      funext θ;rfl
    simp only [ac,asi,cosine,sine,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    field_simp
  · field_simp

/-- Every real angle lies inside a chart of the admitted family. -/
theorem chart_covers (θ : ℝ) : θ∈Ioo (θ-Real.pi) ((θ-Real.pi)+2*Real.pi) := by
  constructor <;> linarith [Real.pi_pos]

end PDELibNextR13.AngularChart
