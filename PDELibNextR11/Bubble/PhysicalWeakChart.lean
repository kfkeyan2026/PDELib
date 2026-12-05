import PDELibNextR11.Bubble.FourierReconstruction

/-!
# Compact angular charts and the normalized Fourier measure

Original private PDELib R11 proofs, 2026. Compact real tests supported strictly
inside (-π,π) are lifted to the angle circle. The exact 2π normalization is
proved from Mathlib's circle measure, without postulating a pairing identity.
Mathlib's AddCircle construction and its recorded authors are acknowledged.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR11.PhysicalWeakChart
open FourierReconstruction

private theorem test_endpoints {ψ : ℝ → ℝ}
    (hs : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) :
    ψ (-Real.pi) = ψ (-Real.pi + 2*Real.pi) := by
  have hleft : -Real.pi ∉ tsupport ψ := fun h => (lt_irrefl _ (hs h).1)
  have hright : Real.pi ∉ tsupport ψ := fun h => (lt_irrefl _ (hs h).2)
  rw [image_eq_zero_of_notMem_tsupport hleft]
  have he : -Real.pi+2*Real.pi=Real.pi := by ring
  rw [he,image_eq_zero_of_notMem_tsupport hright]

/-- A compact chart test as an actual continuous function on the angle circle. -/
def circleTest {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) : C(Angle,ℝ) where
  toFun := AddCircle.liftIoc (2*Real.pi) (-Real.pi) ψ
  continuous_toFun := AddCircle.liftIoc_continuous (test_endpoints hs) hc.continuousOn

theorem circleTest_coe {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) {θ : ℝ}
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) : circleTest hc hs (θ:Angle)=ψ θ := by
  apply AddCircle.liftIoc_coe_apply
  simpa only [show -Real.pi+2*Real.pi=Real.pi by ring] using hθ

/-- Exact conversion from probability Haar pairing to the whole-real chart
pairing. The compact support hypothesis supplies the missing interval boundary. -/
theorem haar_pairing (f : C(Angle,ℝ)) {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) :
    (∫ θ : Angle, f θ*circleTest hc hs θ ∂AddCircle.haarAddCircle) =
      (2*Real.pi)⁻¹ * (∫ θ : ℝ, f (θ:Angle)*ψ θ) := by
  rw [AddCircle.integral_haarAddCircle]
  change (2*Real.pi)⁻¹ * (∫ θ : Angle, f θ*circleTest hc hs θ)=_
  congr 1
  rw [←AddCircle.integral_preimage (2*Real.pi) (-Real.pi)]
  have he : -Real.pi+2*Real.pi=Real.pi := by ring
  rw [he]
  calc
    _ = ∫ θ in Ioc (-Real.pi) Real.pi, f (θ:Angle)*ψ θ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      dsimp only
      rw [circleTest_coe hc hs hθ]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro θ hθ
      have hz : ψ θ=0 := image_eq_zero_of_notMem_tsupport (fun ht =>
        hθ ⟨(hs ht).1,(hs ht).2.le⟩)
      simp [hz])

end PDELibNextR11.PhysicalWeakChart
