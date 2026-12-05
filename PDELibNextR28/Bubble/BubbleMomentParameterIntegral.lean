import PDELibNextR28.Bubble.BubbleMomentFunctional

/-!
# Fixed-domain integral operator for varying physical moment weights

Original private PDELib R28 proofs by OpenAI Codex (contributor moment_continuity_r28).
This bounded linear operator is constructed from the actual volume integral on
closure D.region. Linearity is proved only where the accepted extension agrees
with its original function; no linearity of Tietze extension is assumed.
Mathlib's compact-domain integral and continuous bilinear multiplication APIs are
reused with inherited author and license notices. Private research use only.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR28.BubbleMomentParameterIntegral
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainContinuousExtension

abbrev Field (D : Domain) := C(closure D.region, ℝ)

def domainIntegral (D : Domain) (f : Field D) : ℝ :=
  ∫ x in closure D.region, extend D f x

theorem domainIntegral_add (D : Domain) (f g : Field D) :
    domainIntegral D (f+g) = domainIntegral D f + domainIntegral D g := by
  unfold domainIntegral
  calc
    _ = ∫ x in closure D.region, extend D f x + extend D g x := by
      apply setIntegral_congr_fun isClosed_closure.measurableSet
      intro x hx
      simp only [extend_apply D (f+g) ⟨x,hx⟩, extend_apply D f ⟨x,hx⟩,
        extend_apply D g ⟨x,hx⟩, ContinuousMap.add_apply]
    _ = _ := integral_add
      ((extend D f).continuous.continuousOn.integrableOn_compact D.compact)
      ((extend D g).continuous.continuousOn.integrableOn_compact D.compact)

theorem domainIntegral_smul (D : Domain) (c : ℝ) (f : Field D) :
    domainIntegral D (c • f) = c * domainIntegral D f := by
  unfold domainIntegral
  calc
    _ = ∫ x in closure D.region, c * extend D f x := by
      apply setIntegral_congr_fun isClosed_closure.measurableSet
      intro x hx
      simp only [extend_apply D (c • f) ⟨x,hx⟩, extend_apply D f ⟨x,hx⟩,
        ContinuousMap.smul_apply, smul_eq_mul]
    _ = _ := integral_const_mul c _

theorem norm_domainIntegral_le (D : Domain) (f : Field D) :
    ‖domainIntegral D f‖ ≤ (volume.real (closure D.region)) * ‖f‖ := by
  rw [mul_comm]
  apply norm_setIntegral_le_of_norm_le_const_ae (D.compact.measure_lt_top)
  exact Filter.Eventually.of_forall (fun x => extend_norm_le D f x)

/-- Actual integration, bounded by the physical area of the compact closure. -/
def integralCLM (D : Domain) : Field D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := domainIntegral D
      map_add' := domainIntegral_add D
      map_smul' := fun c f => domainIntegral_smul D c f }
    (volume.real (closure D.region)) (norm_domainIntegral_le D)

/-- The weight-to-functional map is continuous in operator norm. -/
def kernelOperator (D : Domain) : Field D →L[ℝ] (Field D →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Field D) (Field D) ℝ) (integralCLM D)).comp
    (ContinuousLinearMap.mul ℝ (Field D))

@[simp] theorem kernelOperator_apply (D : Domain) (f u : Field D) :
    kernelOperator D f u = domainIntegral D (f*u) := rfl

/-- Identification with the actual ambient local moment; outside-domain values
of the extension disappear because the physical weight vanishes there. -/
theorem kernelOperator_eq_functional (D : Domain) {ψ : ℂ → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hl : ∀ x, x ∉ closure D.region → ψ x = 0) :
    kernelOperator D ⟨fun x => ψ x, hψ.comp continuous_subtype_val⟩ =
      BubbleMomentFunctional.functional D hψ hc hl := by
  ext u
  change (∫ x in closure D.region, extend D
    ((⟨fun x => ψ x, hψ.comp continuous_subtype_val⟩ : Field D) * u) x) =
      ∫ x, ψ x * extend D u x
  calc
    _ = ∫ x in closure D.region, ψ x * extend D u x := by
      apply setIntegral_congr_fun isClosed_closure.measurableSet
      intro x hx
      simp only [extend_apply D _ ⟨x,hx⟩, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hl x hx, zero_mul])

end PDELibNextR28.BubbleMomentParameterIntegral
