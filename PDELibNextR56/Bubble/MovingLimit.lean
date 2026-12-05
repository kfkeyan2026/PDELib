import PDELibNextR56.Bubble.MovingTaylor
import PDELibNextR55.Bubble.BareLimit

/-!
# Actual moving-centre projected-defect integrals

Original private PDELib R56 proofs by OpenAI Codex (contributor limits_r56).
The actual Perron field is evaluated along arbitrary convergent centre paths.
A common interior radius supplies the true, centre-independent source majorant;
R55's original tests, planar change of variables and computed whole-plane
moments are reused. No integral limit or source estimate is an input.
Bounded O(scale) load detuning may oscillate. This is first-order analysis,
not a normalized C¹ estimate, Robin identification or a closed scale equation.
Retain inherited PDELib, Mathlib and DifferentialGeometry author/license notices.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR56.MovingLimit
open PDELibNextR7.MovingProjection
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR36
open PDELibNextR53
open PDELibNextR55
open BareDensity TestScaling MatchedLimit
open BareLimit (leadingVector)

/-- The true pulled-back defect has its pointwise limit for every convergent
centre path, without a rate assumption on the centre. -/
theorem matched_pointwise (D : Domain) {ρ : ℝ} {ξ : ℂ}
    (hρ : 0<ρ) (hξ : ξ∈D.region) (η : ℝ→ℂ)
    (hη : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 ξ))
    (hball : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),ball (η t) ρ⊆D.region)
    (i : Fin 3) (y : ℂ) :
    Tendsto (fun t=>scaledIntegrand D (ρ/2) t (η t) 0 i y)
      (𝓝[>] (0:ℝ))
      (𝓝 (coefficient 1 0 y * (-(fderiv ℝ (regularLift D ξ) ξ) y) * jacobi 1 0 i y)) := by
  have ht:=growing_test_tendsto_jacobi (half_pos hρ) η y i
  have he:=MovingTaylor.one_sub_exp_quotient_tendsto (D:=D) hρ hξ η hη hball y
  have H:=(he.const_mul (coefficient 1 0 y)).mul ht
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have hc:=PDELibNextR34.WeakRescaling.coefficient_blowup ht0 (η t) y
  change t^2*coefficient t (η t) (η t+t • y)=coefficient 1 0 y at hc
  simp only [scaledIntegrand,density,ProjectedTaylor.exponent,zero_add]
  rw [←hc]
  field_simp

/-- Dominated convergence for the actual moving-centre matched defect. The
majorant follows from the domain and a common interior radius. -/
theorem matched_integral_tendsto (D : Domain) {ρ : ℝ} {ξ : ℂ}
    (hρ : 0<ρ) (hξ : ξ∈D.region) (η : ℝ→ℂ)
    (hη : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 ξ))
    (hball : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),ball (η t) ρ⊆D.region)
    (i : Fin 3) :
    Tendsto (fun t=>(∫z,density D t (η t) 0 z*
      MixedGram.test t (GrowingCutoff.width (ρ/2) t) (η t) i z)/t)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫y,coefficient 1 0 y*(-(fderiv ℝ (regularLift D ξ) ξ) y)*jacobi 1 0 i y)) := by
  obtain ⟨R,_hR,hgeom⟩:=PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  let q:=residualConstant ρ R (ρ/2)
  have hq : 0≤q:=PDELibNextR8.WeightedSource.residualConstant_nonneg ρ R (ρ/2) hρ (half_pos hρ)
  have hp : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  have hs : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t<(ρ/2)/(2*Real.exp 1):=
    (eventually_lt_nhds (by positivity : 0<(ρ/2)/(2*Real.exp 1))).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t<1:=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hm : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (scaledIntegrand D (ρ/2) t (η t) 0 i) volume := by
    filter_upwards [hp,hs,hball] with t ht hst hbt
    obtain ⟨hsep,hclosed,_houter⟩:=hgeom (η t) hbt
    exact (scaled_integrable D ht hρ hsep (half_pos hρ) hst hclosed 0 i).aestronglyMeasurable
  have hb : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),∀ᵐ y:ℂ,
      ‖scaledIntegrand D (ρ/2) t (η t) 0 i y‖≤q*SourceNormDual.profile y := by
    filter_upwards [hp,hs,h1,hball] with t ht hst ht1 hbt
    obtain ⟨hsep,hclosed,houter⟩:=hgeom (η t) hbt
    have he:=PDELibNextR37.ClosedProjectedEstimates.defect_sourceNorm D ht
      (by nlinarith : t^2≤1) hρ (half_pos hρ) hsep houter hclosed
    have hw : closedBall (η t) ((2*(t*Real.exp 1))*Real.exp (GrowingCutoff.width (ρ/2) t))⊆D.region := by
      rwa [GrowingCutoff.radius_eq (half_pos hρ) ht]
    filter_upwards [] with y
    apply scaled_density_test_bound D ht hρ hsep (GrowingCutoff.width_pos ht hst) hw hq 0 _ i y
    simpa only [PDELibNextR38.DetunedData.defectMap_zero] using he
  have H:=tendsto_integral_filter_of_dominated_convergence
    (fun y=>q*SourceNormDual.profile y) hm hb (SourceNormDual.profile_integrable.const_mul q)
    (Filter.Eventually.of_forall (matched_pointwise D hρ hξ η hη hball i))
  apply H.congr'
  filter_upwards [hp] with t ht
  exact (normalized_integral D ht (ρ/2) (η t) 0 i).symm

/-- The original whole-plane Jacobi moments evaluate the moving-centre limit. -/
theorem matched_integral_leading (D : Domain) {ρ : ℝ} {ξ : ℂ}
    (hρ : 0<ρ) (hξ : ξ∈D.region) (η : ℝ→ℂ)
    (hη : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 ξ))
    (hball : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),ball (η t) ρ⊆D.region)
    (i : Fin 3) :
    Tendsto (fun t=>(∫z,density D t (η t) 0 z*
      MixedGram.test t (GrowingCutoff.width (ρ/2) t) (η t) i z)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ i)) := by
  have H:=matched_integral_tendsto D hρ hξ η hη hball i
  have he : (∫y,coefficient 1 0 y*(-(fderiv ℝ (regularLift D ξ) ξ) y)*jacobi 1 0 i y)=
      leadingVector D ξ i := by
    simp_rw [show ∀y:ℂ,coefficient 1 0 y*(-(fderiv ℝ (regularLift D ξ) ξ) y)*jacobi 1 0 i y=
      -(coefficient 1 0 y*(fderiv ℝ (regularLift D ξ) ξ) y*jacobi 1 0 i y) by intro y;ring]
    rw [integral_neg,BubbleMoments.linear_mode_integral]
    rfl
  rwa [he] at H

/-- Actual moving-centre, detuned bare pairings. The centre has arbitrary
convergence speed and the bounded normalized detuning need not converge. -/
theorem detuned_integral_tendsto (D : Domain) {ρ M : ℝ} {ξ : ℂ}
    (hρ : 0<ρ) (hξ : ξ∈D.region) (η : ℝ→ℂ)
    (hη : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 ξ))
    (hball : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),ball (η t) ρ⊆D.region)
    (σ : ℝ→ℝ) (hσ : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),|σ t|≤M*t) (i : Fin 3) :
    Tendsto (fun t=>(∫z,density D t (η t) (σ t) z*
      MixedGram.test t (GrowingCutoff.width (ρ/2) t) (η t) i z)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ i)) := by
  have he:=PureDetuning.exp_detuning_tendsto_one (fun t:ℝ=>t) σ tendsto_id hσ
  have hm:=matched_integral_leading D hρ hξ η hη hball i
  have hz:=PureDetuning.normalized_pure_detuning_tendsto_zero (half_pos hρ)
    (fun t:ℝ=>t) σ i tendsto_id hσ
  have H:=(he.mul hm).add hz
  simp only [one_mul,add_zero] at H
  apply H.congr'
  have hs : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t<(ρ/2)/(2*Real.exp 1):=
    (eventually_lt_nhds (by positivity : 0<(ρ/2)/(2*Real.exp 1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs,hball] with t ht hsmall hbt
  exact (BareLimit.normalized_decompose D ht hρ
    (PDELibNextR37.InteriorGeometry.separated D hbt) (half_pos hρ) hsmall
    (PDELibNextR37.InteriorGeometry.closedBall_half D hρ hbt) (σ t) i).symm

end PDELibNextR56.MovingLimit
