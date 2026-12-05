import PDELibNextR55.Bubble.BareDensity
import PDELibNextR55.Bubble.TestScaling
import PDELibNextR55.Bubble.ProjectedTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Matched projected-defect integrals at first order

Original private PDELib R55 proofs by OpenAI Codex /root. The majorant is
obtained from the actual original cubic source norm and true PDE projection
estimates. All integrals retain the original wider Jacobi tests and actual
planar area Jacobian. No first-order integral limit is an input.
Retain inherited PDELib, Mathlib and DifferentialGeometry attribution/licenses.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR55.MatchedLimit
open PDELibNextR7.MovingProjection
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR36
open PDELibNextR53
open BareDensity TestScaling

/-- Actual normalized, affine-pulled-back supported density. -/
def scaledIntegrand (D : Domain) (r δ : ℝ) (ξ : ℂ) (σ : ℝ) (i : Fin 3) (y : ℂ) : ℝ :=
  δ*density D δ ξ σ (ξ+δ • y)*MixedGram.test δ (GrowingCutoff.width r δ) ξ i (ξ+δ • y)

/-- The expression is exactly the area-normalized physical integral. -/
theorem normalized_integral (D : Domain) {δ : ℝ} (hδ : 0<δ)
    (r : ℝ) (ξ : ℂ) (σ : ℝ) (i : Fin 3) :
    (∫z,density D δ ξ σ z*MixedGram.test δ (GrowingCutoff.width r δ) ξ i z)/δ=
      ∫y,scaledIntegrand D r δ ξ σ i y := by
  rw [normalized_integral_test_affine hδ]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [scaledIntegrand,test_affine hδ]

/-- Actual supported densities remain integrable after the affine change. -/
theorem scaled_integrable (D : Domain) {δ d r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hsmall : δ<r/(2*Real.exp 1)) (hball : closedBall ξ r⊆D.region)
    (σ : ℝ) (i : Fin 3) : Integrable (scaledIntegrand D r δ ξ σ i) := by
  have hw : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp (GrowingCutoff.width r δ))⊆D.region := by
    rwa [GrowingCutoff.radius_eq hr hδ]
  have hi:=density_test_integrable D hδ hd hsep (GrowingCutoff.width_pos hδ hsmall) hw σ i
  have h:=((hi.comp_add_left ξ).comp_smul hδ.ne').const_mul δ
  convert h using 1
  ext y
  simp only [scaledIntegrand]
  ring

/-- Pointwise first-order integrand, derived from the actual spatial harmonic
field and actual O(δ²) projection error. -/
theorem matched_pointwise (D : Domain) {d r : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hξ : ξ∈D.region) (hr : 0<r)
    (i : Fin 3) (y : ℂ) :
    Tendsto (fun δ=>scaledIntegrand D r δ ξ 0 i y) (𝓝[>] (0:ℝ))
      (𝓝 (coefficient 1 0 y * (-(fderiv ℝ (regularLift D ξ) ξ) y) * jacobi 1 0 i y)) := by
  have ht:=growing_test_tendsto_jacobi hr (fun _=>ξ) y i
  have he:=ProjectedTaylor.one_sub_exp_quotient_tendsto hd hsep hξ y
  have H:=(he.const_mul (coefficient 1 0 y)).mul ht
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hc:=PDELibNextR34.WeakRescaling.coefficient_blowup hδ ξ y
  change δ^2*coefficient δ ξ (ξ+δ • y)=coefficient 1 0 y at hc
  simp only [scaledIntegrand,density,ProjectedTaylor.exponent,zero_add]
  rw [←hc]
  field_simp

/-- Actual fixed-domain matched defect integral has its genuine first-order
limit; the right-hand integral is evaluated separately by the bubble moments. -/
theorem matched_integral_tendsto (D : Domain) {d R r : ℝ} {ξ : ℂ}
    (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (i : Fin 3) :
    Tendsto (fun δ=>(∫z,density D δ ξ 0 z*
      MixedGram.test δ (GrowingCutoff.width r δ) ξ i z)/δ)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫y,coefficient 1 0 y*(-(fderiv ℝ (regularLift D ξ) ξ) y)*jacobi 1 0 i y)) := by
  let q:=PDELibNextR7.MovingProjection.residualConstant d R r
  have hq : 0≤q:=PDELibNextR8.WeightedSource.residualConstant_nonneg d R r hd hr
  have hp : ∀ᶠ δ:ℝ in 𝓝[>] (0:ℝ),0<δ:=self_mem_nhdsWithin
  have hs : ∀ᶠ δ:ℝ in 𝓝[>] (0:ℝ),δ<r/(2*Real.exp 1):=
    (eventually_lt_nhds (by positivity : 0<r/(2*Real.exp 1))).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ δ:ℝ in 𝓝[>] (0:ℝ),δ<1:=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hm : ∀ᶠ δ:ℝ in 𝓝[>] (0:ℝ),AEStronglyMeasurable (scaledIntegrand D r δ ξ 0 i) volume := by
    filter_upwards [hp,hs] with δ hδ hsδ
    exact (scaled_integrable D hδ hd hsep hr hsδ hball 0 i).aestronglyMeasurable
  have hb : ∀ᶠ δ:ℝ in 𝓝[>] (0:ℝ),∀ᵐ y:ℂ,‖scaledIntegrand D r δ ξ 0 i y‖≤q*SourceNormDual.profile y := by
    filter_upwards [hp,hs,h1] with δ hδ hsδ hδ1
    have he:=PDELibNextR37.ClosedProjectedEstimates.defect_sourceNorm D hδ
      (by nlinarith : δ^2≤1) hd hr hsep houter hball
    have hw : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp (GrowingCutoff.width r δ))⊆D.region := by
      rwa [GrowingCutoff.radius_eq hr hδ]
    filter_upwards [] with y
    apply scaled_density_test_bound D hδ hd hsep (GrowingCutoff.width_pos hδ hsδ) hw hq 0 _ i y
    simpa only [PDELibNextR38.DetunedData.defectMap_zero] using he
  have H:=tendsto_integral_filter_of_dominated_convergence
    (fun y=>q*SourceNormDual.profile y) hm hb (SourceNormDual.profile_integrable.const_mul q)
    (Filter.Eventually.of_forall (matched_pointwise D hd hsep (hball (mem_closedBall_self hr.le)) hr i))
  apply H.congr'
  filter_upwards [hp] with δ hδ
  exact (normalized_integral D hδ r ξ 0 i).symm

end PDELibNextR55.MatchedLimit
