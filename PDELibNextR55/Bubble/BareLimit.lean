import PDELibNextR55.Bubble.MatchedLimit
import PDELibNextR55.Bubble.PureDetuning

/-!
# First-order actual projected-defect pairings, with O(scale) load detuning

Original private PDELib R55 proofs by OpenAI Codex /root. The actual PDE
defect, original tests and real Lebesgue moments determine the signed leading
vector. Bounded detuning divided by scale need not converge. This result is
fixed-centre and first order only: the zero scale component does not close the
scale equation, and the spatial derivative is not identified with Robin data.
Retain all inherited author/license notices. Personal research only.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR55.BareLimit
open PDELibNextR7.MovingProjection
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR36
open PDELibNextR53
open BareDensity TestScaling MatchedLimit

/-- Actual spatial derivative of the regular harmonic lift, with the original
mode signs. No Green symmetry or Robin half-gradient identity is assumed. -/
def leadingVector (D : Domain) (ξ : ℂ) : Fin 3→ℝ :=
  fun i=> -(![0,4*Real.pi*(fderiv ℝ (regularLift D ξ) ξ) 1,
    4*Real.pi*(fderiv ℝ (regularLift D ξ) ξ) Complex.I] i)

theorem matched_integral_leading (D : Domain) {d R r : ℝ} {ξ : ℂ}
    (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (i : Fin 3) :
    Tendsto (fun δ=>(∫z,density D δ ξ 0 z*
      MixedGram.test δ (GrowingCutoff.width r δ) ξ i z)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ i)) := by
  have H:=matched_integral_tendsto D hd hr hsep houter hball i
  have he : (∫y,coefficient 1 0 y*(-(fderiv ℝ (regularLift D ξ) ξ) y)*jacobi 1 0 i y)=
      leadingVector D ξ i := by
    simp_rw [show ∀y:ℂ,coefficient 1 0 y*(-(fderiv ℝ (regularLift D ξ) ξ) y)*jacobi 1 0 i y=
      -(coefficient 1 0 y*(fderiv ℝ (regularLift D ξ) ξ) y*jacobi 1 0 i y) by intro y;ring]
    rw [integral_neg,BubbleMoments.linear_mode_integral]
    rfl
  rwa [he] at H

/-- Exact normalized split of the actual affine density. -/
theorem scaled_decompose (D : Domain) {δ : ℝ} (hδ : 0<δ)
    (r : ℝ) (ξ : ℂ) (σ : ℝ) (i : Fin 3) (y : ℂ) :
    scaledIntegrand D r δ ξ σ i y=Real.exp σ*scaledIntegrand D r δ ξ 0 i y+
      ((1-Real.exp σ)/δ)*(coefficient 1 0 y*unitCutoff (GrowingCutoff.width r δ) y*jacobi 1 0 i y) := by
  have hc:=PDELibNextR34.WeakRescaling.coefficient_blowup hδ ξ y
  change δ^2*coefficient δ ξ (ξ+δ • y)=coefficient 1 0 y at hc
  rw [scaledIntegrand,density_decompose]
  simp only [scaledIntegrand,test_affine hδ]
  rw [←hc]
  field_simp

/-- The split is valid for actual integrable PDE densities and test functions. -/
theorem normalized_decompose (D : Domain) {δ d r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hsmall : δ<r/(2*Real.exp 1)) (hball : closedBall ξ r⊆D.region)
    (σ : ℝ) (i : Fin 3) :
    (∫z,density D δ ξ σ z*MixedGram.test δ (GrowingCutoff.width r δ) ξ i z)/δ=
      Real.exp σ*((∫z,density D δ ξ 0 z*MixedGram.test δ (GrowingCutoff.width r δ) ξ i z)/δ)+
      ((1-Real.exp σ)/δ)*PureDetuning.unitMoment (GrowingCutoff.width r δ) i := by
  rw [normalized_integral D hδ,normalized_integral D hδ]
  simp_rw [scaled_decompose D hδ r ξ σ i]
  rw [integral_add ((scaled_integrable D hδ hd hsep hr hsmall hball 0 i).const_mul _)
    ((PureDetuning.unitMoment_integrable (GrowingCutoff.width_pos hδ hsmall) i).const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

/-- Actual fixed-centre first-order projected-defect integrals. In particular,
no convergence of σ/δ and no target integral limit are hypotheses. -/
theorem detuned_integral_tendsto (D : Domain) {d R r M : ℝ} {ξ : ℂ}
    (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (σ : ℝ→ℝ)
    (hσ : ∀ᶠδ:ℝ in 𝓝[>] (0:ℝ),|σ δ|≤M*δ) (i : Fin 3) :
    Tendsto (fun δ=>(∫z,density D δ ξ (σ δ) z*
      MixedGram.test δ (GrowingCutoff.width r δ) ξ i z)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ i)) := by
  have he:=PureDetuning.exp_detuning_tendsto_one (fun δ:ℝ=>δ) σ tendsto_id hσ
  have hm:=matched_integral_leading D hd hr hsep houter hball i
  have hz:=PureDetuning.normalized_pure_detuning_tendsto_zero hr (fun δ:ℝ=>δ) σ i tendsto_id hσ
  have H:=(he.mul hm).add hz
  simp only [one_mul,add_zero] at H
  apply H.congr'
  have hs : ∀ᶠδ:ℝ in 𝓝[>] (0:ℝ),δ<r/(2*Real.exp 1):=
    (eventually_lt_nhds (by positivity : 0<r/(2*Real.exp 1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with δ hδ hsmall
  exact (normalized_decompose D hδ hd hsep hr hsmall hball (σ δ) i).symm

end PDELibNextR55.BareLimit
