import PDELibNextR28.Bubble.BubblePotentialParameters
import PDELibNextR28.Bubble.BubbleMomentDomain
import PDELibNextR28.Bubble.EnergyJacobi
import PDELibNextR23.Bubble.WeakPotentialShift

/-!
# Actual closure-data Jacobi candidates as continuous zero-extended weak fields

Original private PDELib R36 proofs by OpenAI Codex (contributor unaugmented_r36).
The source extension is constructed by the accepted Tietze theorem; state zero
extension comes from its actual zero Dirichlet trace. Actual compact weak tests
and the sign of the physical operator are retained. No ambient PDE, classical
regularity, inverse or compactness conclusion is supplied as a premise.
Retain all inherited Mathlib, DifferentialGeometry and PDELib authors/licenses.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory Metric
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR36.DomainJacobiBridge
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR25.GeneralDomainWeakIdentification
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR26.JacobiOperator

/-- Changing fields only off the test domain leaves the actual C² weak PDE unchanged. -/
theorem c2_congr {Ω : Set ℂ} {u v V W F G : ℂ → ℝ}
    (hw : C2WeakOn Ω u V F) (hu : EqOn v u Ω) (hV : EqOn W V Ω)
    (hF : EqOn G F Ω) : C2WeakOn Ω v W G := by
  intro φ hφ hc hs
  have eL : (∫x,v x*PDELibNextR15.WeakRemovableBasic.adjoint W φ x)=
      ∫x,u x*PDELibNextR15.WeakRemovableBasic.adjoint V φ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈Ω
    · simp only [hu hx,PDELibNextR15.WeakRemovableBasic.adjoint,hV hx]
    · have hφ0 : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h))
      have hΔ0 : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
        (fun h=>hx (hs (tsupport_laplacian_subset φ h)))
      simp only [PDELibNextR15.WeakRemovableBasic.adjoint,hφ0,hΔ0,mul_zero,add_zero]
  have eR : (∫x,G x*φ x)=∫x,F x*φ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈Ω
    · rw [hF hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h)),mul_zero,mul_zero]
  exact eL.trans ((hw φ hφ hc hs).trans eR.symm)

/-- Scalar normalization acts on the actual weak pairings. -/
theorem c2_smul {Ω : Set ℂ} {u V F : ℂ → ℝ} (hw : C2WeakOn Ω u V F) (c : ℝ) :
    C2WeakOn Ω (fun x=>c*u x) V (fun x=>c*F x) := by
  intro φ hφ hc hs
  simp only [mul_assoc]
  rw [integral_const_mul,integral_const_mul,hw φ hφ hc hs]

def zeroField (D : Domain) (u : C(closure D.region,ℝ)) : ℂ → ℝ :=
  zeroExtension D (extend D u)

@[simp] theorem zeroField_on (D : Domain) (u : C(closure D.region,ℝ))
    (x : closure D.region) : zeroField D u x=u x := by
  rw [zeroField,zeroExtension_on D _ x.property,extend_apply]

theorem zeroField_bound (D : Domain) (u : C(closure D.region,ℝ)) (x : ℂ) :
    |zeroField D u x|≤‖u‖ := by
  by_cases hx : x∈closure D.region
  · simpa only [zeroField_on D u ⟨x,hx⟩,Real.norm_eq_abs] using u.norm_coe_le_norm ⟨x,hx⟩
  · simp only [zeroField,zeroExtension,indicator_of_notMem hx,abs_zero]
    exact norm_nonneg _

theorem zeroField_continuous (D : Domain) {V f u : C(closure D.region,ℝ)}
    (hw : IsJacobiSolution D V f u) : Continuous (zeroField D u) :=
  zeroExtension_continuous D hw.1 hw.2.1

theorem zeroField_off (D : Domain) {V f u : C(closure D.region,ℝ)}
    (hw : IsJacobiSolution D V f u) {x : ℂ} (hx : x∉D.region) : zeroField D u x=0 :=
  zeroExtension_off D hw.2.1 hx

/-- Exact sign bridge: the physical closure equation −Δu−Vu=f becomes
ΔzeroField+V zeroField=−extend f in the actual compact C² test sense. -/
theorem actual_c2 (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f u : C(closure D.region,ℝ)}
    (hw : IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)) f u) :
    C2WeakOn D.region (zeroField D u) (PDELibNextR28.EnergyJacobi.coefficient δ ξ)
      (fun x=> -extend D f x) := by
  let V := PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)
  have huc := zeroField_continuous D hw
  have h0 : SmoothWeakOn D.region (zeroField D u) (fun _=>0)
      (fun x=> -extend D (f+V*u) x) := by
    intro φ hφ hc hs
    have H := hw.2.2 φ hφ hc hs
    have eL : (∫x,zeroField D u x*PDELibNextR15.WeakRemovableBasic.adjoint (fun _=>0) φ x)=
        ∫x,extend D u x*PDELibNextR15.WeakRemovableBasic.adjoint (fun _=>0) φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x∈D.region
      · rw [zeroField,zeroExtension_on D _ (subset_closure hx)]
      · have hz : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
          (fun h=>hx (hs (tsupport_laplacian_subset φ h)))
        simp only [PDELibNextR15.WeakRemovableBasic.adjoint,hz,zero_mul,add_zero,mul_zero]
    have eR : (∫x,(-extend D (f+V*u) x)*φ x)=
        ∫x,(-PDELibNextR25.DomainPoissonData.source D (f+V*u) x)*φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x∈D.region
      · rw [extend_apply D _ ⟨x,subset_closure hx⟩,
          PDELibNextR25.DomainPoissonData.source_apply D _ ⟨x,subset_closure hx⟩]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h)),mul_zero,mul_zero]
    exact eL.trans (H.trans eR.symm)
  have h2 := c2_of_smooth D.isOpen huc.continuousOn continuousOn_const
    (extend D (f+V*u)).continuous.neg.continuousOn h0
  have hshift := (PDELibNextR23.WeakPotentialShift.c2_iff D.isOpen huc.continuousOn
    (PDELibNextR28.EnergyJacobi.coefficient_continuous hδ ξ).continuousOn
    continuousOn_const (extend D (f+V*u)).continuous.neg.continuousOn).mp h2
  apply c2_congr hshift (fun _ _=>rfl) (fun _ _=>rfl)
  intro x hx
  dsimp only
  simp only [Pi.neg_apply]
  rw [extend_apply D f ⟨x,subset_closure hx⟩,
    extend_apply D (f+V*u) ⟨x,subset_closure hx⟩,
    zeroField_on D u ⟨x,subset_closure hx⟩]
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,sub_zero]
  have hV : V ⟨x,subset_closure hx⟩=PDELibNextR28.EnergyJacobi.coefficient δ ξ x := by
    rw [PDELibNextR28.BubblePotentialParameters.potential_apply D hδ]
    rfl
  rw [hV]
  ring

/-- The original normalized closure moments imply the identical ambient physical
area moments for the actual zero extension. No replacement orthogonality is used. -/
theorem zeroField_moments (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : C(closure D.region,ℝ))
    (hm : PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball u=0) (i : Fin 3) :
    (∫x,PDELibNextR28.BubbleMomentModes.weight δ ξ i x*zeroField D u x)=0 := by
  have H := congrFun hm i
  rw [PDELibNextR28.BubbleMomentDomain.moments_apply,
    PDELibNextR28.BubbleMomentDomain.moment_eq_integral D hδ ξ hball i u
      (zeroField D u) (zeroField_on D u)] at H
  have hn := (PDELibNextR28.BubbleMomentModes.gram_pos i).ne'
  exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero hn)

end PDELibNextR36.DomainJacobiBridge
