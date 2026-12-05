import PDELibNextR37.Bubble.ClosedProjectedData
import PDELibNextR37.Bubble.InteriorGeometry
import PDELibNextR39.Bubble.DetunedSourceCalculus
import PDELibNextR28.Bubble.BubbleMomentOperatorParameters
import PDELibNextR29.Bubble.SmoothBubbleSourcePoisson

/-!
# The actual moving Perron background as a Poisson response

Original private PDELib R45 proofs by OpenAI Codex (contributor geometry_coeff_r45).
The original Perron projection is identified with the actual zero-Dirichlet
Poisson response to its explicitly computed bubble density, using local
integration by parts and the proved weak uniqueness theorem. Thus its
uniform-norm parameter continuity is a conclusion, not an extra assumption.
Physical coefficients use this same background and the original physical load.
Inherited PDELib, Mathlib and DifferentialGeometry authors/notices retained.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR45.PhysicalCoefficients
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR28.BubblePotentialParameters (Parameter)
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR37.ClosedProjectedData
open PDELibNextR38.DetunedStability (expMap)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The original classical projection satisfies the actual weak Poisson problem. -/
theorem projected_isSolution (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    PDELibNextR25.DomainPoissonWellPosed.IsSolution D
      (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (projected D (δ^2) ξ) := by
  refine ⟨projected_continuousOn D hδ hd hsep,
    fun x hx => projected_boundary (sq_nonneg δ) hd hsep x hx, ?_⟩
  intro φ hφ hc hs
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    (hφ.of_le (by simp) : ContDiff ℝ 2 φ) hc
    (fun x hx => projected_smooth (sq_pos_of_pos hδ) hd hsep (hs hx))
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero]
  calc
    _ = ∫ x : ℂ, φ x * Laplacian.laplacian (projected D (δ^2) ξ) x := by
      simpa only [smul_eq_mul,mul_comm] using hp.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : φ x=0
      · simp [hx]
      · have hi : x∈D.region := hs (subset_tsupport φ hx)
        rw [PDELibNextR25.DomainPoissonData.source_apply D _ ⟨x,subset_closure hi⟩,
          ←projectedMap_equation D hδ hd hsep hi]
        ring

/-- A parameter field defined without geometry-dependent proof arguments. -/
def background (D : Domain) (p : Parameter) : C(closure D.region,ℝ) :=
  poisson D (PDELibNextR28.BubblePotentialParameters.potential D p)

/-- Identification with the original actual Perron projection. -/
theorem background_eq_projectedMap (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    background D (δ,ξ)=projectedMap D hδ hd hsep := by
  ext x
  exact (PDELibNextR25.DomainPoissonWellPosed.identify D _
    (projected_isSolution D hδ hd hsep) x.property).symm

theorem background_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (x : closure D.region) : background D (δ,ξ) x=projected D (δ^2) ξ x := by
  rw [background_eq_projectedMap D hδ hd hsep,projectedMap_apply]

/-- Banach smoothness at positive scale follows from the genuine source, not
from an assumed parameter regularity of a chosen harmonic lift. -/
theorem background_contDiffAt (D : Domain) (n : ℕ∞ω) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ n (background D) p :=
  (poisson D).contDiff.contDiffAt.comp p
    (PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D n hp)

/-- Original projected physical coefficient for an independent physical load. -/
def coefficient (D : Domain) (p : Parameter) (ℓ : ℝ) : C(closure D.region,ℝ) :=
  ℓ • expMap D (background D p)

theorem coefficient_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (ℓ : ℝ)
    (x : closure D.region) :
    coefficient D (δ,ξ) ℓ x=ℓ*Real.exp (projected D (δ^2) ξ x) := by
  simp only [coefficient,ContinuousMap.smul_apply,smul_eq_mul,expMap,ContinuousMap.coe_mk,
    background_apply D hδ hd hsep]

/-- Physical load and geometric scale/centre vary continuously in uniform norm. -/
theorem coefficient_continuous (D : Domain) :
    Continuous (fun z : AdmissibleParameter D × ℝ => coefficient D z.1.val.val z.2) := by
  have hp : Continuous (fun p : AdmissibleParameter D => background D p.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ContinuousAt.comp (f := fun q : AdmissibleParameter D => q.val.val) (x := p)
      (background_contDiffAt D 1 (p := p.val.val) p.val.property).continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have he : Continuous (expMap D) := continuous_iff_continuousAt.mpr
    (fun u => (PDELibNextR39.DetunedSourceCalculus.expMap_hasStrictFDerivAt D u).continuousAt)
  exact continuous_snd.smul (he.comp (hp.comp continuous_fst))

theorem density_continuous (D : Domain) :
    Continuous (fun p : AdmissibleParameter D =>
      PDELibNextR28.BubblePotentialParameters.potential D p.val.val) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact ContinuousAt.comp (f := fun q : AdmissibleParameter D => q.val.val) (x := p)
    (PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D 1
      (p := p.val.val) p.val.property).continuousAt
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt

/-- The original admissibility condition gives the required boundary separation. -/
theorem admissible_separated (D : Domain) (p : AdmissibleParameter D) :
    Separated D (2*(p.val.val.1*Real.exp 1)) p.val.val.2 :=
  PDELibNextR37.InteriorGeometry.separated D (ball_subset_closedBall.trans p.property)

end PDELibNextR45.PhysicalCoefficients
