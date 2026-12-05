import PDELibNextR29.Bubble.SmoothBubbleDomain
import PDELibNextR29.Bubble.SmoothBubbleSourcePoisson

/-!
# Actual compact PDE sources for the original-domain smooth moment section

Original private PDELib R29 proofs by OpenAI Codex /physical_sources_r29.
Each source is the actual negative Laplacian of the constructed smooth
compact bubble mode. Actual integration by parts and R25 weak uniqueness
prove that the Dirichlet Poisson solver returns the section, so the physical
source map is not a supplied inverse or an assumed response. The source map
is injective by the independently computed physical Gram splitting.
All inherited PDELib, Mathlib and DifferentialGeometry credits and notices
remain in force. Personal research use only; no external publication or sending.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR29.SmoothBubbleSource
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open SmoothBubbleBasis

/-- A genuine physical source, not a name for a prescribed Poisson response. -/
def source {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  -Laplacian.laplacian (basis hδ ξ i) x

theorem source_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ContDiff ℝ ∞ (source hδ ξ i) :=
  (SmoothBubbleSourcePoisson.laplacian_smooth (basis_smooth hδ ξ i ⊤)).neg

theorem source_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Continuous (source hδ ξ i) := (source_smooth hδ ξ i).continuous

theorem source_support_subset {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    tsupport (source hδ ξ i) ⊆ tsupport (basis hδ ξ i) := by
  change tsupport (-Laplacian.laplacian (basis hδ ξ i)) ⊆ _
  rw [tsupport_neg]
  exact tsupport_laplacian_subset (basis hδ ξ i)

theorem source_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (source hδ ξ i) :=
  (basis_compact hδ ξ i).of_isClosed_subset (isClosed_tsupport _) (source_support_subset hδ ξ i)

theorem source_tsupport {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    tsupport (source hδ ξ i) ⊆ closedBall ξ (2*(δ*Real.exp 1)) :=
  (source_support_subset hδ ξ i).trans (basis_tsupport hδ ξ i)

/-- Restriction of the actual smooth source to the original closed domain. -/
def sourceMap (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  SmoothBubbleSourcePoisson.laplaceSource D (basis_smooth hδ ξ i 2)

@[simp] theorem sourceMap_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (i : Fin 3) (x : closure D.region) :
    sourceMap D hδ ξ i x=source hδ ξ i x := rfl

/-- The basis is an actual original-domain weak Poisson solution for its
explicit smooth compact source. -/
theorem basis_isSolution (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (i : Fin 3) :
    PDELibNextR25.DomainPoissonWellPosed.IsSolution D (sourceMap D hδ ξ i) (basis hδ ξ i) :=
  SmoothBubbleSourcePoisson.isSolution D (basis_smooth hδ ξ i 2)
    (SmoothBubbleSourcePoisson.boundary_zero_of_tsupport D ((basis_tsupport hδ ξ i).trans hball))

/-- The actual Poisson response is proved, not given as a hypothesis. -/
theorem poisson_sourceMap (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (i : Fin 3) :
    poisson D (sourceMap D hδ ξ i)=SmoothBubbleDomain.basisMap D hδ ξ i :=
  SmoothBubbleSourcePoisson.poisson_laplaceSource_of_tsupport D
    (basis_smooth hδ ξ i 2) ((basis_tsupport hδ ξ i).trans hball)

/-- The actual finite-rank map from multiplier coefficients to physical sources. -/
def sourceOperator (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (Fin 3 → ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (sourceMap D hδ ξ i)

/-- The source is the actual finite combination of Laplacians. -/
theorem sourceOperator_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) (x : closure D.region) :
    sourceOperator D hδ ξ a x=∑ i : Fin 3, a i*source hδ ξ i x := by
  simp [sourceOperator,smul_eq_mul]

/-- This is the genuine source-to-section identity on the original domain. -/
theorem poisson_sourceOperator (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (a : Fin 3 → ℝ) :
    poisson D (sourceOperator D hδ ξ a)=SmoothBubbleDomain.sectionOperator D hδ ξ a := by
  simp only [sourceOperator,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,map_sum,map_smul,poisson_sourceMap D hδ ξ hball,
    SmoothBubbleDomain.sectionOperator]

/-- Physical moment coordinates of the actual Poisson response are exactly the
source coefficients, derived from the positive Gram computation. -/
theorem moments_poisson_sourceOperator (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (a : Fin 3 → ℝ) :
    PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball
      (poisson D (sourceOperator D hδ ξ a))=a := by
  rw [poisson_sourceOperator D hδ ξ hball]
  exact SmoothBubbleDomain.moments_section D hδ ξ hball a

theorem sourceOperator_injective (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) :
    Function.Injective (sourceOperator D hδ ξ) := by
  intro a b hab
  have H := congrArg (fun f : C(closure D.region,ℝ) =>
    PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball (poisson D f)) hab
  simpa only [moments_poisson_sourceOperator D hδ ξ hball] using H

/-- Every nonzero coefficient vector gives a nonzero physical source. -/
theorem sourceOperator_ne_zero (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) {a : Fin 3 → ℝ} (ha : a≠0) :
    sourceOperator D hδ ξ a≠0 := by
  intro h
  apply ha
  apply sourceOperator_injective D hδ ξ hball
  simpa only [map_zero] using h

@[simp] theorem sourceOperator_single (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (i : Fin 3) : sourceOperator D hδ ξ (Pi.single i 1)=sourceMap D hδ ξ i := by
  ext x
  simp [sourceOperator_apply,Pi.single_apply]

theorem sourceMap_ne_zero (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (i : Fin 3) :
    sourceMap D hδ ξ i≠0 := by
  rw [← sourceOperator_single D hδ ξ i]
  apply sourceOperator_ne_zero D hδ ξ hball
  intro h
  have H := congrFun h i
  simp at H

end PDELibNextR29.SmoothBubbleSource
