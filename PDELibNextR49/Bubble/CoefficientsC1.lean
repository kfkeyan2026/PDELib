import PDELibNextR45.Bubble.NonlinearBlock
import PDELibNextR45.Bubble.PhysicalEquationCore
import PDELibNextR25.Bubble.HarmonicDiagonalC1

/-!
# C¹ of original physical coefficients and total-field reconstruction

Original private PDELib R49 proofs by OpenAI Codex (contributor data_r49).
These are exact compositions of the accepted bubble density, original Poisson
background and physical exponential coefficient. The fixed Poisson map gives
the genuine zero-trace background. No alternative PDE or supplied regularity
of an unknown family is used. The matching load uses the actual moving
harmonic diagonal. Preserve inherited PDELib, DifferentialGeometry, Mathlib
source and author notices. Personal research only; no external publication.
-/
noncomputable section
open Set Metric
open scoped ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR49.CoefficientsC1
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR45.PhysicalCoefficients (background coefficient)
open PDELibNextR28.BubblePotentialParameters (potential)

abbrev Geometry := ℝ × ℂ
abbrev Parameter := Geometry × ℝ
local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Positive-scale background regularity in the actual uniform norm. -/
theorem background_contDiffOn (D : Domain) (n : ℕ∞ω) :
    ContDiffOn ℝ n (background D) {p : Geometry | 0<p.1} :=
  fun _ hp => (PDELibNextR45.PhysicalCoefficients.background_contDiffAt D n hp).contDiffWithinAt

/-- Actual physical coefficient, jointly in scale, centre and physical load. -/
theorem coefficient_contDiffAt (D : Domain) {q : Parameter} (hq : 0<q.1.1) :
    ContDiffAt ℝ 1 (fun r : Parameter => coefficient D r.1 r.2) q := by
  change ContDiffAt ℝ 1 (fun r : Parameter => r.2 •
    PDELibNextR38.DetunedStability.expMap D (background D r.1)) q
  exact contDiffAt_snd.smul ((PDELibNextR45.NonlinearBlock.expMap_contDiff D).contDiffAt.comp q
    ((PDELibNextR45.PhysicalCoefficients.background_contDiffAt D 1 hq).comp q contDiffAt_fst))

theorem coefficient_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (fun q : Parameter => coefficient D q.1 q.2) {q | 0<q.1.1} :=
  fun _ hq => (coefficient_contDiffAt D hq).contDiffWithinAt

/-- The genuine background in the fixed zero-boundary Banach space. -/
def backgroundZeroTrace (D : Domain) (p : Geometry) : zeroTrace D :=
  poissonZeroTrace D (potential D p)

theorem backgroundZeroTrace_coe (D : Domain) (p : Geometry) :
    (backgroundZeroTrace D p : C(closure D.region,ℝ)) = background D p := rfl

theorem backgroundZeroTrace_contDiffAt (D : Domain) (n : ℕ∞ω)
    {p : Geometry} (hp : 0<p.1) : ContDiffAt ℝ n (backgroundZeroTrace D) p :=
  (poissonZeroTrace D).contDiff.contDiffAt.comp p
    (PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D n hp)

theorem backgroundZeroTrace_contDiffOn (D : Domain) (n : ℕ∞ω) :
    ContDiffOn ℝ n (backgroundZeroTrace D) {p : Geometry | 0<p.1} :=
  fun _ hp => (backgroundZeroTrace_contDiffAt D n hp).contDiffWithinAt

/-- Reconstruction with the original Poisson background, not a new chosen field. -/
def total (D : Domain) (p : Geometry) (u : zeroTrace D) : zeroTrace D :=
  backgroundZeroTrace D p + u

theorem total_contDiffAt (D : Domain) (n : ℕ∞ω) {q : Geometry × zeroTrace D}
    (hq : 0<q.1.1) : ContDiffAt ℝ n (fun r : Geometry × zeroTrace D => total D r.1 r.2) q :=
  ((backgroundZeroTrace_contDiffAt D n hq).comp q contDiffAt_fst).add contDiffAt_snd

theorem total_contDiffOn (D : Domain) (n : ℕ∞ω) :
    ContDiffOn ℝ n (fun q : Geometry × zeroTrace D => total D q.1 q.2) {q | 0<q.1.1} :=
  fun _ hq => (total_contDiffAt D n hq).contDiffWithinAt

/-- Exact reconstruction of every original admissible total field. -/
theorem total_eq_original (D : Domain)
    (p : PDELibNextR28.BubbleMomentOperatorParameters.AdmissibleParameter D) (u : zeroTrace D) :
    total D p.val.val u = PDELibNextR45.PhysicalEquation.total D p u := rfl

/-- Genuine scale-centre C¹ of the original harmonic matching coefficient. -/
theorem matchingLoad_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (fun p : Geometry => PDELibNextR7.MovingProjection.matchingLoad D (p.1^2) p.2)
      {p | p.2∈D.region} := by
  have hd : ContDiffOn ℝ 1 (fun p : Geometry => PDELibNextR24.HarmonicDiagonal.diagonal D p.2)
      {p | p.2∈D.region} :=
    (PDELibNextR25.HarmonicDiagonalC1.diagonal_contDiffOn_one D).comp
      contDiffOn_snd (fun _ h => h)
  exact ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul hd.neg.exp)

end PDELibNextR49.CoefficientsC1
