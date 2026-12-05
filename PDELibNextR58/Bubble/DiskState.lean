import PDELibNextR58.Bubble.DiskProjection
import PDELibNextR54.Bubble.ReducedRemainder

/-!
# Exact centred disk state and its nonempty admissible physical-load path

Original private PDELib R58 proofs by OpenAI Codex (contributor state_r58).
The original Perron projection is used without replacing the PDE or its moments.
The actual coefficient equals the original bubble potential at the exact radial
load, so the correction and all three multipliers vanish. The open load band is
proved on an explicit positive interval, not assumed. The existing radial disk
formula is credited to PDELibBubble.Disk; all inherited PDELib, Mathlib and
DifferentialGeometry authors, sources and licenses are retained.
Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR58.DiskState
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45
open PDELibNextR46.SelectedFamily
open PDELibNextR40R.PhysicalLoadCalculus
open PDELibNextR53.SelectedPairing (detuning)
open PDELibNextR54.ReducedRemainder (bareDefect source increment)
open PDELibNextR38.DetunedStability (expMap)
open DiskProjection (domain)

local instance : NormedAddCommGroup C(closure domain.region,ℝ) := inferInstance
local instance : NormedSpace ℝ C(closure domain.region,ℝ) := inferInstance
local instance : NormedAddCommGroup (zeroTrace domain) := inferInstance
local instance : NormedSpace ℝ (zeroTrace domain) := inferInstance

/-- The physical load is strictly positive at every positive scale. -/
theorem load_pos {δ : ℝ} (hδ : 0<δ) : 0<PDELibBubble.Disk.load (δ^2) := by
  unfold PDELibBubble.Disk.load
  positivity

/-- Exact equality in the original Banach space of continuous fields. -/
theorem coefficient_eq {δ : ℝ} (hδ : 0<δ) :
    PhysicalCoefficients.coefficient domain (δ,0) (PDELibBubble.Disk.load (δ^2)) =
      PDELibNextR28.BubblePotentialParameters.potential domain (δ,0) := by
  ext z
  rw [PhysicalCoefficients.coefficient_apply domain hδ (by norm_num : (0:ℝ)<1)
    DiskProjection.separated,DiskProjection.source_eq (sq_pos_of_pos hδ) z.property,
    PDELibNextR28.BubblePotentialParameters.potential_apply domain hδ]
  rfl

/-- Original physical parameter, including the original support condition. -/
def parameter {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region) :
    PhysicalEquation.Parameter domain :=
  (⟨⟨(δ,0),hδ⟩,hball⟩,PDELibBubble.Disk.load (δ^2))

/-- The actual zero-correction defect vanishes at this physical load. -/
theorem bareDefect_zero {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region) :
    bareDefect domain (parameter hδ hball)=0 := by
  change PDELibNextR28.BubblePotentialParameters.potential domain (δ,0)-
    PhysicalCoefficients.coefficient domain (δ,0) (PDELibBubble.Disk.load (δ^2))=0
  rw [coefficient_eq hδ,sub_self]

private theorem expMap_zero : expMap domain 0=1 := by
  ext z
  change Real.exp 0=1
  exact Real.exp_zero

/-- The correction source is zero in the actual original field space. -/
theorem source_zero {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region) :
    source domain (parameter hδ hball) 0=0 := by
  simp only [source,parameter,Prod.fst_zero,Submodule.coe_zero,expMap_zero,mul_one,
    mul_zero,coefficient_eq hδ,sub_self]

/-- Zero correction and zero multipliers solve the original weak PDE and moments. -/
theorem isState_zero {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region) :
    PhysicalBranch.IsState domain (parameter hδ hball) 0 := by
  apply (PhysicalBranch.isState_iff_map domain _ _).mpr
  simp only [NonlinearBlock.map_apply,PhysicalEquation.parameter,parameter,
    Prod.fst_zero,Prod.snd_zero,expMap_zero,mul_one,coefficient_eq hδ,sub_self,
    map_zero,Prod.mk_zero_zero]

/-- Exact logarithmic detuning of the explicit disk load. -/
def sigma (δ : ℝ) : ℝ := -2*Real.log (1+δ^2)

/-- The actual detuned load equals the radial physical load exactly. -/
theorem load_sigma (δ : ℝ) :
    PDELibNextR38.DetunedData.load domain δ 0 (sigma δ)=
      PDELibBubble.Disk.load (δ^2) := by
  have he : Real.exp (sigma δ) = ((1+δ^2)^2)⁻¹ := by
    rw [sigma,show -2*Real.log (1+δ^2)=-(Real.log (1+δ^2)+Real.log (1+δ^2)) by ring,
      Real.exp_neg,Real.exp_add,Real.exp_log (by positivity : 0<1+δ^2)]
    simp [pow_two]
  rw [PDELibNextR38.DetunedData.load,DiskProjection.matchingLoad_eq,he]
  rfl

/-- No unspecified load-coordinate equality is supplied as an input. -/
theorem detuning_eq {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region) :
    detuning domain (parameter hδ hball)=sigma δ := by
  change logLoad (matchingLoad domain (δ^2) 0) (PDELibBubble.Disk.load (δ^2))=sigma δ
  rw [←load_sigma δ,PDELibNextR38.DetunedData.load]
  exact logLoad_load (matchingLoad_positive (sq_pos_of_pos hδ) domain 0) _

/-- The exact detuning is quadratically small, including its sign. -/
theorem abs_sigma_le (δ : ℝ) : |sigma δ|≤2*δ^2 := by
  have hn : 0≤Real.log (1+δ^2) := Real.log_nonneg (by nlinarith [sq_nonneg δ])
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0<1+δ^2)
  rw [sigma,abs_of_nonpos (by nlinarith)]
  nlinarith

/-- A single explicit scale bound enforces the scale, support and load restrictions. -/
def threshold (M δ₀ : ℝ) : ℝ := min δ₀ (min (1/(2*Real.exp 1)) (M/2))

theorem threshold_pos {M δ₀ : ℝ} (hM : 0<M) (hδ₀ : 0<δ₀) :
    0<threshold M δ₀ := by
  unfold threshold
  positivity

/-- The original physical source support lies strictly within the actual disk. -/
theorem support {M δ₀ δ : ℝ} (hsmall : δ<threshold M δ₀) :
    closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region := by
  rw [DiskProjection.domain_region]
  apply closedBall_subset_ball
  have hδ : δ<1/(2*Real.exp 1) := hsmall.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have h := (lt_div_iff₀ (by positivity : 0<2*Real.exp 1)).mp hδ
  nlinarith

/-- Every scale in the explicit nonempty interval enters the original open band. -/
theorem parameter_admissible {M δ₀ δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region)
    (hsmall : δ<threshold M δ₀) :
    parameter hδ hball∈AdmissibleSet domain (1/2) M δ₀ := by
  have hscale : δ<δ₀ := hsmall.trans_le (min_le_left _ _)
  have hMδ : δ<M/2 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have habs : |sigma δ|<M*δ := (abs_sigma_le δ).trans_lt (by nlinarith)
  have hlog : logLoad (matchingLoad domain (δ^2) 0)
      (PDELibBubble.Disk.load (δ^2))=sigma δ := detuning_eq hδ hball
  have hband := (abs_logLoad_lt_iff
    (matchingLoad_positive (sq_pos_of_pos hδ) domain 0) (load_pos hδ) (M*δ)).mp
      (by rw [hlog]; exact habs)
  refine ⟨hscale,?_,hband⟩
  change ball (0:ℂ) (1/2)⊆domain.region
  rw [DiskProjection.domain_region]
  exact ball_subset_ball (by norm_num)

/-- The admissible interval is proved positive for every positive requested band
and scale cutoff, with the original support proof and original physical load. -/
theorem exists_admissible_interval {M δ₀ : ℝ} (hM : 0<M) (hδ₀ : 0<δ₀) :
    ∃ ε : ℝ,0<ε ∧ ∀δ : ℝ,∀hδ : 0<δ,δ<ε →
      ∃hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region,
        parameter hδ hball∈AdmissibleSet domain (1/2) M δ₀ := by
  refine ⟨threshold M δ₀,threshold_pos hM hδ₀,?_⟩
  intro δ hδ hsmall
  exact ⟨support hsmall,parameter_admissible hδ (support hsmall) hsmall⟩

end PDELibNextR58.DiskState
