import PDELibNextR48.Bubble.KernelC1

/-!
# C¹ of the original physical moment operators in operator norm

Original private PDELib R48 proofs by OpenAI Codex (contributor kernel_c1ae_r48).
The actual L¹ kernel C¹ theorem is composed with the accepted fixed kernel-to-
dual map and the unchanged positive Gram constants. Finite products and the
fixed zero-trace inclusion give the original three-moment map in operator norm.
The ambient extension agrees exactly with every admissible original moment;
it does not change the physical tent or its normalization. No supplied C¹
assumption is imposed on a moment or a kernel. This file does not assert C¹ of
the nonlinear solution branch or estimates uniform at zero scale. Inherited
PDELib and Mathlib authors and notices are retained. Personal research only.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR48.MomentC1
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubbleMomentModes (gram)
open PDELibNextR47.MomentKernelDual (Field operator)
open KernelDerivativeData (Parameter kernel)

local instance fieldNormed (D : Domain) : NormedAddCommGroup (Field D) := inferInstance
local instance fieldSpace (D : Domain) : NormedSpace ℝ (Field D) := inferInstance
local instance traceNormed (D : Domain) :
    NormedAddCommGroup (PDELibNextR25.DomainPoissonOperator.zeroTrace D) := inferInstance
local instance traceSpace (D : Domain) :
    NormedSpace ℝ (PDELibNextR25.DomainPoissonOperator.zeroTrace D) := inferInstance

/-- Ambient moment extension, using the unchanged kernel and original Gram factor. -/
def moment (D : Domain) (i : Fin 3) (p : Parameter) : Field D →L[ℝ] ℝ :=
  (gram i)⁻¹ • operator D (kernel D i p)

/-- Genuine operator-norm C¹, derived from the actual L¹ kernel theorem. -/
theorem moment_contDiffOn (D : Domain) (i : Fin 3) :
    ContDiffOn ℝ 1 (moment D i) {p : Parameter | 0<p.1} := by
  change ContDiffOn ℝ 1 (fun p => (gram i)⁻¹ • operator D (kernel D i p)) _
  exact ((operator D).contDiff.comp_contDiffOn (KernelC1.kernel_contDiffOn D i)).const_smul _

/-- Exact identification with the original admitted R28 physical moment. -/
theorem moment_eq_original (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1)
    (hball : closedBall p.2 (2*(p.1*Real.exp 1))⊆D.region) :
    moment D i p = PDELibNextR28.BubbleMomentDomain.moment D hp p.2 hball i := by
  unfold moment
  rw [KernelDerivativeData.kernel_eq D i hp]
  exact (PDELibNextR47.MomentKernelDual.moment_eq_operator D hp p.2 hball i).symm

/-- All three original moment coordinates, in one continuous linear map. -/
def moments (D : Domain) (p : Parameter) : Field D →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i => moment D i p)

theorem moments_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (moments D) {p : Parameter | 0<p.1} := by
  change ContDiffOn ℝ 1 (fun p => ContinuousLinearMap.pi (fun i => moment D i p)) _
  exact (ContinuousLinearMap.piEquivL ℝ (Field D) (fun _ : Fin 3 => ℝ)).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr (moment_contDiffOn D))

theorem moments_eq_original (D : Domain) {p : Parameter} (hp : 0<p.1)
    (hball : closedBall p.2 (2*(p.1*Real.exp 1))⊆D.region) :
    moments D p = PDELibNextR28.BubbleMomentDomain.moments D hp p.2 hball := by
  ext u i
  exact congrArg (fun T : Field D →L[ℝ] ℝ => T u) (moment_eq_original D i hp hball)

/-- Restriction to the original fixed zero-Dirichlet trace Banach space. -/
def momentsZeroTrace (D : Domain) (p : Parameter) :
    PDELibNextR25.DomainPoissonOperator.zeroTrace D →L[ℝ] (Fin 3 → ℝ) :=
  (moments D p).comp (PDELibNextR25.DomainPoissonOperator.zeroTrace D).subtypeL

theorem momentsZeroTrace_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (momentsZeroTrace D) {p : Parameter | 0<p.1} :=
  (moments_contDiffOn D).clm_comp contDiffOn_const

theorem momentsZeroTrace_eq_original (D : Domain) {p : Parameter} (hp : 0<p.1)
    (hball : closedBall p.2 (2*(p.1*Real.exp 1))⊆D.region) :
    momentsZeroTrace D p =
      PDELibNextR28.BubbleMomentDomain.momentsZeroTrace D hp p.2 hball := by
  unfold momentsZeroTrace PDELibNextR28.BubbleMomentDomain.momentsZeroTrace
  rw [moments_eq_original D hp hball]

/-- A positive reference scale lies in a true open C¹ parameter neighbourhood. -/
theorem moment_contDiffAt (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ 1 (moment D i) p :=
  (moment_contDiffOn D i).contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)

theorem momentsZeroTrace_contDiffAt (D : Domain) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ 1 (momentsZeroTrace D) p :=
  (momentsZeroTrace_contDiffOn D).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)

end PDELibNextR48.MomentC1
