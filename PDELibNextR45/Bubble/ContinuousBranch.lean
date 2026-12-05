import PDELibNextR45.Bubble.NonlinearBlock
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Continuous physical parameter branches via smooth ambient operator data

Original private PDELib R45 proofs by OpenAI Codex (contributor parameter_solution_r45).
The original geometric moment and section operators are lifted to Banach-space
operator data. The implicit theorem is applied to these smooth ambient data,
then pulled back along the actual merely continuous geometric parameter map.
Thus no differentiability of the physical tent moments is assumed. The final
application retains the original nonlinear equation and local uniqueness.
Credits: Mathlib Analysis/Calculus/Implicit by Yury Kudryashov (2020), and
ImplicitFunction/ProdDomain by A Tucker (2025), both Apache-2.0;
all inherited PDELib/Mathlib authors and source notices retained. Private use.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PDELibNextR45.ContinuousBranch

/-- A smooth implicit equation can be pulled back along a merely continuous
parameter map. The resulting branch is continuous on a genuine open parameter
neighbourhood and uniquely solves the original equation near the base state. -/
theorem exists_continuous_pullback
    {A S P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [TopologicalSpace P]
    (F : A × S → S) (φ : P → A) (p₀ : P) (x₀ : S)
    (hφ : Continuous φ) (hF : ContDiffAt ℝ 1 F (φ p₀,x₀))
    (hI : ((fderiv ℝ F (φ p₀,x₀)).comp (ContinuousLinearMap.inr ℝ A S)).IsInvertible)
    (hzero : F (φ p₀,x₀)=0) :
    ∃ ψ : P → S, ψ p₀=x₀ ∧ ContinuousAt ψ p₀ ∧
      ∃ U : Set P, IsOpen U ∧ p₀∈U ∧ ContinuousOn ψ U ∧
        (∀ p∈U, F (φ p,ψ p)=0) ∧
        ∀ᶠ z in 𝓝 (p₀,x₀), F (φ z.1,z.2)=0 ↔ ψ z.1=z.2 := by
  have hn : (1 : ℕ∞ω)≠0 := by norm_num
  let hf := hF.hasStrictFDerivAt_fderiv hn
  let η : A → S := hf.implicitFunctionOfProdDomain hI
  let ψ : P → S := η ∘ φ
  have hη₀ : η (φ p₀)=x₀ :=
    (hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hI).self_of_nhds.mp rfl
  have hη : ContinuousAt η (φ p₀) :=
    (hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hI).continuousAt
  have hψ : ContinuousAt ψ p₀ := hη.comp hφ.continuousAt
  let dat := hf.implicitFunctionDataOfProdDomain hI
  have hpair : Continuous (fun p : P => (F (φ p₀,x₀),φ p)) :=
    continuous_const.prodMk hφ
  have htarget : ∀ᶠ p in 𝓝 p₀,
      (F (φ p₀,x₀),φ p) ∈ dat.toOpenPartialHomeomorph.target := by
    exact hpair.continuousAt.eventually
      (dat.toOpenPartialHomeomorph.open_target.mem_nhds
        dat.map_pt_mem_toOpenPartialHomeomorph_target)
  have hcont : ∀ᶠ p in 𝓝 p₀, ContinuousAt ψ p := by
    apply htarget.mono
    intro p hp
    change ContinuousAt (fun q : P =>
      (dat.toOpenPartialHomeomorph.symm (F (φ p₀,x₀),φ q)).2) p
    have hi : ContinuousAt (fun q : P =>
        dat.toOpenPartialHomeomorph.symm (F (φ p₀,x₀),φ q)) p :=
      ContinuousAt.comp (f := fun q : P => (F (φ p₀,x₀),φ q)) (x := p)
        (dat.toOpenPartialHomeomorph.continuousAt_symm hp) hpair.continuousAt
    exact hi.snd
  have heq : ∀ᶠ p in 𝓝 p₀, F (φ p,ψ p)=0 := by
    have H := hφ.continuousAt.eventually (hf.eventually_apply_implicitFunctionOfProdDomain hI)
    simpa only [hzero, ψ, η, Function.comp_def] using H
  have huniq : ∀ᶠ z in 𝓝 (p₀,x₀), F (φ z.1,z.2)=0 ↔ ψ z.1=z.2 := by
    have hmap : Continuous (fun z : P × S => (φ z.1,z.2)) :=
      (hφ.comp continuous_fst).prodMk continuous_snd
    have H := (hmap.continuousAt (x := (p₀,x₀))).eventually
      (hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hI)
    simpa only [hzero, ψ, η, Function.comp_def] using H
  obtain ⟨U,hU,hUopen,hU₀⟩ := mem_nhds_iff.mp (hcont.and heq)
  exact ⟨ψ,hη₀,hψ,U,hUopen,hU₀,
    fun p hp => (hU hp).1.continuousWithinAt,fun p hp => (hU hp).2,huniq⟩

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open NonlinearBlock

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- A continuous family of actual physical parameters has a local nonlinear
branch whenever the original reference equation and its actual state inverse
have been established. The physical moment parameters need only be continuous. -/
theorem exists_parameterized_branch (D : Domain) {P : Type*} [TopologicalSpace P]
    (z : P → Parameter D) (hz : Continuous z) (p₀ : P) (x₀ : State D)
    (hzero : NonlinearBlock.map D (z p₀) x₀=0)
    (hI : (PDELibNextR44.AmbientBlock.block D (z p₀).1.val.property
      (z p₀).1.val.val.2 (z p₀).1.property
      ((z p₀).2.1*PDELibNextR38.DetunedStability.expMap D (stateField D x₀))).IsInvertible) :
    ∃ ψ : P → State D, ψ p₀=x₀ ∧ ContinuousAt ψ p₀ ∧
      ∃ U : Set P, IsOpen U ∧ p₀∈U ∧ ContinuousOn ψ U ∧
        (∀ p∈U, NonlinearBlock.map D (z p) (ψ p)=0) ∧
        ∀ᶠ v in 𝓝 (p₀,x₀), NonlinearBlock.map D (z v.1) v.2=0 ↔ ψ v.1=v.2 := by
  have hi : ((fderiv ℝ (fun t : Data D × State D => ambientMap D t.1 t.2)
      (actualData D (z p₀),x₀)).comp
      (ContinuousLinearMap.inr ℝ (Data D) (State D))).IsInvertible := by
    rw [ambient_partial_fderiv,actual_ambientDerivative]
    exact hI
  exact exists_continuous_pullback
    (fun t : Data D × State D => ambientMap D t.1 t.2)
    (fun p => actualData D (z p)) p₀ x₀
    ((actualData_continuous D).comp hz) (ambientMap_contDiff D).contDiffAt hi hzero

/-- Scale, centre, coefficient and source move jointly in the original parameter
space. This is a local continuous nonlinear solution, not a claimed C1 branch
of the physical tent moments or a scale-uniform concentration theorem. -/
theorem exists_local_branch (D : Domain) (z₀ : Parameter D) (x₀ : State D)
    (hzero : NonlinearBlock.map D z₀ x₀=0)
    (hI : (PDELibNextR44.AmbientBlock.block D z₀.1.val.property z₀.1.val.val.2
      z₀.1.property (z₀.2.1*PDELibNextR38.DetunedStability.expMap D
        (stateField D x₀))).IsInvertible) :
    ∃ ψ : Parameter D → State D, ψ z₀=x₀ ∧ ContinuousAt ψ z₀ ∧
      ∃ U : Set (Parameter D), IsOpen U ∧ z₀∈U ∧ ContinuousOn ψ U ∧
        (∀ z∈U, NonlinearBlock.map D z (ψ z)=0) ∧
        ∀ᶠ v in 𝓝 (z₀,x₀), NonlinearBlock.map D v.1 v.2=0 ↔ ψ v.1=v.2 :=
  exists_parameterized_branch D id continuous_id z₀ x₀ hzero hI

end PDELibNextR45.ContinuousBranch
