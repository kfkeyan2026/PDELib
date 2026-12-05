module

public import PDELib.FunctionSpaces.Sobolev.Algebra
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A complete first-order Sobolev space as a closed weak-derivative graph.

`H1 Ω` consists of actual a.e. classes in `L²(Ω)` and their `d` weak partials.
Its norm is the maximum of the function norm and the component norms; it is an
equivalent graph norm, not the standard square-sum Hilbert norm. Completeness
is proved by writing each compact-test condition as a continuous linear kernel.
No abstract completion, completeness hypothesis, or zero boundary trace is used.

The two compact-test `MemLp` lemmas are adapted from qinz1yang/differential-geometry,
`Analysis/Sobolev/Euclidean/WeakDerivative/Closedness.lean` (Apache-2.0).
The L² graph construction and representative bridges are newly authored here.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual scalar `L²` quotient on the domain, with Lebesgue measure. -/
abbrev DomainL2 (Ω : Set E) := Lp ℝ 2 (volume.restrict Ω)

/-- A function and its coordinate derivative classes, equipped with the max norm. -/
abbrev H1Ambient (Ω : Set E) := DomainL2 Ω × (Fin d → DomainL2 Ω)

/-- Smooth compactly supported tests whose support stays inside the domain. -/
structure H1Test (Ω : Set E) where
  toFun : E → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  compact : HasCompactSupport toFun
  support_subset : tsupport toFun ⊆ Ω

namespace H1Test
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- DG's compact-test integrability lemma, specialized to L². -/
theorem memLp (φ : H1Test Ω) : MemLp φ.toFun 2 (volume.restrict Ω) :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact).restrict _

/-- DG's derivative-of-a-compact-test integrability lemma, specialized to L². -/
theorem partial_memLp (φ : H1Test Ω) (i : Fin d) :
    MemLp (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1))
      2 (volume.restrict Ω) := by
  have hcont : Continuous (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) :=
    (φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcpt : HasCompactSupport
      (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) :=
    φ.compact.fderiv_apply (𝕜 := ℝ) _
  exact (hcont.memLp_of_hasCompactSupport hcpt).restrict _

def toL2 (φ : H1Test Ω) : DomainL2 Ω := φ.memLp.toLp φ.toFun

def partialL2 (φ : H1Test Ω) (i : Fin d) : DomainL2 Ω :=
  (φ.partial_memLp i).toLp _

end H1Test

/-- The continuous functional encoding one integration-by-parts constraint. -/
def h1TestFunctional (Ω : Set E) (i : Fin d) (φ : H1Test Ω) : H1Ambient Ω →L[ℝ] ℝ :=
  (innerSL ℝ (φ.partialL2 i)).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ φ.toL2).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem inner_toL2_eq_integral {Ω : Set E} {φ : E → ℝ}
    (hφ : MemLp φ 2 (volume.restrict Ω)) (u : DomainL2 Ω) :
    inner ℝ (hφ.toLp φ) u = ∫ x in Ω, u x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]

theorem h1TestFunctional_apply (Ω : Set E) (i : Fin d) (φ : H1Test Ω)
    (u : H1Ambient Ω) :
    h1TestFunctional Ω i φ u =
      (∫ x in Ω, u.1 x * (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) +
      ∫ x in Ω, u.2 i x * φ.toFun x := by
  change inner ℝ ((φ.partial_memLp i).toLp _) u.1 +
    inner ℝ (φ.memLp.toLp _) (u.2 i) = _
  rw [inner_toL2_eq_integral, inner_toL2_eq_integral]

/-- The weak-derivative graph is the intersection of all compact-test kernels. -/
def h1Graph (Ω : Set E) : Submodule ℝ (H1Ambient Ω) :=
  ⨅ (i : Fin d) (φ : H1Test Ω), (h1TestFunctional Ω i φ).ker

theorem mem_h1Graph_iff {Ω : Set E} (u : H1Ambient Ω) :
    u ∈ h1Graph Ω ↔ ∀ i : Fin d, WeakPartialIdentity i (u.2 i) u.1 Ω := by
  simp only [h1Graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h i φ hs hc hsub
    have hh := h i ⟨φ, hs, hc, hsub⟩
    rw [h1TestFunctional_apply] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · intro h i φ
    rw [h1TestFunctional_apply, h i φ.toFun φ.smooth φ.compact φ.support_subset]
    exact neg_add_cancel _

theorem isClosed_h1Graph (Ω : Set E) : IsClosed (h1Graph Ω : Set (H1Ambient Ω)) := by
  simp only [h1Graph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ =>
    (h1TestFunctional Ω i φ).isClosed_ker

/-- Sobolev `H¹` as an actual a.e. quotient graph with its equivalent max graph norm. -/
abbrev H1 (Ω : Set E) := ↥(h1Graph Ω)

instance H1.completeSpace (Ω : Set E) : CompleteSpace (H1 Ω) :=
  (isClosed_h1Graph Ω).isComplete.completeSpace_coe

namespace H1
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Forget the weak derivative classes. -/
def toL2 : H1 Ω →L[ℝ] DomainL2 Ω :=
  (ContinuousLinearMap.fst ℝ _ _).comp (h1Graph Ω).subtypeL

/-- The actual weak partial derivative as an `L²` a.e. class. -/
def partialL2 (i : Fin d) : H1 Ω →L[ℝ] DomainL2 Ω :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (h1Graph Ω).subtypeL

theorem weakPartialIdentity (u : H1 Ω) (i : Fin d) :
    WeakPartialIdentity i (partialL2 i u) (toL2 u) Ω :=
  (mem_h1Graph_iff u.val).mp u.property i

/-- Every graph element has a genuine first-order Sobolev representative. -/
theorem memH1 (u : H1 Ω) : MemH1 (toL2 u) Ω := by
  apply memW1p_iff_components.mpr
  refine ⟨by norm_num, Lp.memLp (toL2 u), ?_⟩
  intro i
  exact ⟨partialL2 i u, Lp.memLp (partialL2 i u), u.weakPartialIdentity i⟩

/-- On an open domain the function class uniquely determines all weak partials. -/
theorem toL2_injective (hΩ : IsOpen Ω) : Function.Injective (toL2 (Ω := Ω)) := by
  intro u v huv
  apply Subtype.ext
  apply Prod.ext huv
  funext i
  apply Lp.ext
  have hv : WeakPartialIdentity i (partialL2 i v) (toL2 u) Ω := by
    rw [huv]
    exact v.weakPartialIdentity i
  exact (u.weakPartialIdentity i).ae_eq hΩ hv
    ((Lp.memLp (partialL2 i u)).locallyIntegrable (by norm_num))
    ((Lp.memLp (partialL2 i v)).locallyIntegrable (by norm_num))

theorem norm_toL2_le (u : H1 Ω) : ‖toL2 u‖ ≤ ‖u‖ :=
  norm_fst_le u.val

theorem norm_partialL2_le (u : H1 Ω) (i : Fin d) : ‖partialL2 i u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.val.2 i).trans (norm_snd_le u.val)

/-- The chosen complete norm is exactly the maximum component graph norm. -/
theorem norm_eq_max (u : H1 Ω) :
    ‖u‖ = max ‖toL2 u‖ ‖fun i : Fin d => partialL2 i u‖ := rfl

/-- Equality of Sobolev elements is equality a.e. of their function representatives. -/
theorem ext_ae (hΩ : IsOpen Ω) {u v : H1 Ω}
    (h : toL2 u =ᵐ[volume.restrict Ω] toL2 v) : u = v :=
  toL2_injective hΩ (Lp.ext h)

end H1

/-- Pass from a function-level witness to its actual a.e. quotient graph. -/
def W1pWitness.toH1 {Ω : Set E} {f : E → ℝ} (w : W1pWitness 2 f Ω) : H1 Ω :=
  ⟨(w.memLp.toLp f, fun i => (w.weakGrad_component_memLp i).toLp _), by
    apply (mem_h1Graph_iff _).mpr
    intro i
    exact (w.isWeakGrad i).congr_ae w.memLp.coeFn_toLp.symm
      (w.weakGrad_component_memLp i).coeFn_toLp.symm⟩

theorem W1pWitness.toH1_toL2_ae {Ω : Set E} {f : E → ℝ} (w : W1pWitness 2 f Ω) :
    H1.toL2 w.toH1 =ᵐ[volume.restrict Ω] f := w.memLp.coeFn_toLp

theorem W1pWitness.toH1_partialL2_ae {Ω : Set E} {f : E → ℝ}
    (w : W1pWitness 2 f Ω) (i : Fin d) :
    H1.partialL2 i w.toH1 =ᵐ[volume.restrict Ω] (fun x => w.weakGrad x i) :=
  (w.weakGrad_component_memLp i).coeFn_toLp

/-- Exact correspondence with the existing representative interface. -/
theorem memH1_iff_exists_H1 {Ω : Set E} {f : E → ℝ} :
    MemH1 f Ω ↔ ∃ u : H1 Ω, H1.toL2 u =ᵐ[volume.restrict Ω] f := by
  constructor
  · intro hf
    exact ⟨hf.someWitness.toH1, hf.someWitness.toH1_toL2_ae⟩
  · rintro ⟨u, hu⟩
    exact (memW1p_congr_ae hu).mp u.memH1

namespace H1
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The canonical a.e. class associated with a Sobolev representative. -/
def ofMemH1 (hf : MemH1 f Ω) : H1 Ω := hf.someWitness.toH1

theorem ofMemH1_toL2_ae (hf : MemH1 f Ω) :
    toL2 (ofMemH1 hf) =ᵐ[volume.restrict Ω] f := hf.someWitness.toH1_toL2_ae

/-- Changing either the representative or its witness leaves the class unchanged. -/
theorem ofMemH1_eq_of_ae (hΩ : IsOpen Ω) (hf : MemH1 f Ω) (hg : MemH1 g Ω)
    (hfg : f =ᵐ[volume.restrict Ω] g) : ofMemH1 hf = ofMemH1 hg :=
  ext_ae hΩ ((ofMemH1_toL2_ae hf).trans (hfg.trans (ofMemH1_toL2_ae hg).symm))

/-- Converting a graph element to its representative and back is the identity. -/
theorem ofMemH1_memH1 (hΩ : IsOpen Ω) (u : H1 Ω) : ofMemH1 u.memH1 = u :=
  ext_ae hΩ (ofMemH1_toL2_ae u.memH1)

end H1

end PDELib.FunctionSpaces.Sobolev
