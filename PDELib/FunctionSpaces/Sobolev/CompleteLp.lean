module

public import PDELib.FunctionSpaces.Sobolev.Complete
public import Mathlib.MeasureTheory.Function.Holder

/-! Complete first-order Sobolev graph spaces for every `1 ≤ p ≤ ∞`.

The conjugate-exponent argument and compact-test integrability proofs adapt
qinz1yang/differential-geometry, Euclidean/WeakDerivative/Closedness.lean,
commit fd2f07fba4c6c102ba626c59153ad98da8f0d442 (Apache-2.0).
Mathlib's proved continuous Hölder pairing turns the weak identities into
closed kernels. Both endpoints are included: p=1 pairs with infinity, and
p=infinity with 1. The norm is the maximum component graph norm.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

/-- The extended-real Hölder conjugate, including both endpoints. -/
def conjugateExponent (p : ℝ≥0∞) : ℝ≥0∞ := (1 - p⁻¹)⁻¹

theorem conjugateExponent_inv_add_inv (p : ℝ≥0∞) (hp : 1 ≤ p) :
    p⁻¹ + (conjugateExponent p)⁻¹ = 1 := by
  unfold conjugateExponent
  have h_inv_le_one : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  rw [inv_inv]
  exact add_tsub_cancel_of_le h_inv_le_one

instance conjugateExponent_holder (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ENNReal.HolderConjugate p (conjugateExponent p) where
  inv_add_inv_eq_inv := by
    simp only [inv_one]
    exact conjugateExponent_inv_add_inv p (Fact.out : 1 ≤ p)

instance conjugateExponent_one_le (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (1 ≤ conjugateExponent p) :=
  ⟨ENNReal.HolderConjugate.one_le (conjugateExponent p) p⟩

@[simp] theorem conjugateExponent_one : conjugateExponent 1 = ∞ := by simp [conjugateExponent]
@[simp] theorem conjugateExponent_top : conjugateExponent ∞ = 1 := by simp [conjugateExponent]

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual scalar Lp quotient on the domain. -/
abbrev DomainLp (p : ℝ≥0∞) (Ω : Set E) := Lp ℝ p (volume.restrict Ω)

abbrev W1pAmbient (p : ℝ≥0∞) (Ω : Set E) := DomainLp p Ω × (Fin d → DomainLp p Ω)

namespace H1Test
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The compact test belongs to every Lq, including q=infinity. -/
theorem memLp_exponent (φ : H1Test Ω) (q : ℝ≥0∞) : MemLp φ.toFun q (volume.restrict Ω) :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact).restrict _

theorem partial_memLp_exponent (φ : H1Test Ω) (i : Fin d) (q : ℝ≥0∞) :
    MemLp (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1))
      q (volume.restrict Ω) := by
  have hcont : Continuous (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) :=
    (φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcpt : HasCompactSupport
      (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) :=
    φ.compact.fderiv_apply (𝕜 := ℝ) _
  exact (hcont.memLp_of_hasCompactSupport hcpt).restrict _

end H1Test

/-- The integral against an actual Lq test as a continuous functional on Lp. -/
def lpTestPairing (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set E}
    {φ : E → ℝ} (hφ : MemLp φ (conjugateExponent p) (volume.restrict Ω)) :
    DomainLp p Ω →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) p
    (conjugateExponent p)).flip (hφ.toLp φ)

theorem lpTestPairing_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set E}
    {φ : E → ℝ} (hφ : MemLp φ (conjugateExponent p) (volume.restrict Ω))
    (u : DomainLp p Ω) : lpTestPairing p hφ u = ∫ x in Ω, u x * φ x := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) p
    (conjugateExponent p) u (hφ.toLp φ) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.mul_apply', hx]

/-- One genuine continuous integration-by-parts constraint. -/
def w1pTestFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E)
    (i : Fin d) (φ : H1Test Ω) : W1pAmbient p Ω →L[ℝ] ℝ :=
  (lpTestPairing p (φ.partial_memLp_exponent i (conjugateExponent p))).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    (lpTestPairing p (φ.memLp_exponent (conjugateExponent p))).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem w1pTestFunctional_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E)
    (i : Fin d) (φ : H1Test Ω) (u : W1pAmbient p Ω) :
    w1pTestFunctional p Ω i φ u =
      (∫ x in Ω, u.1 x * (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) +
      ∫ x in Ω, u.2 i x * φ.toFun x := by
  change lpTestPairing p (φ.partial_memLp_exponent i (conjugateExponent p)) u.1 +
    lpTestPairing p (φ.memLp_exponent (conjugateExponent p)) (u.2 i) = _
  rw [lpTestPairing_apply, lpTestPairing_apply]

/-- The actual Lp weak derivative graph. -/
def w1pGraph (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) : Submodule ℝ (W1pAmbient p Ω) :=
  ⨅ (i : Fin d) (φ : H1Test Ω), (w1pTestFunctional p Ω i φ).ker

theorem mem_w1pGraph_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} (u : W1pAmbient p Ω) :
    u ∈ w1pGraph p Ω ↔ ∀ i : Fin d, WeakPartialIdentity i (u.2 i) u.1 Ω := by
  simp only [w1pGraph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h i φ hs hc hsub
    have hh := h i ⟨φ, hs, hc, hsub⟩
    rw [w1pTestFunctional_apply] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · intro h i φ
    rw [w1pTestFunctional_apply, h i φ.toFun φ.smooth φ.compact φ.support_subset]
    exact neg_add_cancel _

theorem isClosed_w1pGraph (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) :
    IsClosed (w1pGraph p Ω : Set (W1pAmbient p Ω)) := by
  simp only [w1pGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ =>
    (w1pTestFunctional p Ω i φ).isClosed_ker

/-- Complete real first-order Sobolev classes for 1<=p<=infinity, in max graph norm. -/
abbrev W1p (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) := ↥(w1pGraph p Ω)

instance W1p.completeSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) : CompleteSpace (W1p p Ω) :=
  (isClosed_w1pGraph p Ω).isComplete.completeSpace_coe

namespace W1p
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ (Fin d))}

def toLp : W1p p Ω →L[ℝ] DomainLp p Ω :=
  (ContinuousLinearMap.fst ℝ _ _).comp (w1pGraph p Ω).subtypeL

def partialLp (i : Fin d) : W1p p Ω →L[ℝ] DomainLp p Ω :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (w1pGraph p Ω).subtypeL

theorem weakPartialIdentity (u : W1p p Ω) (i : Fin d) :
    WeakPartialIdentity i (partialLp i u) (toLp u) Ω :=
  (mem_w1pGraph_iff u.val).mp u.property i

/-- A canonical representative witness with actual derivative coordinates. -/
def toWitness (u : W1p p Ω) : W1pWitness p (toLp u) Ω where
  one_le := Fact.out
  memLp := Lp.memLp _
  weakGrad := fun x => WithLp.toLp 2 (fun i : Fin d => partialLp i u x)
  weakGrad_component_memLp := fun i => Lp.memLp (partialLp i u)
  isWeakGrad := u.weakPartialIdentity

theorem memW1p (u : W1p p Ω) : MemW1p p (toLp u) Ω := u.toWitness.memW1p

theorem toLp_injective (hΩ : IsOpen Ω) : Function.Injective (toLp (p := p) (Ω := Ω)) := by
  intro u v huv
  apply Subtype.ext
  apply Prod.ext huv
  funext i
  apply Lp.ext
  have hv : WeakPartialIdentity i (partialLp i v) (toLp u) Ω := by
    rw [huv]
    exact v.weakPartialIdentity i
  exact (u.weakPartialIdentity i).ae_eq hΩ hv
    ((Lp.memLp (partialLp i u)).locallyIntegrable (Fact.out : 1 ≤ p))
    ((Lp.memLp (partialLp i v)).locallyIntegrable (Fact.out : 1 ≤ p))

theorem norm_toLp_le (u : W1p p Ω) : ‖toLp u‖ ≤ ‖u‖ := norm_fst_le u.val

theorem norm_partialLp_le (u : W1p p Ω) (i : Fin d) : ‖partialLp i u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.val.2 i).trans (norm_snd_le u.val)

theorem norm_eq_max (u : W1p p Ω) :
    ‖u‖ = max ‖toLp u‖ ‖fun i : Fin d => partialLp i u‖ := rfl

theorem ext_ae (hΩ : IsOpen Ω) {u v : W1p p Ω}
    (h : toLp u =ᵐ[volume.restrict Ω] toLp v) : u = v := toLp_injective hΩ (Lp.ext h)

end W1p

def W1pWitness.toW1p {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} {f : E → ℝ}
    (w : W1pWitness p f Ω) : W1p p Ω :=
  ⟨(w.memLp.toLp f, fun i => (w.weakGrad_component_memLp i).toLp _), by
    apply (mem_w1pGraph_iff _).mpr
    intro i
    exact (w.isWeakGrad i).congr_ae w.memLp.coeFn_toLp.symm
      (w.weakGrad_component_memLp i).coeFn_toLp.symm⟩

theorem W1pWitness.toW1p_toLp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} {f : E → ℝ}
    (w : W1pWitness p f Ω) : W1p.toLp w.toW1p =ᵐ[volume.restrict Ω] f := w.memLp.coeFn_toLp

theorem W1pWitness.toW1p_partialLp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} {f : E → ℝ}
    (w : W1pWitness p f Ω) (i : Fin d) :
    W1p.partialLp i w.toW1p =ᵐ[volume.restrict Ω] (fun x => w.weakGrad x i) :=
  (w.weakGrad_component_memLp i).coeFn_toLp

theorem memW1p_iff_exists_W1p {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} {f : E → ℝ} :
    MemW1p p f Ω ↔ ∃ u : W1p p Ω, W1p.toLp u =ᵐ[volume.restrict Ω] f := by
  constructor
  · intro hf
    exact ⟨hf.someWitness.toW1p, hf.someWitness.toW1p_toLp_ae⟩
  · rintro ⟨u, hu⟩
    exact (memW1p_congr_ae hu).mp u.memW1p

namespace W1p
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {f g : EuclideanSpace ℝ (Fin d) → ℝ}

def ofMemW1p (hf : MemW1p p f Ω) : W1p p Ω := hf.someWitness.toW1p

theorem ofMemW1p_toLp_ae (hf : MemW1p p f Ω) :
    toLp (ofMemW1p hf) =ᵐ[volume.restrict Ω] f := hf.someWitness.toW1p_toLp_ae

theorem ofMemW1p_eq_of_ae (hΩ : IsOpen Ω) (hf : MemW1p p f Ω) (hg : MemW1p p g Ω)
    (hfg : f =ᵐ[volume.restrict Ω] g) : ofMemW1p hf = ofMemW1p hg :=
  ext_ae hΩ ((ofMemW1p_toLp_ae hf).trans (hfg.trans (ofMemW1p_toLp_ae hg).symm))

theorem ofMemW1p_memW1p (hΩ : IsOpen Ω) (u : W1p p Ω) : ofMemW1p u.memW1p = u :=
  ext_ae hΩ (ofMemW1p_toLp_ae u.memW1p)

end W1p

end PDELib.FunctionSpaces.Sobolev
