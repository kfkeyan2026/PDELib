module

public import PDELib.FunctionSpaces.Sobolev.Complete
public import PDELib.FunctionSpaces.Sobolev.CompactDefinitions
public import Mathlib.Topology.Sequences

/-! The complete zero-boundary Sobolev space.

`H10 hΩ` is the closure in the actual complete `H1 Ω` graph norm of smooth
functions compactly supported inside `Ω`. We prove that this closure gives
exactly the explicit function/weak-gradient approximation in `MemH01`.
This definition does not assume a trace theorem or boundary regularity.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

namespace H1Test
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

def zero (Ω : Set E) : H1Test Ω where
  toFun := fun _ => 0
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  support_subset := by simp

def add (φ ψ : H1Test Ω) : H1Test Ω where
  toFun := φ.toFun + ψ.toFun
  smooth := φ.smooth.add ψ.smooth
  compact := φ.compact.add ψ.compact
  support_subset := (tsupport_add _ _).trans (union_subset φ.support_subset ψ.support_subset)

def smul (c : ℝ) (φ : H1Test Ω) : H1Test Ω where
  toFun := c • φ.toFun
  smooth := φ.smooth.const_smul c
  compact := φ.compact.comp_left (show c • (0 : ℝ) = 0 from smul_zero c)
  support_subset := (tsupport_smul_subset_right (fun _ : E => c) φ.toFun).trans φ.support_subset

def toH1 (hΩ : IsOpen Ω) (φ : H1Test Ω) : H1 Ω :=
  (W1pWitness.ofContDiffHasCompactSupport (p := 2) (by norm_num) hΩ
    φ.smooth φ.compact).toH1

theorem toH1_toL2_ae (hΩ : IsOpen Ω) (φ : H1Test Ω) :
    H1.toL2 (φ.toH1 hΩ) =ᵐ[volume.restrict Ω] φ.toFun :=
  W1pWitness.toH1_toL2_ae _

theorem toH1_partialL2_ae (hΩ : IsOpen Ω) (φ : H1Test Ω) (i : Fin d) :
    H1.partialL2 i (φ.toH1 hΩ) =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) :=
  W1pWitness.toH1_partialL2_ae _ i

theorem toH1_zero (hΩ : IsOpen Ω) : (zero Ω).toH1 hΩ = 0 := by
  apply H1.ext_ae hΩ
  rw [map_zero]
  exact (toH1_toL2_ae hΩ (zero Ω)).trans (Lp.coeFn_zero ℝ 2 _).symm

theorem toH1_add (hΩ : IsOpen Ω) (φ ψ : H1Test Ω) :
    (φ.add ψ).toH1 hΩ = φ.toH1 hΩ + ψ.toH1 hΩ := by
  apply H1.ext_ae hΩ
  rw [map_add]
  exact (toH1_toL2_ae hΩ (φ.add ψ)).trans
    ((Lp.coeFn_add _ _).trans ((φ.toH1_toL2_ae hΩ).add (ψ.toH1_toL2_ae hΩ))).symm

theorem toH1_smul (hΩ : IsOpen Ω) (c : ℝ) (φ : H1Test Ω) :
    (φ.smul c).toH1 hΩ = c • φ.toH1 hΩ := by
  apply H1.ext_ae hΩ
  rw [map_smul]
  exact (toH1_toL2_ae hΩ (φ.smul c)).trans
    ((Lp.coeFn_smul c _).trans ((φ.toH1_toL2_ae hΩ).const_smul c)).symm

end H1Test

/-- Smooth functions supported in the domain, viewed in the actual graph space. -/
def smoothH1Submodule {Ω : Set E} (hΩ : IsOpen Ω) : Submodule ℝ (H1 Ω) where
  carrier := {u | ∃ φ : H1Test Ω, φ.toH1 hΩ = u}
  zero_mem' := ⟨H1Test.zero Ω, H1Test.toH1_zero hΩ⟩
  add_mem' := by
    rintro u v ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.add ψ, φ.toH1_add hΩ ψ⟩
  smul_mem' := by
    rintro c u ⟨φ, rfl⟩
    exact ⟨φ.smul c, φ.toH1_smul hΩ c⟩

/-- `H¹₀` is a closed subspace of the complete Sobolev graph space. -/
abbrev H10 {Ω : Set E} (hΩ : IsOpen Ω) := ↥(smoothH1Submodule hΩ).topologicalClosure

instance H10.completeSpace {Ω : Set E} (hΩ : IsOpen Ω) : CompleteSpace (H10 hΩ) :=
  (smoothH1Submodule hΩ).isClosed_topologicalClosure.isComplete.completeSpace_coe

namespace H10
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)

def toH1 : H10 hΩ →L[ℝ] H1 Ω := (smoothH1Submodule hΩ).topologicalClosure.subtypeL

def toL2 : H10 hΩ →L[ℝ] DomainL2 Ω := H1.toL2.comp (toH1 hΩ)

theorem norm_toL2_le (u : H10 hΩ) : ‖toL2 hΩ u‖ ≤ ‖u‖ := H1.norm_toL2_le u.val

theorem norm_partialL2_le (u : H10 hΩ) (i : Fin d) :
    ‖H1.partialL2 i (toH1 hΩ u)‖ ≤ ‖u‖ := H1.norm_partialL2_le u.val i

/-- The defining closure produces a genuine sequence of compact smooth tests. -/
theorem exists_smooth_approx (u : H10 hΩ) :
    ∃ φ : ℕ → H1Test Ω, Tendsto (fun n => (φ n).toH1 hΩ) atTop (𝓝 u.val) := by
  have hu : u.val ∈ closure (smoothH1Submodule hΩ : Set (H1 Ω)) := u.property
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ using hv
  exact ⟨φ, by simpa only [hφ] using hlim⟩

end H10

private theorem tendsto_L2_iff_representatives {Ω : Set E}
    (u : ℕ → DomainL2 Ω) (v : DomainL2 Ω) (f : ℕ → E → ℝ) (g : E → ℝ)
    (hf : ∀ n, u n =ᵐ[volume.restrict Ω] f n) (hg : v =ᵐ[volume.restrict Ω] g) :
    Tendsto u atTop (𝓝 v) ↔
      Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact Filter.tendsto_congr (fun n => eLpNorm_congr_ae ((hf n).sub hg))

/-- Norm convergence in `H1` is simultaneous L² convergence of the function
and all coordinate weak partial derivatives. -/
theorem H1.tendsto_iff {Ω : Set E} (u : ℕ → H1 Ω) (v : H1 Ω) :
    Tendsto u atTop (𝓝 v) ↔
      Tendsto (fun n => H1.toL2 (u n)) atTop (𝓝 (H1.toL2 v)) ∧
      ∀ i : Fin d, Tendsto (fun n => H1.partialL2 i (u n))
        atTop (𝓝 (H1.partialL2 i v)) := by
  rw [tendsto_subtype_rng, Prod.tendsto_iff, tendsto_pi_nhds]
  rfl

/-- Canonical function-level witness with the actual L² derivative coordinates. -/
def H1.toWitness {Ω : Set E} (u : H1 Ω) : W1pWitness 2 (H1.toL2 u) Ω where
  one_le := by norm_num
  memLp := Lp.memLp _
  weakGrad := fun x => WithLp.toLp 2 (fun i : Fin d => H1.partialL2 i u x)
  weakGrad_component_memLp := fun i => Lp.memLp (H1.partialL2 i u)
  isWeakGrad := u.weakPartialIdentity

/-- The closed-subspace definition implies the explicit zero-trace approximation predicate. -/
theorem H10.memH01 {Ω : Set E} (hΩ : IsOpen Ω) (u : H10 hΩ) :
    MemH01 (H10.toL2 hΩ u) Ω := by
  obtain ⟨φ, hlim⟩ := u.exists_smooth_approx hΩ
  have hparts := (H1.tendsto_iff _ _).mp hlim
  refine ⟨(H1.toWitness u.val).memW1p, H1.toWitness u.val, fun n => (φ n).toFun,
    fun n => (φ n).smooth, fun n => (φ n).compact, fun n => (φ n).support_subset, ?_, ?_⟩
  · exact (tendsto_L2_iff_representatives _ _ _ _
      (fun n => (φ n).toH1_toL2_ae hΩ) EventuallyEq.rfl).mp hparts.1
  · intro i
    exact (tendsto_L2_iff_representatives _ _ _ _
      (fun n => (φ n).toH1_partialL2_ae hΩ i) EventuallyEq.rfl).mp (hparts.2 i)

/-- Explicit smooth approximation puts the actual Sobolev class in the closed subspace. -/
theorem MemH01.toH1_mem_closure {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : MemH01 f Ω) : H1.ofMemH1 hf.1 ∈ (smoothH1Submodule hΩ).topologicalClosure := by
  obtain ⟨w, φ, hs, hc, hsub, hfun, hgrad⟩ := hf.2
  let ψ : ℕ → H1Test Ω := fun n => ⟨φ n, hs n, hc n, hsub n⟩
  have hlim : Tendsto (fun n => (ψ n).toH1 hΩ) atTop (𝓝 w.toH1) := by
    apply (H1.tendsto_iff _ _).mpr
    constructor
    · exact (tendsto_L2_iff_representatives _ _ _ _
        (fun n => (ψ n).toH1_toL2_ae hΩ) w.toH1_toL2_ae).mpr hfun
    · intro i
      exact (tendsto_L2_iff_representatives _ _ _ _
        (fun n => (ψ n).toH1_partialL2_ae hΩ i) (w.toH1_partialL2_ae i)).mpr (hgrad i)
  have hmem : w.toH1 ∈ (smoothH1Submodule hΩ).topologicalClosure :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨ψ n, rfl⟩)
  have heq : H1.ofMemH1 hf.1 = w.toH1 :=
    H1.ext_ae hΩ ((H1.ofMemH1_toL2_ae hf.1).trans w.toH1_toL2_ae.symm)
  rwa [heq]

/-- Exact identification of the representative-based and complete-space zero-trace APIs. -/
theorem memH01_iff_exists_H10 {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} :
    MemH01 f Ω ↔ ∃ u : H10 hΩ, H10.toL2 hΩ u =ᵐ[volume.restrict Ω] f := by
  constructor
  · intro hf
    exact ⟨⟨H1.ofMemH1 hf.1, hf.toH1_mem_closure hΩ⟩, H1.ofMemH1_toL2_ae hf.1⟩
  · rintro ⟨u, hu⟩
    obtain ⟨_, w, φ, hs, hc, hsub, hfun, hgrad⟩ := u.memH01 hΩ
    refine ⟨(w.congr_ae hu).memW1p, w.congr_ae hu, φ, hs, hc, hsub, ?_, hgrad⟩
    have heq : (fun n => eLpNorm (fun x => φ n x - H10.toL2 hΩ u x)
        2 (volume.restrict Ω)) =
        (fun n => eLpNorm (fun x => φ n x - f x) 2 (volume.restrict Ω)) := by
      funext n
      exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hu)
    rwa [heq] at hfun

end PDELib.FunctionSpaces.Sobolev
