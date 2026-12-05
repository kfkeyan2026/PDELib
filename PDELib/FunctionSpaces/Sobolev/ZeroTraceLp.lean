module

public import PDELib.FunctionSpaces.Sobolev.CompleteLp
public import PDELib.FunctionSpaces.Sobolev.ZeroTrace

/-! Complete W01p spaces and exact smooth-approximation representatives.
For every 1<=p<=infinity, W01p is the closed interior smooth submodule of W1p.
At p=infinity this is the norm closure of compact smooth functions; no claim
identifies it with all Lipschitz functions having a pointwise zero boundary value.
The construction generalizes the public H10 proof; no density premise is assumed.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

namespace H1Test
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

def toW1p (hΩ : IsOpen Ω) (φ : H1Test Ω) : W1p p Ω :=
  (W1pWitness.ofContDiffHasCompactSupport (p := p) (Fact.out : 1 ≤ p) hΩ
    φ.smooth φ.compact).toW1p

theorem toW1p_toLp_ae (hΩ : IsOpen Ω) (φ : H1Test Ω) :
    W1p.toLp (φ.toW1p p hΩ) =ᵐ[volume.restrict Ω] φ.toFun :=
  W1pWitness.toW1p_toLp_ae _

theorem toW1p_partialLp_ae (hΩ : IsOpen Ω) (φ : H1Test Ω) (i : Fin d) :
    W1p.partialLp i (φ.toW1p p hΩ) =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ φ.toFun x) (EuclideanSpace.single i 1)) :=
  W1pWitness.toW1p_partialLp_ae _ i

theorem toW1p_zero (hΩ : IsOpen Ω) : (zero Ω).toW1p p hΩ = 0 := by
  apply W1p.ext_ae hΩ
  rw [map_zero]
  exact (toW1p_toLp_ae p hΩ (zero Ω)).trans (Lp.coeFn_zero ℝ p _).symm

theorem toW1p_add (hΩ : IsOpen Ω) (φ ψ : H1Test Ω) :
    (φ.add ψ).toW1p p hΩ = φ.toW1p p hΩ + ψ.toW1p p hΩ := by
  apply W1p.ext_ae hΩ
  rw [map_add]
  exact (toW1p_toLp_ae p hΩ (φ.add ψ)).trans
    ((Lp.coeFn_add _ _).trans ((φ.toW1p_toLp_ae p hΩ).add (ψ.toW1p_toLp_ae p hΩ))).symm

theorem toW1p_smul (hΩ : IsOpen Ω) (c : ℝ) (φ : H1Test Ω) :
    (φ.smul c).toW1p p hΩ = c • φ.toW1p p hΩ := by
  apply W1p.ext_ae hΩ
  rw [map_smul]
  exact (toW1p_toLp_ae p hΩ (φ.smul c)).trans
    ((Lp.coeFn_smul c _).trans ((φ.toW1p_toLp_ae p hΩ).const_smul c)).symm

end H1Test

/-- Smooth functions supported in the domain, viewed in the actual graph space. -/
def smoothW1pSubmodule {Ω : Set E} (hΩ : IsOpen Ω) : Submodule ℝ (W1p p Ω) where
  carrier := {u | ∃ φ : H1Test Ω, φ.toW1p p hΩ = u}
  zero_mem' := ⟨H1Test.zero Ω, H1Test.toW1p_zero p hΩ⟩
  add_mem' := by
    rintro u v ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.add ψ, φ.toW1p_add p hΩ ψ⟩
  smul_mem' := by
    rintro c u ⟨φ, rfl⟩
    exact ⟨φ.smul c, φ.toW1p_smul p hΩ c⟩

/-- `W¹ᵖ₀` is a closed subspace of the complete Sobolev graph space. -/
abbrev W01p {Ω : Set E} (hΩ : IsOpen Ω) := ↥(smoothW1pSubmodule p hΩ).topologicalClosure

instance W01p.completeSpace {Ω : Set E} (hΩ : IsOpen Ω) : CompleteSpace (W01p p hΩ) :=
  (smoothW1pSubmodule p hΩ).isClosed_topologicalClosure.isComplete.completeSpace_coe

namespace W01p
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)

def toW1p : W01p p hΩ →L[ℝ] W1p p Ω := (smoothW1pSubmodule p hΩ).topologicalClosure.subtypeL

def toLp : W01p p hΩ →L[ℝ] DomainLp p Ω := W1p.toLp.comp (toW1p p hΩ)

theorem norm_toLp_le (u : W01p p hΩ) : ‖toLp p hΩ u‖ ≤ ‖u‖ := W1p.norm_toLp_le u.val

theorem norm_partialLp_le (u : W01p p hΩ) (i : Fin d) :
    ‖W1p.partialLp i (toW1p p hΩ u)‖ ≤ ‖u‖ := W1p.norm_partialLp_le u.val i

/-- The defining closure produces a genuine sequence of compact smooth tests. -/
theorem exists_smooth_approx (u : W01p p hΩ) :
    ∃ φ : ℕ → H1Test Ω, Tendsto (fun n => (φ n).toW1p p hΩ) atTop (𝓝 u.val) := by
  have hu : u.val ∈ closure (smoothW1pSubmodule p hΩ : Set (W1p p Ω)) := u.property
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ using hv
  exact ⟨φ, by simpa only [hφ] using hlim⟩

end W01p

private theorem tendsto_Lp_iff_representatives {Ω : Set E}
    (u : ℕ → DomainLp p Ω) (v : DomainLp p Ω) (f : ℕ → E → ℝ) (g : E → ℝ)
    (hf : ∀ n, u n =ᵐ[volume.restrict Ω] f n) (hg : v =ᵐ[volume.restrict Ω] g) :
    Tendsto u atTop (𝓝 v) ↔
      Tendsto (fun n => eLpNorm (fun x => f n x - g x) p (volume.restrict Ω))
        atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact Filter.tendsto_congr (fun n => eLpNorm_congr_ae ((hf n).sub hg))

/-- Norm convergence in `W1p` is simultaneous Lᵖ convergence of the function
and all coordinate weak partial derivatives. -/
theorem W1p.tendsto_iff {Ω : Set E} (u : ℕ → W1p p Ω) (v : W1p p Ω) :
    Tendsto u atTop (𝓝 v) ↔
      Tendsto (fun n => W1p.toLp (u n)) atTop (𝓝 (W1p.toLp v)) ∧
      ∀ i : Fin d, Tendsto (fun n => W1p.partialLp i (u n))
        atTop (𝓝 (W1p.partialLp i v)) := by
  rw [tendsto_subtype_rng, Prod.tendsto_iff, tendsto_pi_nhds]
  rfl

/-- The closed-subspace definition implies the explicit zero-trace approximation predicate. -/
theorem W01p.memW01p {Ω : Set E} (hΩ : IsOpen Ω) (u : W01p p hΩ) :
    MemW01p p (W01p.toLp p hΩ u) Ω := by
  obtain ⟨φ, hlim⟩ := u.exists_smooth_approx p hΩ
  have hparts := (W1p.tendsto_iff p _ _).mp hlim
  refine ⟨(W1p.toWitness u.val).memW1p, W1p.toWitness u.val, fun n => (φ n).toFun,
    fun n => (φ n).smooth, fun n => (φ n).compact, fun n => (φ n).support_subset, ?_, ?_⟩
  · exact (tendsto_Lp_iff_representatives p _ _ _ _
      (fun n => (φ n).toW1p_toLp_ae p hΩ) EventuallyEq.rfl).mp hparts.1
  · intro i
    exact (tendsto_Lp_iff_representatives p _ _ _ _
      (fun n => (φ n).toW1p_partialLp_ae p hΩ i) EventuallyEq.rfl).mp (hparts.2 i)

/-- Explicit smooth approximation puts the actual Sobolev class in the closed subspace. -/
theorem MemW01p.toW1p_mem_closure {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : MemW01p p f Ω) : W1p.ofMemW1p hf.1 ∈ (smoothW1pSubmodule p hΩ).topologicalClosure := by
  obtain ⟨w, φ, hs, hc, hsub, hfun, hgrad⟩ := hf.2
  let ψ : ℕ → H1Test Ω := fun n => ⟨φ n, hs n, hc n, hsub n⟩
  have hlim : Tendsto (fun n => (ψ n).toW1p p hΩ) atTop (𝓝 w.toW1p) := by
    apply (W1p.tendsto_iff p _ _).mpr
    constructor
    · exact (tendsto_Lp_iff_representatives p _ _ _ _
        (fun n => (ψ n).toW1p_toLp_ae p hΩ) w.toW1p_toLp_ae).mpr hfun
    · intro i
      exact (tendsto_Lp_iff_representatives p _ _ _ _
        (fun n => (ψ n).toW1p_partialLp_ae p hΩ i) (w.toW1p_partialLp_ae i)).mpr (hgrad i)
  have hmem : w.toW1p ∈ (smoothW1pSubmodule p hΩ).topologicalClosure :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨ψ n, rfl⟩)
  have heq : W1p.ofMemW1p hf.1 = w.toW1p :=
    W1p.ext_ae hΩ ((W1p.ofMemW1p_toLp_ae hf.1).trans w.toW1p_toLp_ae.symm)
  rwa [heq]

/-- Exact identification of the representative-based and complete-space zero-trace APIs. -/
theorem memW01p_iff_exists_W01p {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} :
    MemW01p p f Ω ↔ ∃ u : W01p p hΩ, W01p.toLp p hΩ u =ᵐ[volume.restrict Ω] f := by
  constructor
  · intro hf
    exact ⟨⟨W1p.ofMemW1p hf.1, hf.toW1p_mem_closure p hΩ⟩, W1p.ofMemW1p_toLp_ae hf.1⟩
  · rintro ⟨u, hu⟩
    obtain ⟨_, w, φ, hs, hc, hsub, hfun, hgrad⟩ := u.memW01p p hΩ
    refine ⟨(w.congr_ae hu).memW1p, w.congr_ae hu, φ, hs, hc, hsub, ?_, hgrad⟩
    have heq : (fun n => eLpNorm (fun x => φ n x - W01p.toLp p hΩ u x)
        p (volume.restrict Ω)) =
        (fun n => eLpNorm (fun x => φ n x - f x) p (volume.restrict Ω)) := by
      funext n
      exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hu)
    rwa [heq] at hfun

end PDELib.FunctionSpaces.Sobolev
