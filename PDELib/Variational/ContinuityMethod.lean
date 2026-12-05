module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sequences

/-! 连续性方法。紧性给出参数极限处的解，局部延拓给出可解参数的开性。 -/
public section
open Set Filter
open scoped Topology
namespace PDELib.Variational.ContinuityMethod

/-- Continue solvability over a connected parameter space from a single parameter.
Closedness is deduced by extracting a limit from a fixed compact a priori set. -/
theorem solve {P X : Type*} [TopologicalSpace P] [SequentialSpace P] [PreconnectedSpace P]
    [TopologicalSpace X] [FirstCountableTopology X] {S : Set (P × X)}
    {K : Set X} (hK : IsCompact K) (hS : IsClosed S)
    (hbound : ∀ p x, (p,x) ∈ S → x ∈ K)
    (hopen : ∀ p x, (p,x) ∈ S → ∀ᶠ q in 𝓝 p, ∃ y, (q,y) ∈ S)
    {p₀ : P} {x₀ : X} (h₀ : (p₀,x₀) ∈ S) (p : P) : ∃ x, (p,x) ∈ S := by
  let A : Set P := {q | ∃ x, (q,x) ∈ S}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr (fun q ⟨x,hx⟩ => hopen q x hx)
  have hc : IsClosed A := by
    apply IsSeqClosed.isClosed
    intro q z hq hz
    choose x hx using hq
    obtain ⟨y,_,φ,hφ,hy⟩ := hK.tendsto_subseq (fun n => hbound _ _ (hx n))
    exact ⟨y,hS.mem_of_tendsto ((hz.comp hφ.tendsto_atTop).prodMk_nhds hy)
      (Eventually.of_forall (fun n => hx (φ n)))⟩
  have h : A = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨p₀,x₀,h₀⟩
  exact (show p ∈ A from h ▸ mem_univ p)

end PDELib.Variational.ContinuityMethod
