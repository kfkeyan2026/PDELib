import PDELibNextR34.Bubble.WeakLimit
import PDELibNextR34.Bubble.LocalJacobiCompactness
import PDELibNextR34.Bubble.CompactDomainCover
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# A genuine whole-plane locally uniform subsequence

Original private PDELib R34 proofs by OpenAI Codex (contributor weak_limit_r34).
The compact-open extraction is obtained from Arzela--Ascoli and the actual
weak-PDE interior compactness theorem. Early indices are retained using their
individual continuity; the PDE only needs to hold on exhausting domains.
No convergent subsequence, limit, or equicontinuity is assumed in the final
PDE theorem. Mathlib and inherited PDELib/DifferentialGeometry author credits
are retained. Personal research use only; no external publication or transfer.
-/
noncomputable section
open Set Filter Metric
open scoped Topology UniformConvergence
namespace PDELibNextR34.LocalCompactExtraction
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open WeakLimit

/-- Finitely many continuous early terms preserve tail equicontinuity. -/
theorem equicontinuous_of_tail {X : Type*} [TopologicalSpace X]
    (f : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n)) (N : ℕ)
    (ht : Equicontinuous (fun n => f (n+N))) : Equicontinuous f := by
  have hh : Equicontinuous (fun n : Fin N => f n) :=
    equicontinuous_finite.mpr (fun n => hf n)
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (hh x) ε hε,
    Metric.equicontinuousAt_iff_right.mp (ht x) ε hε] with y hyh hyt
  intro n
  by_cases hn : n<N
  · exact hyh ⟨n,hn⟩
  · simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt hn)] using hyt (n-N)

/-- A topological auxiliary: compact-test equicontinuity and local physical
bounds give compact closure in the actual compact-open function space. -/
theorem compact_closure (u : ℕ → ℂ → ℝ) (hu : ∀ n, Continuous (u n))
    (hb : LocallyBounded u)
    (he : ∀ K : Set ℂ, IsCompact K → EquicontinuousOn u K) :
    IsCompact (closure (range (fun n => (⟨u n,hu n⟩ : C(ℂ,ℝ))))) := by
  let U : ℕ → C(ℂ,ℝ) := fun n => ⟨u n,hu n⟩
  let : T2Space (ℂ →ᵤ[{K | IsCompact K}] ℝ) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K : Set ℂ | IsCompact K}) (F := fun v : C(ℂ,ℝ) => (v : ℂ → ℝ))
    (fun _ hK => hK)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · intro K hK
    convert (he K hK).comp (fun z : range U => z.property.choose) using 1
    funext z x
    exact (congrArg (fun v : C(ℂ,ℝ) => v x) z.property.choose_spec).symm
  · intro K hK x hx
    obtain ⟨M,_,hM⟩ := hb K hK
    refine ⟨closedBall (0 : ℝ) M,isCompact_closedBall _ _,?_⟩
    rintro v ⟨n,rfl⟩
    change dist (u n x) 0 ≤ M
    simpa only [Real.dist_eq,sub_zero] using hM n x hx

/-- An actual continuous whole-plane limit and one strict subsequence,
converging uniformly on every compact set at once. -/
theorem subsequence_of_equicontinuous (u : ℕ → ℂ → ℝ)
    (hu : ∀ n, Continuous (u n)) (hb : LocallyBounded u)
    (he : ∀ K : Set ℂ, IsCompact K → EquicontinuousOn u K) :
    ∃v : C(ℂ,ℝ), ∃φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => u (φ n)) v atTop := by
  obtain ⟨v,_,φ,hφ,hconv⟩ := (compact_closure u hu hb he).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨v,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv⟩

/-- Actual equations on arbitrary exhausting domains yield the common modulus
on each compact set. A regular disk around the compact set is constructed,
and the finite early part needs only continuity. -/
theorem equicontinuous_exhaustion (Ω : ℕ → Set ℂ)
    (hΩ : Exhausts Ω) (u V F : ℕ → ℂ → ℝ)
    (hu : ∀ n, Continuous (u n)) (hV : ∀ n, Continuous (V n))
    (hF : ∀ n, Continuous (F n))
    (bu : LocallyBounded u) (bV : LocallyBounded V) (bF : LocallyBounded F)
    (hw : ∀ n, C2WeakOn (Ω n) (u n) (V n) (F n))
    (K : Set ℂ) (hK : IsCompact K) : EquicontinuousOn u K := by
  obtain ⟨D,hKD⟩ := CompactDomainCover.exists_domain_containing hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hΩ (closure D.region) D.compact)
  obtain ⟨A,hA,buA⟩ := bu (closure D.region) D.compact
  obtain ⟨C,hC,bVC⟩ := bV (closure D.region) D.compact
  obtain ⟨B,hB,bFB⟩ := bF (closure D.region) D.compact
  have hwt (n : ℕ) : C2WeakOn D.region (u (n+N)) (V (n+N)) (F (n+N)) := by
    intro φ hφ hc hs
    apply hw (n+N) φ hφ hc
    exact hs.trans (subset_closure.trans (hN (n+N) (Nat.le_add_left N n)))
  have ht := LocalJacobiCompactness.equicontinuous D hK hKD
    (fun n => u (n+N)) (fun n => V (n+N)) (fun n => F (n+N))
    (fun n => (hu (n+N)).continuousOn) (fun n => (hV (n+N)).continuousOn)
    (fun n => (hF (n+N)).continuousOn) hwt hA hC hB
    (fun n => buA (n+N)) (fun n => bVC (n+N)) (fun n => bFB (n+N))
  exact (equicontinuous_restrict_iff u).mp (equicontinuous_of_tail
    (fun n (x : K) => u n x) (fun n => (hu n).comp continuous_subtype_val) N ht)

/-- One strict subsequence of actual weak PDE states converges locally
uniformly on the whole plane to a continuous physical field. The only
analytic inputs are the original PDE, continuity, and local state/coefficient/
source bounds; no limiting equation or subsequence is supplied. -/
theorem solution_subsequence (Ω : ℕ → Set ℂ)
    (hΩ : Exhausts Ω) (u V F : ℕ → ℂ → ℝ)
    (hu : ∀ n, Continuous (u n)) (hV : ∀ n, Continuous (V n))
    (hF : ∀ n, Continuous (F n))
    (bu : LocallyBounded u) (bV : LocallyBounded V) (bF : LocallyBounded F)
    (hw : ∀ n, C2WeakOn (Ω n) (u n) (V n) (F n)) :
    ∃v : C(ℂ,ℝ), ∃φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => u (φ n)) v atTop :=
  subsequence_of_equicontinuous u hu bu
    (equicontinuous_exhaustion Ω hΩ u V F hu hV hF bu bV bF hw)

/-- Local physical bounds persist under any selection of indices. -/
theorem locallyBounded_subsequence {u : ℕ → ℂ → ℝ}
    (hb : LocallyBounded u) (φ : ℕ → ℕ) : LocallyBounded (fun n => u (φ n)) := by
  intro K hK
  obtain ⟨M,hM,hbM⟩ := hb K hK
  exact ⟨M,hM,fun n => hbM (φ n)⟩

/-- The actual domains still exhaust the plane along a strict subsequence. -/
theorem exhausts_subsequence {Ω : ℕ → Set ℂ} (hΩ : Exhausts Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Exhausts (fun n => Ω (φ n)) :=
  fun K hK => hφ.tendsto_atTop.eventually (hΩ K hK)

/-- The PDE-produced subsequence, exposed simultaneously as compact-uniform
and pointwise convergence for integral-passage and moment clients. -/
theorem solution_subsequence_on_compacts (Ω : ℕ → Set ℂ)
    (hΩ : Exhausts Ω) (u V F : ℕ → ℂ → ℝ)
    (hu : ∀ n, Continuous (u n)) (hV : ∀ n, Continuous (V n))
    (hF : ∀ n, Continuous (F n))
    (bu : LocallyBounded u) (bV : LocallyBounded V) (bF : LocallyBounded F)
    (hw : ∀ n, C2WeakOn (Ω n) (u n) (V n) (F n)) :
    ∃v : C(ℂ,ℝ), ∃φ : ℕ → ℕ, StrictMono φ ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n => u (φ n)) v atTop K) ∧
      (∀ x, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x))) := by
  obtain ⟨v,φ,hφ,ht⟩ := solution_subsequence Ω hΩ u V F hu hV hF bu bV bF hw
  have hc := tendstoLocallyUniformly_iff_forall_isCompact.mp ht
  exact ⟨v,φ,hφ,hc,fun x => (hc {x} isCompact_singleton).tendsto_at (mem_singleton x)⟩

end PDELibNextR34.LocalCompactExtraction
