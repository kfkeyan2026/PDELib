import PDELibNextR26.Bubble.DomainPotentialFactorization
import PDELibNextR26.Bubble.PoissonPotentialCompact
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences

/-!
# Compactness of the actual original-domain Poisson operator

Original private PDELib R26 proofs by OpenAI Codex /root. A domain-only
compact Urysohn cutoff puts the entire closed unit ball of physical sources
into one bounded compactly supported ambient family. The genuine logarithmic
potentials form a relatively compact family by the proved integral modulus
and Arzelà–Ascoli. Applying the actual continuous Perron correction and the
proved identification with the existing Banach-limit solver establishes
compactness of the original Poisson operator itself. No compactness or
representation is assumed of that operator. Retain inherited author credits;
personal research use only. This is not a concentrating uniform Jacobi inverse.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR26.DomainPoissonCompact
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open DomainUniformExtension DomainBoundaryCorrection DomainPotentialFactorization
open PoissonPotentialMaps PoissonPotentialCompact

theorem poisson_compact (D : Domain) : IsCompactOperator (poisson D) := by
  let I := {f : C(closure D.region,ℝ) // ‖f‖≤1}
  let F : I → ℂ → ℝ := fun i => extend D i.val
  have hFc (i : I) : HasCompactSupport (F i) := extend_compact D i.val
  have hF (i : I) : Continuous (F i) := (extend D i.val).continuous
  have hs (i : I) : tsupport (F i)⊆carrier D := extend_tsupport D i.val
  have hb (i : I) (z : ℂ) : ‖F i z‖≤1 := (extend_norm_le D i.val z).trans i.property
  let P : I → C(closure D.region,ℝ) := fun i => potentialOn D (hFc i) (hF i)
  have hP : IsCompact (closure (range P)) :=
    potentialOn_isCompact_closure_range D F hFc hF (carrier_compact D) hs
      (by norm_num) hb
  refine ⟨correction D '' closure (range P),hP.image (correction D).continuous,?_⟩
  apply mem_of_superset (ball_mem_nhds (0 : C(closure D.region,ℝ)) zero_lt_one)
  intro f hf
  have hnorm : ‖f‖≤1 := (by simpa only [mem_ball,dist_zero_right] using hf : ‖f‖<1).le
  refine ⟨P ⟨f,hnorm⟩,subset_closure (mem_range_self _),?_⟩
  exact (poisson_factorization D f).symm

theorem compact_closure_image_bounded (D : Domain)
    {S : Set C(closure D.region,ℝ)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (poisson D '' S)) :=
  (poisson_compact D).isCompact_closure_image_of_bounded (f:=(poisson D).toLinearMap) hS

/-- Genuine uniform compactness of solutions for any bounded sequence of
continuous closure sources; no equicontinuity of the sources is imposed. -/
theorem solution_subsequence (D : Domain) (f : ℕ → C(closure D.region,ℝ))
    {M : ℝ} (hb : ∀n,‖f n‖≤M) :
    ∃u : C(closure D.region,ℝ), ∃φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => poisson D (f (φ n))) atTop (𝓝 u) := by
  have hc := compact_closure_image_bounded D (Metric.isBounded_closedBall
    (x:=(0 : C(closure D.region,ℝ))) (r:=M))
  obtain ⟨u,_,φ,hφ,hconv⟩ := hc.tendsto_subseq (x:=fun n => poisson D (f n)) (fun n =>
    subset_closure ⟨f n,by simpa only [mem_closedBall,dist_zero_right] using hb n,rfl⟩)
  exact ⟨u,φ,hφ,hconv⟩

end PDELibNextR26.DomainPoissonCompact
