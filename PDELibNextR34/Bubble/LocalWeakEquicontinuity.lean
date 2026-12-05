import PDELibNextR34.Bubble.LocalWeakCompactness
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Equicontinuity derived from the actual weak Poisson equation

Original private PDELib R34 proofs by OpenAI Codex /compactness_recon_r34.
This exports the local modulus conclusion of the proved compactness theorem.
The compact family is derived from the PDE, never an assumption of the public
weak-Poisson corollary. Mathlib compact-open and Heine–Cantor author credits
are retained. Personal research use only; no external distribution.
-/
noncomputable section
open Set Metric
namespace PDELibNextR34.LocalWeakEquicontinuity
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.DomainPoissonData
open LocalHarmonicCompactness

/-- A compact closure in the uniform function space yields a common modulus.
This auxiliary topological fact is subsequently applied to the proved PDE
compactness theorem, not used as an analytic premise. -/
theorem equicontinuous_of_compact_closure {K : Type*} [MetricSpace K] [CompactSpace K]
    {ι : Type*} (u : ι → C(K,ℝ)) (hc : IsCompact (closure (range u))) :
    Equicontinuous (fun i => (u i : K → ℝ)) := by
  let S := closure (range u)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have he : Continuous (fun p : S × K => p.1.val p.2) :=
    continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)
  have he' := CompactSpace.uniformContinuous_of_continuous he
  intro y
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuous_iff.mp he' ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx i
  let s : S := ⟨u i,subset_closure (mem_range_self i)⟩
  exact hbound (a := (s,y)) (b := (s,x)) (by simpa [Prod.dist_eq,dist_comm] using hx)

/-- Actual bounded weak Poisson states have a common interior modulus; the
source family itself need not be equicontinuous. -/
theorem equicontinuous (D : Domain) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D.region) {ι : Type*} (u : ι → ℂ → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (closure D.region))
    (f : ι → C(closure D.region,ℝ))
    (hw : ∀ i, SmoothWeakOn D.region (u i) (fun _ => 0) (fun x => -source D (f i) x))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ i x, x ∈ closure D.region → |u i x| ≤ A)
    (hf : ∀ i, ‖f i‖ ≤ B) :
    Equicontinuous (fun i (x : K) => u i x) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact equicontinuous_of_compact_closure (fun i => onSet D hKD (u i) (hu i))
    (LocalWeakCompactness.compact_closure_range D hK hKD u hu f hw hA hB hb hf)

end PDELibNextR34.LocalWeakEquicontinuity
