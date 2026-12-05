import PDELibNextR34.Bubble.LocalCompactExtraction
import PDELibNextR34.Bubble.BlowupKernelLimit

/-!
# Extraction and elimination of an actual moving-centre blow-up subsequence

Original private PDELib R34 proof by OpenAI Codex /root, 2026.
No subsequence, limiting function, limiting PDE, or equicontinuity is an input.
The original physical weak equation, bounded state, locally bounded rescaled
source, source convergence, and vanishing original moments give an actual
subsequence converging locally uniformly to zero. This is the near-bubble
compactness step. It does not control a norm carried by the far field and is
not the complete complement inverse estimate. Retain inherited authorship.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR34.ZeroBlowupSubsequence
open WeakLimit WeakRescaling BlowupKernelLimit
open PDELibNextR28.BubbleMomentModes
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)

/-- Actual weak physical Jacobi sequences admit a locally uniformly vanishing
blow-up subsequence under the original three asymptotically zero area moments. -/
theorem exists_subsequence
    {δ : ℕ → ℝ} {ξ : ℕ → ℂ} {Ω : ℕ → Set ℂ} {u F : ℕ → ℂ → ℝ}
    {r M : ℝ}
    (hδ : ∀ n,0<δ n) (hr : 0<r) (tδ : Tendsto δ atTop (𝓝 0))
    (hball : ∀ n,Metric.ball (ξ n) r ⊆ Ω n)
    (hu : ∀ n,Continuous (u n)) (hF : ∀ n,Continuous (F n))
    (hb : ∀ n x,|u n x|≤M)
    (bF : LocallyBounded (fun n y => δ n^2*blowup (δ n) (ξ n) (F n) y))
    (tF : ∀ y,Tendsto (fun n => δ n^2*blowup (δ n) (ξ n) (F n) y) atTop (𝓝 0))
    (hw : ∀ n,PDELibNextR22.SmoothWeakEquation.C2WeakOn (Ω n) (u n)
      (coefficient (δ n) (ξ n)) (F n))
    (hm : ∀ i : Fin 3,Tendsto (fun n => ∫ x,weight (δ n) (ξ n) i x*u n x)
      atTop (𝓝 0)) :
    ∃φ : ℕ → ℕ,StrictMono φ ∧ TendstoLocallyUniformly
      (fun n => blowup (δ (φ n)) (ξ (φ n)) (u (φ n))) (fun _ => 0) atTop := by
  have hM : 0≤M := (abs_nonneg (u 0 0)).trans (hb 0 0)
  obtain ⟨v,φ,hφ,hconv⟩ := LocalCompactExtraction.solution_subsequence
    (fun n => (affine (δ n) (ξ n)) ⁻¹' Ω n)
    (BlowupExhaustion.exhausts hδ hr tδ hball)
    (fun n => blowup (δ n) (ξ n) (u n)) (fun _ => coefficient 1 0)
    (fun n y => δ n^2*blowup (δ n) (ξ n) (F n) y)
    (fun n => blowup_continuous (hu n) _ _)
    (fun _ => coefficient_continuous (by norm_num) 0)
    (fun n => continuous_const.mul (blowup_continuous (hF n) _ _))
    (locallyBounded_of_bound hM (fun n y => hb n (affine (δ n) (ξ n) y)))
    (locallyBounded_of_bound (by norm_num : (0:ℝ)≤8) (fun _ => unit_coefficient_bound))
    bF (fun n => jacobi_c2WeakOn_blowup (hδ n) (ξ n) (hw n))
  have bFφ : LocallyBounded
      (fun n y => δ (φ n)^2*blowup (δ (φ n)) (ξ (φ n)) (F (φ n)) y) := by
    intro K hK
    obtain ⟨B,hB,hBK⟩ := bF K hK
    exact ⟨B,hB,fun n => hBK (φ n)⟩
  have hv0 : (v : ℂ → ℝ)=0 := zero_of_convergent_blowup
    (fun n => hδ (φ n)) hr (tδ.comp hφ.tendsto_atTop) (fun n => hball (φ n))
    (fun n => hu (φ n)) (fun n => hF (φ n)) (fun n => hb (φ n)) bFφ
    v.continuous (fun y => hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
    (fun y => (tF y).comp hφ.tendsto_atTop) (fun n => hw (φ n))
    (fun i => (hm i).comp hφ.tendsto_atTop)
  refine ⟨φ,hφ,?_⟩
  change TendstoLocallyUniformly _ (v : ℂ → ℝ) atTop at hconv
  simpa only [hv0,Pi.zero_def] using hconv

end PDELibNextR34.ZeroBlowupSubsequence
