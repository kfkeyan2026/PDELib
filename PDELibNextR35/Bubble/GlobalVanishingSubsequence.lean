import PDELibNextR34.Bubble.ZeroBlowupSubsequence
import PDELibNextR35.Bubble.PhysicalFarfield
import PDELibNextR35.Bubble.SourceWeightDomain

/-!
# Genuine whole-plane vanishing for a moving-bubble weak Jacobi subsequence

Original private PDELib R35 proofs by OpenAI Codex (contributor weak_laplacian_r35).
The original physical weak equation, original three area moments, and original
cubic sourceWeight bound generate a near-bubble subsequence by R34 compactness.
The proved physical exterior barrier at radius eight then controls the entire
original domain. Zero extension supplies the actual Dirichlet trace and the
bound off the domain. No limiting function, equicontinuity, far-field estimate,
or global vanishing conclusion is assumed. This is the bounded zero-moment
linear sequence statement under the explicit domain-local cubic source assumption;
it does not establish the full augmented complement inverse.
Retain inherited Mathlib, DifferentialGeometry and PDELib author credits.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PDELibNextR35.GlobalVanishingSubsequence
open PDELibNextR34.WeakRescaling
open PDELibNextR28.BubbleMomentModes (weight)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR7.MovingProjection (sourceWeight)
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)

/-- The original physical states themselves have a strictly selected subsequence
converging uniformly to zero on the entire plane. All input estimates are on
the actual physical sequence and its original source/moment data. -/
theorem exists_subsequence
    {Ω : Set ℂ} {δ M : ℕ → ℝ} {ξ : ℕ → ℂ} {u F : ℕ → ℂ → ℝ}
    {r B : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hδ : ∀ n,0<δ n) (hr : 0<r) (tδ : Tendsto δ atTop (𝓝 0))
    (hball : ∀ n,ball (ξ n) r ⊆ Ω)
    (hu : ∀ n,Continuous (u n)) (hF : ∀ n,Continuous (F n))
    (hb : ∀ n x,|u n x|≤B)
    (hz : ∀ n x,x∉Ω → u n x=0)
    (hM0 : ∀ n,0≤M n) (hM1 : ∀ n,M n≤1) (tM : Tendsto M atTop (𝓝 0))
    (hs : ∀ n x,x∈Ω → sourceWeight (δ n^2) (ξ n) x*|F n x|≤M n)
    (hw : ∀ n,C2WeakOn Ω (u n) (coefficient (δ n) (ξ n)) (F n))
    (hm : ∀ i : Fin 3,Tendsto (fun n => ∫ x,weight (δ n) (ξ n) i x*u n x)
      atTop (𝓝 0)) :
    ∃φ : ℕ → ℕ,StrictMono φ ∧ TendstoUniformly
      (fun n => u (φ n)) (fun _ => 0) atTop := by
  have he := PDELibNextR34.BlowupExhaustion.exhausts
    (Ω:=fun _ => Ω) hδ hr tδ hball
  obtain ⟨φ,hφ,ht⟩ := PDELibNextR34.ZeroBlowupSubsequence.exists_subsequence
    (Ω:=fun _ => Ω) hδ hr tδ hball hu hF hb
    (SourceWeightDomain.locallyBounded_source_on hδ hF hM1 he hs)
    (SourceWeightDomain.source_tendsto_zero_on hδ tM he hs) hw hm
  refine ⟨φ,hφ,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have hnear := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp ht
      (closedBall (0 : ℂ) 8) (isCompact_closedBall 0 8)) (ε/4) (by positivity)
  have hsource := (tM.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hε)
  filter_upwards [hnear,hsource] with n hn hMn
  intro x
  change M (φ n)<ε at hMn
  have hnear' (y : ℂ) (hy : ‖y‖≤8) :
      |blowup (δ (φ n)) (ξ (φ n)) (u (φ n)) y|<ε/4 := by
    have hyK : y∈closedBall (0 : ℂ) 8 := by simpa only [mem_closedBall,dist_zero_right] using hy
    simpa only [dist_zero_left,Real.norm_eq_abs] using hn y hyK
  by_cases hx : x∈closure Ω
  · have H := PhysicalFarfield.global_bound ho hc (hδ (φ n)) (ξ (φ n))
      (R:=8) (A:=ε/4) (S:=M (φ n)) (by norm_num) (by positivity) (hM0 (φ n))
      (hu (φ n)) (hF (φ n)) (hw (φ n)) (fun y hy => hs (φ n) y hy)
      (fun y hy => hz (φ n) y (by simpa only [ho.interior_eq] using hy.2))
      (fun y _ hyr => by
        let z : ℂ := (δ (φ n))⁻¹ • (y-ξ (φ n))
        have hz8 : ‖z‖≤8 := by
          change ‖(δ (φ n))⁻¹ • (y-ξ (φ n))‖≤8
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hδ (φ n))),
            inv_mul_eq_div]
          exact (div_le_iff₀ (hδ (φ n))).mpr (by nlinarith [hyr])
        have E := (hnear' z hz8).le
        simpa only [blowup,z,affine_inverse (hδ (φ n))] using E) x hx
    have H' : |u (φ n) x|<ε := by linarith
    simpa only [dist_zero_left,Real.norm_eq_abs] using H'
  · have hxΩ : x∉Ω := fun h => hx (subset_closure h)
    simp only [hz (φ n) x hxΩ,dist_self]
    exact hε

/-- A unit amplitude cannot escape to arbitrary physical points under these
actual weak PDE, cubic source, and three vanishing original moment hypotheses. -/
theorem no_normalized_points
    {Ω : Set ℂ} {δ M : ℕ → ℝ} {ξ : ℕ → ℂ} {u F : ℕ → ℂ → ℝ}
    {r B : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hδ : ∀ n,0<δ n) (hr : 0<r) (tδ : Tendsto δ atTop (𝓝 0))
    (hball : ∀ n,ball (ξ n) r ⊆ Ω)
    (hu : ∀ n,Continuous (u n)) (hF : ∀ n,Continuous (F n))
    (hb : ∀ n x,|u n x|≤B)
    (hz : ∀ n x,x∉Ω → u n x=0)
    (hM0 : ∀ n,0≤M n) (hM1 : ∀ n,M n≤1) (tM : Tendsto M atTop (𝓝 0))
    (hs : ∀ n x,x∈Ω → sourceWeight (δ n^2) (ξ n) x*|F n x|≤M n)
    (hw : ∀ n,C2WeakOn Ω (u n) (coefficient (δ n) (ξ n)) (F n))
    (hm : ∀ i : Fin 3,Tendsto (fun n => ∫ x,weight (δ n) (ξ n) i x*u n x)
      atTop (𝓝 0)) :
    ¬∃x : ℕ → ℂ,∀ n,|u n (x n)|=1 := by
  rintro ⟨x,hx⟩
  obtain ⟨φ,_,ht⟩ := exists_subsequence ho hc hδ hr tδ hball hu hF hb hz
    hM0 hM1 tM hs hw hm
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp ht (1/2) (by norm_num)).exists
  have H := hn (x (φ n))
  simp only [dist_zero_left,Real.norm_eq_abs,hx] at H
  norm_num at H

end PDELibNextR35.GlobalVanishingSubsequence
