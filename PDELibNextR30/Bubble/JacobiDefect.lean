import PDELibNextR30.Bubble.JacobiDefectModes
import PDELibNextR29.Bubble.SmoothBubbleSource

/-!
# Actual annular cutoff defects for the physical Liouville Jacobi operator

Original private PDELib R30 proofs by OpenAI Codex (contributor jacobi_defect_r30).
The uncut modes solve the actual classical Jacobi equation by the preceding
rational derivative calculation. Therefore the genuine defect of each smooth
compact cutoff mode vanishes on its inner ball and outside its outer support.
Its transition-annulus support, inverse-square scaling and quantitative bound
are conclusions, not hypotheses. They do not prove a concentration-uniform
inverse, Dirichlet kernel classification or vanishing reduced multipliers.
Preserve inherited PDELib, Mathlib and DifferentialGeometry credits/notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric InnerProductSpace
open scoped Topology ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR30.JacobiDefect
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open PDELibNextR29.SmoothBubbleBasis
open PDELibNextR29.SmoothBubbleSource

/-- This is the actual source discrepancy from the genuine Jacobi potential. -/
def defect {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  source hδ ξ i z-coefficient δ ξ z*basis hδ ξ i z

theorem coefficient_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (n : ℕ∞) :
    ContDiff ℝ n (coefficient δ ξ) := by
  unfold coefficient
  exact contDiff_const.div
    ((contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℂ)).pow 2)
    (fun z => by positivity)

theorem defect_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ContDiff ℝ ∞ (defect hδ ξ i) :=
  (source_smooth hδ ξ i).sub ((coefficient_smooth hδ ξ ⊤).mul (basis_smooth hδ ξ i ⊤))

theorem defect_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Continuous (defect hδ ξ i) := (defect_smooth hδ ξ i).continuous

theorem defect_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (defect hδ ξ i) :=
  (source_compact hδ ξ i).sub ((basis_compact hδ ξ i).mul_left)

/-- Inside the true inner ball, the cutoff agrees locally with the uncut mode. -/
theorem basis_eventually_eq {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) {z : ℂ}
    (hz : ‖z-ξ‖<δ*Real.exp 1) : basis hδ ξ i =ᶠ[𝓝 z] jacobi δ ξ i := by
  have hcut := (cutoff hδ ξ).eventuallyEq_one_of_mem_ball (by
    simpa only [cutoff,mem_ball,dist_eq_norm] using hz)
  filter_upwards [hcut] with x hx
  simp only [basis,hx,Pi.one_apply,one_mul]

/-- The defect vanishes on the genuine physical inner ball, not just at the centre. -/
theorem defect_zero_inner {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) {z : ℂ}
    (hz : ‖z-ξ‖<δ*Real.exp 1) : defect hδ ξ i z=0 := by
  have hb := basis_eventually_eq hδ ξ i hz
  unfold defect source
  rw [(laplacian_congr_nhds hb).eq_of_nhds,hb.eq_of_nhds,
    JacobiDefectModes.jacobi_equation hδ]
  exact sub_self _

/-- Outside the true outer support both the cutoff mode and its Laplacian vanish. -/
theorem defect_zero_outer {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) {z : ℂ}
    (hz : 2*(δ*Real.exp 1)<‖z-ξ‖) : defect hδ ξ i z=0 := by
  have hnot : z∉tsupport (source hδ ξ i) := by
    intro h
    have hdist := source_tsupport hδ ξ i h
    exact (not_le.mpr hz) (by simpa only [mem_closedBall,dist_eq_norm] using hdist)
  simp only [defect,image_eq_zero_of_notMem_tsupport hnot,basis_zero hδ ξ i hz.le,
    mul_zero,sub_zero]

/-- Exact transition-annulus support of the actual differentiated cutoff error. -/
theorem defect_tsupport_annulus {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    tsupport (defect hδ ξ i) ⊆
      {z : ℂ | δ*Real.exp 1≤‖z-ξ‖ ∧ ‖z-ξ‖≤2*(δ*Real.exp 1)} := by
  apply closure_minimal
  · intro z hz
    constructor
    · by_contra hn
      exact hz (defect_zero_inner hδ ξ i (lt_of_not_ge hn))
    · by_contra hn
      exact hz (defect_zero_outer hδ ξ i (lt_of_not_ge hn))
  · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- The source family differs from the potential-weighted compact modes by an
actual annular commutator, with no assumed finite-rank equivalence. -/
theorem source_eq_potential_add_defect {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (z : ℂ) :
    source hδ ξ i z=coefficient δ ξ z*basis hδ ξ i z+defect hδ ξ i z := by
  unfold defect
  ring

/-- Actual fixed-profile scaling of the cutoff Jacobi defect. -/
theorem defect_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    defect hδ ξ i z=δ⁻¹^2*defect (by norm_num : (0:ℝ)<1) 0 i (δ⁻¹ • (z-ξ)) := by
  unfold defect source
  rw [PDELibNextR29.SmoothBubbleParameters.source_scaling hδ,
    PDELibNextR29.SmoothBubbleParameters.basis_scaling hδ,
    JacobiDefectModes.coefficient_scaling hδ]
  ring

/-- A genuine fixed compact profile bound, not an estimate provided as data. -/
theorem exists_profile_defect_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ z, ‖defect (by norm_num : (0:ℝ)<1) 0 i z‖≤C := by
  obtain ⟨C,hC⟩ := (defect_continuous (by norm_num : (0:ℝ)<1) 0 i).bounded_above_of_compact_support (defect_compact (by norm_num : (0:ℝ)<1) 0 i)
  exact ⟨max C 0,le_max_right _ _,fun z => (hC z).trans (le_max_left _ _)⟩

/-- One constant controls the actual defect at every positive scale, centre and mode. -/
theorem exists_uniform_defect_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3),
      ‖defect hδ ξ i z‖≤C/δ^2 := by
  choose C hC hbound using exists_profile_defect_bound
  refine ⟨∑ i : Fin 3,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro δ hδ ξ z i
  rw [defect_scaling hδ,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ δ⁻¹^2*C i := mul_le_mul_of_nonneg_left (hbound i _) (sq_nonneg _)
    _ ≤ δ⁻¹^2*∑ j : Fin 3,C j := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (sq_nonneg _)
    _ = (∑ j : Fin 3,C j)/δ^2 := by rw [inv_pow]; ring

end PDELibNextR30.JacobiDefect
