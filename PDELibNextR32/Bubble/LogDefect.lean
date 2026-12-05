import PDELibNextR31.Bubble.LogJacobi
import PDELibNextR31.Bubble.JacobiGradientDecay
import PDELibNextR30.Bubble.JacobiDefect

/-!
# Actual logarithmic-cutoff Jacobi defects

Original private PDELib R32 proofs by OpenAI Codex (contributor log_defect_r32).
The field is exactly R31's logarithmic cutoff times the original physical
Jacobi mode. Its error is the actual negative Laplacian minus the actual
potential, and the product identity follows from the genuine PDE and
Fréchet derivatives. The original whole-plane modes and DifferentialGeometry
product rule are reused with their authors and existing license notices.
These concrete defects do not assert an inverse on the full complement.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR32.LogDefect
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR31.LogJacobi (cutoff basis)

/-- The actual negative Laplacian of the existing logarithmic mode. -/
def source (δ T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  -Laplacian.laplacian (basis δ T ξ i) z

/-- This is a PDE residual, not a separately specified error field. -/
def defect (δ T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  source δ T ξ i z-coefficient δ ξ z*basis δ T ξ i z

theorem source_smooth {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    ContDiff ℝ ∞ (source δ T ξ i) :=
  (PDELibNextR29.SmoothBubbleSourcePoisson.laplacian_smooth
    (PDELibNextR31.LogJacobi.basis_smooth hδ hT ξ i ⊤)).neg

theorem source_support_subset (δ T : ℝ) (ξ : ℂ) (i : Fin 3) :
    tsupport (source δ T ξ i)⊆tsupport (basis δ T ξ i) := by
  change tsupport (-Laplacian.laplacian (basis δ T ξ i))⊆_
  rw [tsupport_neg]
  exact tsupport_laplacian_subset _

theorem source_compact {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (source δ T ξ i) :=
  (PDELibNextR31.LogJacobi.basis_compact hδ hT ξ i).of_isClosed_subset
    (isClosed_tsupport _) (source_support_subset δ T ξ i)

theorem defect_smooth {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    ContDiff ℝ ∞ (defect δ T ξ i) :=
  (source_smooth hδ hT ξ i).sub
    ((PDELibNextR30.JacobiDefect.coefficient_smooth hδ ξ ⊤).mul
      (PDELibNextR31.LogJacobi.basis_smooth hδ hT ξ i ⊤))

theorem defect_compact {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (defect δ T ξ i) :=
  (source_compact hδ hT ξ i).sub ((PDELibNextR31.LogJacobi.basis_compact hδ hT ξ i).mul_left)

/-- Exact cancellation of the actual Jacobi equation in the product Laplacian. -/
theorem defect_eq {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ z : ℂ) (i : Fin 3) :
    defect δ T ξ i z=
      -(Laplacian.laplacian (cutoff δ T ξ) z)*jacobi δ ξ i z-
        2*(fderiv ℝ (jacobi δ ξ i) z (gradient (cutoff δ T ξ) z)) := by
  have hp := (PDELibNextR31.LogJacobi.cutoff_smooth hδ hT ξ 2).contDiffAt.laplacian_fun_smul (x := z)
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 2).contDiffAt
  have he := PDELibNextR30.JacobiDefectModes.jacobi_equation hδ ξ i z
  change Laplacian.laplacian (basis δ T ξ i) z = _ at hp
  simp only [smul_eq_mul] at hp
  unfold defect source
  rw [hp]
  dsimp [basis]
  have he' : Laplacian.laplacian (jacobi δ ξ i) z = -(coefficient δ ξ z*jacobi δ ξ i z) := by linarith
  rw [he']
  ring

/-- A norm bound for the true product residual, retaining both differentiated terms. -/
theorem defect_abs_le_derivatives {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ z : ℂ) (i : Fin 3) :
    |defect δ T ξ i z|≤|Laplacian.laplacian (cutoff δ T ξ) z|+
      2*‖fderiv ℝ (cutoff δ T ξ) z‖*‖fderiv ℝ (jacobi δ ξ i) z‖ := by
  rw [defect_eq hδ hT]
  have hj := PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z
  have hg : |fderiv ℝ (jacobi δ ξ i) z (gradient (cutoff δ T ξ) z)|≤
      ‖fderiv ℝ (cutoff δ T ξ) z‖*‖fderiv ℝ (jacobi δ ξ i) z‖ := by
    simpa only [Real.norm_eq_abs,gradient,LinearIsometryEquiv.norm_map,mul_comm] using
      (fderiv ℝ (jacobi δ ξ i) z).le_opNorm (gradient (cutoff δ T ξ) z)
  calc
    _ ≤ |-(Laplacian.laplacian (cutoff δ T ξ) z)*jacobi δ ξ i z|+
        |2*(fderiv ℝ (jacobi δ ξ i) z (gradient (cutoff δ T ξ) z))| := abs_sub _ _
    _ = |Laplacian.laplacian (cutoff δ T ξ) z| *|jacobi δ ξ i z|+
        2*|fderiv ℝ (jacobi δ ξ i) z (gradient (cutoff δ T ξ) z)| := by
      rw [abs_mul,abs_neg,abs_mul]; norm_num
    _ ≤ _ := by nlinarith [abs_nonneg (Laplacian.laplacian (cutoff δ T ξ) z)]

theorem basis_eventually_eq {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3)
    {z : ℂ} (hz : ‖z-ξ‖<δ*Real.exp 1) : basis δ T ξ i =ᶠ[𝓝 z] jacobi δ ξ i := by
  filter_upwards [isOpen_ball.mem_nhds (show z∈ball ξ (δ*Real.exp 1) by
    simpa only [mem_ball,dist_eq_norm] using hz)] with x hx
  have hc : cutoff δ T ξ x=1 := PDELibNextR31.LogCutoff.cutoff_one (by positivity) hT ξ
    (by simpa only [mem_ball,dist_eq_norm] using (show dist x ξ<δ*Real.exp 1 from hx).le)
  simp only [basis,hc,one_mul]

theorem defect_zero_inner {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3)
    {z : ℂ} (hz : ‖z-ξ‖<δ*Real.exp 1) : defect δ T ξ i z=0 := by
  have hb := basis_eventually_eq hδ hT ξ i hz
  unfold defect source
  rw [(laplacian_congr_nhds hb).eq_of_nhds,hb.eq_of_nhds,
    PDELibNextR30.JacobiDefectModes.jacobi_equation hδ]
  exact sub_self _

theorem defect_zero_outer {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3)
    {z : ℂ} (hz : (δ*Real.exp 1)*Real.exp T<‖z-ξ‖) : defect δ T ξ i z=0 := by
  have hb : z∉tsupport (basis δ T ξ i) := by
    intro h
    have hh := PDELibNextR31.LogJacobi.basis_tsupport hδ hT ξ i h
    exact (not_le.mpr hz) (by simpa only [mem_closedBall,dist_eq_norm] using hh)
  have hs : z∉tsupport (source δ T ξ i) := fun h => hb (source_support_subset δ T ξ i h)
  simp only [defect,image_eq_zero_of_notMem_tsupport hs,image_eq_zero_of_notMem_tsupport hb,
    mul_zero,sub_zero]

/-- The support statement is a genuine closed annulus inclusion. -/
theorem defect_tsupport_annulus {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    tsupport (defect δ T ξ i)⊆
      {z : ℂ | δ*Real.exp 1≤‖z-ξ‖ ∧ ‖z-ξ‖≤(δ*Real.exp 1)*Real.exp T} := by
  apply closure_minimal
  · intro z hz
    constructor
    · by_contra hn
      exact hz (defect_zero_inner hδ hT ξ i (lt_of_not_ge hn))
    · by_contra hn
      exact hz (defect_zero_outer hδ hT ξ i (lt_of_not_ge hn))
  · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- All three genuine spatial derivatives have a common critical tail bound. -/
theorem jacobi_gradient_tail {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3)
    (hr : δ≤‖z-ξ‖) : ‖fderiv ℝ (jacobi δ ξ i) z‖≤10/‖z-ξ‖ := by
  have hpos : 0<‖z-ξ‖ := hδ.trans_le hr
  by_cases hi : i=0
  · subst i
    apply (PDELibNextR31.JacobiGradientDecay.dilation_gradient_tail hδ ξ z hpos).trans
    apply (div_le_div_iff₀ (pow_pos hpos 3) hpos).mpr
    have hs : δ^2≤‖z-ξ‖^2 := (sq_le_sq₀ hδ.le hpos.le).mpr hr
    nlinarith [mul_nonneg (show 0≤10*‖z-ξ‖^2-8*δ^2 by nlinarith) hpos.le]
  · apply (PDELibNextR31.JacobiGradientDecay.translation_gradient_tail hδ ξ z i hi hpos).trans
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) hpos).mpr
    nlinarith

end PDELibNextR32.LogDefect
