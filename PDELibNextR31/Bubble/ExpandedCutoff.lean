import PDELibNextR30.Bubble.JacobiDefect

/-!
# Independent cutoff radius for the actual physical Jacobi modes

Original private PDELib R31 proofs by OpenAI Codex (contributor expanded_cutoff_r31).
The bubble scale δ is held fixed while the cutoff radius is Rδ exp(1).
Mathlib's actual smooth bump, the already proved rational Liouville modes,
and their actual Jacobi equation are reused. For R≥1 the original physical
moments and their computed Gram matrix are unchanged. The differentiated
cutoff defect has proved annular support; no inverse or smallness estimate
is assumed. Preserve all inherited PDELib, Mathlib and DifferentialGeometry
source, author and license notices. Personal research use only; no external
publication or transmission.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR31.ExpandedCutoff
open PDELibNextR28.BubbleMomentModes (jacobi weight gram)
open PDELibNextR28.EnergyJacobi (coefficient)

/-- Independent radius parameter: the actual mode still has bubble scale δ. -/
def cutoff {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) : ContDiffBump ξ :=
  PDELibNextR29.SmoothBubbleBasis.cutoff (mul_pos hR hδ) ξ

def basis {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  cutoff hδ hR ξ x * jacobi δ ξ i x

theorem basis_smooth {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (i : Fin 3) (n : ℕ∞) : ContDiff ℝ n (basis hδ hR ξ i) :=
  (cutoff hδ hR ξ).contDiff.mul (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i n)

theorem basis_continuous {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (i : Fin 3) : Continuous (basis hδ hR ξ i) := (basis_smooth hδ hR ξ i 0).continuous

theorem basis_compact {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (i : Fin 3) : HasCompactSupport (basis hδ hR ξ i) :=
  (cutoff hδ hR ξ).hasCompactSupport.mul_right

theorem basis_tsupport {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    tsupport (basis hδ hR ξ i) ⊆ closedBall ξ (2*((R*δ)*Real.exp 1)) :=
  tsupport_mul_subset_left.trans (by rw [(cutoff hδ hR ξ).tsupport_eq]; rfl)

theorem basis_zero {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) {x : ℂ}
    (hx : 2*((R*δ)*Real.exp 1)≤‖x-ξ‖) : basis hδ hR ξ i x=0 := by
  have hz : cutoff hδ hR ξ x=0 := (cutoff hδ hR ξ).zero_of_le_dist (by
    simpa only [cutoff,PDELibNextR29.SmoothBubbleBasis.cutoff,dist_eq_norm] using hx)
  simp only [basis,hz,zero_mul]

theorem basis_abs_le {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) (x : ℂ) :
    |basis hδ hR ξ i x|≤1 := by
  rw [basis,abs_mul,abs_of_nonneg (cutoff hδ hR ξ).nonneg]
  exact (mul_le_mul_of_nonneg_left
    (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i x)
    (cutoff hδ hR ξ).nonneg).trans (by simpa using (cutoff hδ hR ξ).le_one)

/-- Increasing the independent radius leaves the old physical moment support uncut. -/
theorem weight_basis {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (hR1 : 1≤R)
    (ξ : ℂ) (i j : Fin 3) (x : ℂ) :
    weight δ ξ i x*basis hδ hR ξ j x=weight δ ξ i x*jacobi δ ξ j x := by
  by_cases hx : ‖x-ξ‖≤δ*Real.exp 1
  · have hr : δ*Real.exp 1≤(R*δ)*Real.exp 1 := by
      nlinarith [Real.exp_pos (1:ℝ),mul_nonneg (sub_nonneg.mpr hR1)
        (mul_nonneg hδ.le (Real.exp_pos (1:ℝ)).le)]
    have h : cutoff hδ hR ξ x=1 := (cutoff hδ hR ξ).one_of_mem_closedBall (by
      simpa only [cutoff,PDELibNextR29.SmoothBubbleBasis.cutoff,mem_closedBall,dist_eq_norm]
        using hx.trans hr)
    simp only [basis,h,one_mul]
  · simp only [PDELibNextR28.BubbleMomentModes.weight_outer hδ ξ i (le_of_not_ge hx),zero_mul]

theorem product_integrable {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (hR1 : 1≤R)
    (ξ : ℂ) (i j : Fin 3) : Integrable (fun x => weight δ ξ i x*basis hδ hR ξ j x) := by
  simp_rw [weight_basis hδ hR hR1]
  exact PDELibNextR28.BubbleMomentModes.product_integrable hδ ξ i j

/-- The already computed physical Gram persists exactly; it is not an added assumption. -/
theorem basis_gram {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (hR1 : 1≤R)
    (ξ : ℂ) (i j : Fin 3) :
    (∫ x,weight δ ξ i x*basis hδ hR ξ j x)=if i=j then gram i else 0 := by
  simp_rw [weight_basis hδ hR hR1]
  exact PDELibNextR28.BubbleMomentModes.actual_gram hδ ξ i j

@[simp] theorem cutoff_one {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    cutoff hδ (by norm_num : (0:ℝ)<1) ξ=PDELibNextR29.SmoothBubbleBasis.cutoff hδ ξ := by
  unfold cutoff PDELibNextR29.SmoothBubbleBasis.cutoff
  congr 1 <;> simp

@[simp] theorem basis_one {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    basis hδ (by norm_num : (0:ℝ)<1) ξ i=PDELibNextR29.SmoothBubbleBasis.basis hδ ξ i := by
  funext x
  simp only [basis,cutoff_one,PDELibNextR29.SmoothBubbleBasis.basis]

/-- Actual negative Laplacian, with the independently chosen cutoff radius. -/
def source {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  -Laplacian.laplacian (basis hδ hR ξ i) x

theorem source_smooth {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    ContDiff ℝ ∞ (source hδ hR ξ i) :=
  (PDELibNextR29.SmoothBubbleSourcePoisson.laplacian_smooth (basis_smooth hδ hR ξ i ⊤)).neg

theorem source_continuous {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    Continuous (source hδ hR ξ i) := (source_smooth hδ hR ξ i).continuous

theorem source_support_subset {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    tsupport (source hδ hR ξ i) ⊆ tsupport (basis hδ hR ξ i) := by
  change tsupport (-Laplacian.laplacian (basis hδ hR ξ i)) ⊆ _
  rw [tsupport_neg]
  exact tsupport_laplacian_subset _

theorem source_compact {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (source hδ hR ξ i) :=
  (basis_compact hδ hR ξ i).of_isClosed_subset (isClosed_tsupport _) (source_support_subset hδ hR ξ i)

def defect {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  source hδ hR ξ i x-coefficient δ ξ x*basis hδ hR ξ i x

theorem defect_smooth {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    ContDiff ℝ ∞ (defect hδ hR ξ i) :=
  (source_smooth hδ hR ξ i).sub
    ((PDELibNextR30.JacobiDefect.coefficient_smooth hδ ξ ⊤).mul (basis_smooth hδ hR ξ i ⊤))

theorem defect_compact {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (defect hδ hR ξ i) :=
  (source_compact hδ hR ξ i).sub ((basis_compact hδ hR ξ i).mul_left)

theorem basis_eventually_eq {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3)
    {z : ℂ} (hz : ‖z-ξ‖<(R*δ)*Real.exp 1) : basis hδ hR ξ i =ᶠ[𝓝 z] jacobi δ ξ i := by
  have hcut := (cutoff hδ hR ξ).eventuallyEq_one_of_mem_ball (by
    simpa only [cutoff,PDELibNextR29.SmoothBubbleBasis.cutoff,mem_ball,dist_eq_norm] using hz)
  filter_upwards [hcut] with x hx
  simp only [basis,hx,Pi.one_apply,one_mul]

theorem defect_zero_inner {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3)
    {z : ℂ} (hz : ‖z-ξ‖<(R*δ)*Real.exp 1) : defect hδ hR ξ i z=0 := by
  have hb := basis_eventually_eq hδ hR ξ i hz
  unfold defect source
  rw [(laplacian_congr_nhds hb).eq_of_nhds,hb.eq_of_nhds,
    PDELibNextR30.JacobiDefectModes.jacobi_equation hδ]
  exact sub_self _

theorem defect_zero_outer {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3)
    {z : ℂ} (hz : 2*((R*δ)*Real.exp 1)<‖z-ξ‖) : defect hδ hR ξ i z=0 := by
  have hnot : z∉tsupport (source hδ hR ξ i) := by
    intro h
    have hh := basis_tsupport hδ hR ξ i (source_support_subset hδ hR ξ i h)
    exact (not_le.mpr hz) (by simpa only [mem_closedBall,dist_eq_norm] using hh)
  simp only [defect,image_eq_zero_of_notMem_tsupport hnot,basis_zero hδ hR ξ i hz.le,
    mul_zero,sub_zero]

/-- The true differentiated error is supported within the transition annulus. -/
theorem defect_tsupport_annulus {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    tsupport (defect hδ hR ξ i) ⊆
      {z : ℂ | (R*δ)*Real.exp 1≤‖z-ξ‖ ∧ ‖z-ξ‖≤2*((R*δ)*Real.exp 1)} := by
  apply closure_minimal
  · intro z hz
    constructor
    · by_contra hn
      exact hz (defect_zero_inner hδ hR ξ i (lt_of_not_ge hn))
    · by_contra hn
      exact hz (defect_zero_outer hδ hR ξ i (lt_of_not_ge hn))
  · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

theorem source_eq_potential_add_defect {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (ξ : ℂ) (i : Fin 3) (z : ℂ) :
    source hδ hR ξ i z=coefficient δ ξ z*basis hδ hR ξ i z+defect hδ hR ξ i z := by
  unfold defect
  ring

@[simp] theorem source_one {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    source hδ (by norm_num : (0:ℝ)<1) ξ i=PDELibNextR29.SmoothBubbleSource.source hδ ξ i := by
  funext x
  change -Laplacian.laplacian (basis hδ (by norm_num : (0:ℝ)<1) ξ i) x = _
  rw [basis_one]
  rfl

@[simp] theorem defect_one {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    defect hδ (by norm_num : (0:ℝ)<1) ξ i=PDELibNextR30.JacobiDefect.defect hδ ξ i := by
  funext z
  simp only [defect,source_one,basis_one,PDELibNextR30.JacobiDefect.defect]

end PDELibNextR31.ExpandedCutoff
