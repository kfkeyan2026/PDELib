import PDELib.Elliptic.DiskPoisson

/-!
# Actual logarithmic potential bounds

Original private PDELib R26 proofs by OpenAI Codex /compact_rebuild_r26.
We use Mathlib's Haar change of variables and Bochner integration and the
fixed DifferentialGeometry proof of local integrability of the planar log.
The potential is the existing, normalized physical logarithmic convolution.
No integrability, operator bound, or compactness is supplied as a hypothesis.
Personal research use only; preserve inherited authorship and notices.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology Convolution
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR26.PoissonPotentialBounds

def convolution (k g : ℂ → ℝ) (x : ℂ) : ℝ := ∫ y, k (x-y)*g y

theorem convolution_eq (k g : ℂ → ℝ) :
    convolution k g = k ⋆[ContinuousLinearMap.mul ℝ ℝ] g := by
  funext x
  exact (convolution_mul_swap (f := k) (g := g)).symm

theorem convolution_integrable {k g : ℂ → ℝ} (hk : Integrable k)
    (hg : Continuous g) {M : ℝ} (hbound : ∀ y, ‖g y‖ ≤ M) (x : ℂ) :
    Integrable (fun y => k (x-y)*g y) := by
  refine ((hk.comp_sub_left x).norm.mul_const M).mono'
    ((hk.comp_sub_left x).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)

theorem convolution_continuous {k g : ℂ → ℝ} (hk : Integrable k)
    (hg : Continuous g) {M : ℝ} (hbound : ∀ y, ‖g y‖ ≤ M) :
    Continuous (convolution k g) := by
  rw [convolution_eq]
  exact (show BddAbove (range fun x => ‖g x‖) from ⟨M, by
    rintro _ ⟨x,rfl⟩; exact hbound x⟩).continuous_convolution_right_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ) hk hg

theorem convolution_norm_le {k g : ℂ → ℝ} (hk : Integrable k)
    (hg : Continuous g) {M : ℝ} (hbound : ∀ y, ‖g y‖ ≤ M) (x : ℂ) :
    ‖convolution k g x‖ ≤ (∫ y, ‖k y‖)*M := by
  calc
    ‖convolution k g x‖ ≤ ∫ y, ‖k (x-y)*g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖k (x-y)‖*M := by
      apply integral_mono (convolution_integrable hk hg hbound x).norm
        ((hk.comp_sub_left x).norm.mul_const M)
      intro y
      change ‖k (x-y)*g y‖ ≤ ‖k (x-y)‖*M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)
    _ = (∫ y, ‖k y‖)*M := by
      rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖k y‖)]

theorem convolution_sub {k f g : ℂ → ℝ} (hk : Integrable k)
    (hf : Continuous f) (hg : Continuous g) {M N : ℝ}
    (hfb : ∀ y, ‖f y‖ ≤ M) (hgb : ∀ y, ‖g y‖ ≤ N) :
    convolution k (f-g) = convolution k f-convolution k g := by
  funext x
  simp only [convolution, Pi.sub_apply, mul_sub]
  exact integral_sub (convolution_integrable hk hf hfb x)
    (convolution_integrable hk hg hgb x)

def truncatedLog (B : ℝ) : ℂ → ℝ :=
  (closedBall 0 B).indicator (fun z => Real.log ‖z‖)

theorem truncatedLog_integrable (B : ℝ) : Integrable (truncatedLog B) :=
  (locallyIntegrable_log_norm_complex.integrableOn_isCompact
    (isCompact_closedBall 0 B)).integrable_indicator isClosed_closedBall.measurableSet

theorem potential_truncated {f : ℂ → ℝ} {R S : ℝ}
    (hs : tsupport f ⊆ closedBall 0 S) {x : ℂ} (hx : ‖x‖ ≤ R) :
    PDELib.Elliptic.DiskPoisson.potential f x =
      -(2*Real.pi)⁻¹*convolution (truncatedLog (R+S)) f x := by
  unfold PDELib.Elliptic.DiskPoisson.potential
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [convolution_mul_swap]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport f
  · have hy' : ‖y‖ ≤ S := by simpa using hs hy
    have hxy : x-y ∈ closedBall (0 : ℂ) (R+S) := by
      simpa using (norm_sub_le x y).trans (add_le_add hx hy')
    simp [truncatedLog, hxy]
  · simp [image_eq_zero_of_notMem_tsupport hy]

def kernelBound (B : ℝ) : ℝ := ‖-(2*Real.pi)⁻¹‖*(∫ y, ‖truncatedLog B y‖)

theorem kernelBound_nonneg (B : ℝ) : 0 ≤ kernelBound B := by
  exact mul_nonneg (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))

theorem potential_norm_le {f : ℂ → ℝ} (hf : Continuous f) {R S M : ℝ}
    (hs : tsupport f ⊆ closedBall 0 S) (hb : ∀ y, ‖f y‖ ≤ M)
    {x : ℂ} (hx : ‖x‖ ≤ R) :
    ‖PDELib.Elliptic.DiskPoisson.potential f x‖ ≤ kernelBound (R+S)*M := by
  rw [potential_truncated hs hx, norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (convolution_norm_le (truncatedLog_integrable _) hf hb x) (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm

theorem potential_continuous {f : ℂ → ℝ} (hc : HasCompactSupport f)
    (hf : Continuous f) : Continuous (PDELib.Elliptic.DiskPoisson.potential f) := by
  unfold PDELib.Elliptic.DiskPoisson.potential
  exact (hc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    locallyIntegrable_log_norm_complex hf).const_smul _

theorem potential_sub {f g : ℂ → ℝ} (hfc : HasCompactSupport f) (hf : Continuous f)
    (hgc : HasCompactSupport g) (hg : Continuous g) :
    PDELib.Elliptic.DiskPoisson.potential (f-g) =
    PDELib.Elliptic.DiskPoisson.potential f-PDELib.Elliptic.DiskPoisson.potential g := by
  funext x
  simp only [PDELib.Elliptic.DiskPoisson.potential, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', Pi.sub_apply, mul_sub]
  have hfi : Integrable (fun t : ℂ => Real.log ‖t‖*f (x-t)) :=
    hfc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      locallyIntegrable_log_norm_complex hf x
  have hgi : Integrable (fun t : ℂ => Real.log ‖t‖*g (x-t)) :=
    hgc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      locallyIntegrable_log_norm_complex hg x
  rw [integral_sub hfi hgi, mul_sub]

theorem potential_sub_norm_le {f g : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hgc : HasCompactSupport g) (hg : Continuous g) {R S M : ℝ}
    (hfs : tsupport f ⊆ closedBall 0 S) (hgs : tsupport g ⊆ closedBall 0 S)
    (hb : ∀ y, ‖f y-g y‖ ≤ M) {x : ℂ} (hx : ‖x‖ ≤ R) :
    ‖PDELib.Elliptic.DiskPoisson.potential f x-
      PDELib.Elliptic.DiskPoisson.potential g x‖ ≤ kernelBound (R+S)*M := by
  rw [← Pi.sub_apply, ← potential_sub hfc hf hgc hg]
  exact potential_norm_le (hf.sub hg)
    ((tsupport_sub f g).trans (union_subset hfs hgs)) hb hx

end PDELibNextR26.PoissonPotentialBounds
