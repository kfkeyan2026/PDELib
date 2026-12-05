import PDELibNextR26.Bubble.PoissonPotentialMaps
import PDELibNextR26.Bubble.L1Translation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of the actual logarithmic potential family

Original private PDELib R26 proofs by OpenAI Codex /compact_rebuild_r26.
L¹ translation continuity of the truncated logarithmic kernel gives a
modulus uniform over all bounded sources supported in one compact set.
The actual compactness conclusion then follows from Mathlib's Arzelà–Ascoli
theorem (S. Gouëzel, M. Carneiro, Y. Kudryashov, H. Macbeth).
No source derivative, equicontinuity, or compactness is assumed.
Personal research use only; preserve all upstream and inherited credits.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace PDELibNextR26.PoissonPotentialCompact
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicLift
open PoissonPotentialBounds PoissonPotentialMaps

theorem convolution_variation_le {k g : ℂ → ℝ} (hk : Integrable k)
    (hg : Continuous g) {M : ℝ} (hbound : ∀ y, ‖g y‖ ≤ M) (x y : ℂ) :
    ‖convolution k g x-convolution k g y‖ ≤
      (∫ t, ‖k (x-t)-k (y-t)‖)*M := by
  unfold PoissonPotentialBounds.convolution
  rw [← integral_sub
    (convolution_integrable hk hg hbound x) (convolution_integrable hk hg hbound y)]
  have hid : (fun t => k (x-t)*g t-k (y-t)*g t) =
      (fun t => (k (x-t)-k (y-t))*g t) := by
    funext t
    ring
  rw [hid]
  calc
    ‖∫ t, (k (x-t)-k (y-t))*g t‖ ≤ ∫ t, ‖(k (x-t)-k (y-t))*g t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖k (x-t)-k (y-t)‖*M := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (((hk.comp_sub_left x).sub (hk.comp_sub_left y)).norm.mul_const M)
      filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _)
    _ = (∫ t, ‖k (x-t)-k (y-t)‖)*M := integral_mul_const _ _

theorem potential_variation_le {f : ℂ → ℝ} (hf : Continuous f) {R S M : ℝ}
    (hs : tsupport f ⊆ closedBall 0 S) (hb : ∀ t, ‖f t‖ ≤ M)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖PDELib.Elliptic.DiskPoisson.potential f x-
        PDELib.Elliptic.DiskPoisson.potential f y‖ ≤
      ‖-(2*Real.pi)⁻¹‖*(∫ t,
        ‖truncatedLog (R+S) (x-t)-truncatedLog (R+S) (y-t)‖)*M := by
  rw [potential_truncated hs hx, potential_truncated hs hy, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (convolution_variation_le (truncatedLog_integrable _) hf hb x y) (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm

theorem potentialOn_equicontinuous (D : Domain) {ι : Type*} (F : ι → ℂ → ℝ)
    (hFc : ∀ i, HasCompactSupport (F i)) (hF : ∀ i, Continuous (F i))
    {K : Set ℂ} (hK : IsCompact K) (hs : ∀ i, tsupport (F i) ⊆ K)
    {M : ℝ} (hb : ∀ i t, ‖F i t‖ ≤ M) :
    Equicontinuous (fun i => (potentialOn D (hFc i) (hF i) : closure D.region → ℝ)) := by
  obtain ⟨R,_,hR⟩ := D.compact.isBounded.exists_pos_norm_le
  obtain ⟨S,_,hS⟩ := hK.isBounded.exists_pos_norm_le
  have hFS (i : ι) : tsupport (F i) ⊆ closedBall (0 : ℂ) S := by
    intro x hx
    simpa using hS x (hs i hx)
  intro y
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  have ht := (L1Translation.integral_norm_sub_left_tendsto
    (truncatedLog_integrable (R+S)) (y : ℂ)).comp
      continuous_subtype_val.continuousAt
  have ht' : Tendsto (fun x : closure D.region =>
      ‖-(2*Real.pi)⁻¹‖*(∫ t,
        ‖truncatedLog (R+S) ((x : ℂ)-t)-truncatedLog (R+S) ((y : ℂ)-t)‖)*M)
      (𝓝 y) (𝓝 0) := by
    simpa using (ht.const_mul ‖-(2*Real.pi)⁻¹‖).mul_const M
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with x hx
  intro i
  rw [dist_comm, dist_eq_norm]
  exact (potential_variation_le (hF i) (hFS i) (hb i)
    (hR x x.property) (hR y y.property)).trans_lt hx

/-- Every bounded family of continuous sources supported in a fixed compact
set has relatively compact actual logarithmic potentials on the closure. -/
theorem potentialOn_isCompact_closure_range (D : Domain) {ι : Type*} (F : ι → ℂ → ℝ)
    (hFc : ∀ i, HasCompactSupport (F i)) (hF : ∀ i, Continuous (F i))
    {K : Set ℂ} (hK : IsCompact K) (hs : ∀ i, tsupport (F i) ⊆ K)
    {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ i t, ‖F i t‖ ≤ M) :
    IsCompact (closure (range (fun i => potentialOn D (hFc i) (hF i)))) := by
  obtain ⟨R,_,hR⟩ := D.compact.isBounded.exists_pos_norm_le
  obtain ⟨S,_,hS⟩ := hK.isBounded.exists_pos_norm_le
  let P := fun i => potentialOn D (hFc i) (hF i)
  let e := ContinuousMap.isometryEquivBoundedOfCompact (closure D.region) ℝ
  let B := range (fun i => e (P i))
  have hpoint : ∀ (g : (closure D.region) →ᵇ ℝ) (x : closure D.region),
      g ∈ B → g x ∈ closedBall (0 : ℝ) (kernelBound (R+S)*M) := by
    rintro g x ⟨i,rfl⟩
    have hfs : tsupport (F i) ⊆ closedBall (0 : ℂ) S := by
      intro z hz
      simpa using hS z (hs i hz)
    change dist (PDELib.Elliptic.DiskPoisson.potential (F i) x) 0 ≤ kernelBound (R+S)*M
    simpa only [dist_zero_right] using
      potential_norm_le (hF i) hfs (hb i) (hR x x.property)
  have heq : Equicontinuous ((↑) : B → closure D.region → ℝ) := by
    have H := potentialOn_equicontinuous D F hFc hF hK hs hb
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (H x) ε hε] with y hy
    rintro ⟨g,i,rfl⟩
    exact hy i
  have hc := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℝ) (kernelBound (R+S)*M)) (isCompact_closedBall _ _) B hpoint heq
  apply e.toHomeomorph.isCompact_image.mp
  rw [e.toHomeomorph.image_closure]
  convert hc using 1
  congr 1
  ext g
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨P i,⟨i,rfl⟩,rfl⟩

end PDELibNextR26.PoissonPotentialCompact
