import PDELibNextR26.Bubble.PoissonPotentialBounds
import PDELibNextR8.Bubble.HarmonicLift

/-!
# Actual closed-domain logarithmic potential and uniform source convergence

Original private PDELib R26 proofs by OpenAI Codex /compact_rebuild_r26.
This is the normalized physical logarithmic convolution, restricted to the
original compact domain closure. Uniform convergence is proved from the
integrable truncated kernel bound and a common support ball.
Personal research use only; retain Mathlib and DifferentialGeometry credits.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR26.PoissonPotentialMaps
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicLift
open PoissonPotentialBounds

def potentialOn (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) : C(closure D.region,ℝ) where
  toFun x := PDELib.Elliptic.DiskPoisson.potential f x
  continuous_toFun := (potential_continuous hc hf).comp continuous_subtype_val

@[simp] theorem potentialOn_apply (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (x : closure D.region) :
    potentialOn D hc hf x = PDELib.Elliptic.DiskPoisson.potential f x := rfl

theorem potentialOn_norm_le (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) {R S M : ℝ}
    (hM : 0 ≤ M) (hR : ∀ x ∈ closure D.region, ‖x‖ ≤ R)
    (hs : tsupport f ⊆ closedBall 0 S) (hb : ∀ y, ‖f y‖ ≤ M) :
    ‖potentialOn D hc hf‖ ≤ kernelBound (R+S)*M := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (kernelBound_nonneg _) hM)).mpr
  intro x
  exact potential_norm_le hf hs hb (hR x x.property)

theorem potentialOn_sub_norm_le (D : Domain) {f g : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hgc : HasCompactSupport g) (hg : Continuous g) {R S M : ℝ}
    (hM : 0 ≤ M) (hR : ∀ x ∈ closure D.region, ‖x‖ ≤ R)
    (hfs : tsupport f ⊆ closedBall 0 S) (hgs : tsupport g ⊆ closedBall 0 S)
    (hb : ∀ y, ‖f y-g y‖ ≤ M) :
    ‖potentialOn D hfc hf-potentialOn D hgc hg‖ ≤ kernelBound (R+S)*M := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (kernelBound_nonneg _) hM)).mpr
  intro x
  exact potential_sub_norm_le hfc hf hgc hg hfs hgs hb (hR x x.property)

theorem potentialOn_tendsto_of_ball (D : Domain) {f : ℂ → ℝ} {F : ℕ → ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    (hFc : ∀ n, HasCompactSupport (F n)) (hF : ∀ n, Continuous (F n))
    (hconv : TendstoUniformly F f atTop) {S : ℝ}
    (hfs : tsupport f ⊆ closedBall 0 S)
    (hFs : ∀ᶠ n in atTop, tsupport (F n) ⊆ closedBall 0 S) :
    Tendsto (fun n => potentialOn D (hFc n) (hF n)) atTop
      (𝓝 (potentialOn D hc hf)) := by
  obtain ⟨R,_,hR⟩ := D.compact.isBounded.exists_pos_norm_le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := kernelBound (R+S)
  have hC : 0 ≤ C := kernelBound_nonneg _
  let η := ε/(C+1)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [hFs, Metric.tendstoUniformly_iff.mp hconv η hη] with n hn hfn
  have hb : ∀ y, ‖F n y-f y‖ ≤ η := by
    intro y
    simpa only [dist_eq_norm, norm_sub_rev] using (hfn y).le
  have h := potentialOn_sub_norm_le D (hFc n) (hF n) hc hf hη.le hR hn hfs hb
  rw [dist_eq_norm]
  refine h.trans_lt ?_
  have hi : η*(C+1)=ε := div_mul_cancel₀ ε (by positivity)
  nlinarith

theorem potentialOn_tendsto (D : Domain) {f : ℂ → ℝ} {F : ℕ → ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    (hFc : ∀ n, HasCompactSupport (F n)) (hF : ∀ n, Continuous (F n))
    {K : Set ℂ} (hK : IsCompact K) (hfs : tsupport f ⊆ K)
    (hFs : ∀ᶠ n in atTop, tsupport (F n) ⊆ K)
    (hconv : TendstoUniformly F f atTop) :
    Tendsto (fun n => potentialOn D (hFc n) (hF n)) atTop
      (𝓝 (potentialOn D hc hf)) := by
  obtain ⟨S,_,hS⟩ := hK.isBounded.exists_pos_norm_le
  have hKS : K ⊆ closedBall (0 : ℂ) S := by
    intro x hx
    simpa using hS x hx
  exact potentialOn_tendsto_of_ball D hc hf hFc hF hconv (hfs.trans hKS)
    (hFs.mono fun _ hn => hn.trans hKS)

end PDELibNextR26.PoissonPotentialMaps
