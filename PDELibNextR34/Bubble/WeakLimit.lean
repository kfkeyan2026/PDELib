import PDELibNextR22.Bubble.SmoothWeakEquation
import PDELibNextR33.Bubble.WholePlaneWeak
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual weak PDEs pass to pointwise limits on exhausting planar domains

Original private PDELib R34 proofs by OpenAI Codex (contributor weak_limit_r34).
Every convergence statement concerns genuine Lebesgue pairings with actual
compact tests. Dominating functions are constructed from local physical
bounds; no limiting PDE, integral convergence, derivative bound, or compactness
is supplied as a hypothesis. The original weak equation is allowed to hold
only on expanding domains and the potential may vary. Continuity of the limit
is not needed for this passage; it is separate from compactness and kernel
classification. Mathlib dominated convergence and all inherited PDELib and
DifferentialGeometry authorship/license notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR34.WeakLimit
open PDELibNextR15.WeakRemovableBasic
open PDELibNextR14.PhysicalWeakGeometry (laplacian_continuous laplacian_support)
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)

/-- Physical fields have one bound on each fixed compact set, uniform in the
sequence index. This is a bound, not an equicontinuity or compactness premise. -/
def LocallyBounded (f : ℕ → ℂ → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → |f n x| ≤ M

/-- Every fixed compact physical test support eventually lies in the domain. -/
def Exhausts (Ω : ℕ → Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, K ⊆ Ω n

theorem locallyBounded_of_bound {f : ℕ → ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ n x, |f n x| ≤ M) : LocallyBounded f :=
  fun _ _ => ⟨M,hM,fun n x _ => hb n x⟩

/-- Uniform physical bounds are preserved by actual pointwise convergence. -/
theorem limit_bound {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {M : ℝ}
    (hb : ∀ n x, |f n x| ≤ M)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : ℂ) : |g x| ≤ M :=
  le_of_tendsto (ht x).abs (Eventually.of_forall fun n => hb n x)

/-- A genuine compact volume pairing converges from bounds only on the actual
test support. No regularity or integrability is assumed for the limiting field. -/
theorem pairing_tendsto {f : ℕ → ℂ → ℝ} {g q : ℂ → ℝ} {M : ℝ}
    (hf : ∀ n, Continuous (f n)) (hq : Continuous q) (hc : HasCompactSupport q)
    (hb : ∀ n x, x ∈ tsupport q → |f n x| ≤ M)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x*q x) atTop (𝓝 (∫ x,g x*q x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => M*|q x|)
  · intro n
    exact ((hf n).mul hq).aestronglyMeasurable
  · exact (hq.integrable_of_hasCompactSupport hc).norm.const_mul M
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hx : x ∈ tsupport q
      · exact mul_le_mul_of_nonneg_right (hb n x hx) (abs_nonneg _)
      · simp only [image_eq_zero_of_notMem_tsupport hx,abs_zero,mul_zero,le_refl]
  · exact Eventually.of_forall fun x => (ht x).mul_const (q x)

theorem pairing_tendsto_locallyBounded {f : ℕ → ℂ → ℝ} {g q : ℂ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hq : Continuous q) (hc : HasCompactSupport q)
    (hb : LocallyBounded f)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x*q x) atTop (𝓝 (∫ x,g x*q x)) := by
  obtain ⟨M,_,hM⟩ := hb (tsupport q) hc
  exact pairing_tendsto hf hq hc hM ht

/-- The full varying-potential adjoint pairing converges. Its dominating
function is explicitly built from the compact test and two local bounds. -/
theorem adjoint_pairing_tendsto {u V : ℕ → ℂ → ℝ} {v W φ : ℂ → ℝ}
    (hu : ∀ n, Continuous (u n)) (hV : ∀ n, Continuous (V n))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (bu : LocallyBounded u) (bV : LocallyBounded V)
    (tu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (tV : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (W x))) :
    Tendsto (fun n => ∫ x,u n x*adjoint (V n) φ x) atTop
      (𝓝 (∫ x,v x*adjoint W φ x)) := by
  obtain ⟨M,hM,bM⟩ := bu (tsupport φ) hc
  obtain ⟨B,hB,bB⟩ := bV (tsupport φ) hc
  have hl := laplacian_continuous hφ
  have hcl : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support
  apply tendsto_integral_of_dominated_convergence
    (fun x => M*(|Laplacian.laplacian φ x|+B*|φ x|))
  · intro n
    exact ((hu n).mul (hl.add ((hV n).mul hφ.continuous))).aestronglyMeasurable
  · exact ((hl.integrable_of_hasCompactSupport hcl).norm.add
      ((hφ.continuous.integrable_of_hasCompactSupport hc).norm.const_mul B)).const_mul M
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hx : x∈tsupport φ
      · have hA : |adjoint (V n) φ x| ≤ |Laplacian.laplacian φ x|+B*|φ x| := by
          apply (abs_add_le _ _).trans
          rw [abs_mul]
          exact add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_right (bB n x hx) (abs_nonneg _))
        exact mul_le_mul (bM n x hx) hA (abs_nonneg _) hM
      · have hz : adjoint (V n) φ x=0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hx (adjoint_support (V n) φ hm))
        rw [hz,abs_zero,mul_zero]
        positivity
  · exact Eventually.of_forall fun x =>
      (tu x).mul (tendsto_const_nhds.add ((tV x).mul_const (φ x)))

/-- Actual C²-tested equations on exhausting domains pass to the whole plane.
The domains need not be nested and no equation is assumed for the limit. -/
theorem c2_limit {Ω : ℕ → Set ℂ} {u V F : ℕ → ℂ → ℝ} {v W G : ℂ → ℝ}
    (hΩ : Exhausts Ω) (hu : ∀ n, Continuous (u n))
    (hV : ∀ n, Continuous (V n)) (hF : ∀ n, Continuous (F n))
    (bu : LocallyBounded u) (bV : LocallyBounded V) (bF : LocallyBounded F)
    (tu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (tV : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (W x)))
    (tF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hw : ∀ n, C2WeakOn (Ω n) (u n) (V n) (F n)) :
    C2WeakOn univ v W G := by
  intro φ hφ hc _
  have hL := adjoint_pairing_tendsto hu hV hφ hc bu bV tu tV
  have hR := pairing_tendsto_locallyBounded hF hφ.continuous hc bF tF
  have he : (fun n => ∫ x,u n x*adjoint (V n) φ x) =ᶠ[atTop]
      (fun n => ∫ x,F n x*φ x) := by
    filter_upwards [hΩ (tsupport φ) hc] with n hn
    exact hw n φ hφ hc hn
  exact tendsto_nhds_unique hL (hR.congr' he.symm)

/-- Specialization to the actual limiting bubble coefficient and vanishing
physical source. The output is precisely R33's whole-plane weak equation. -/
theorem bubble_limit {δ : ℝ} (ξ : ℂ) {Ω : ℕ → Set ℂ}
    {u V F : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hΩ : Exhausts Ω) (hu : ∀ n, Continuous (u n))
    (hV : ∀ n, Continuous (V n)) (hF : ∀ n, Continuous (F n))
    (bu : LocallyBounded u) (bV : LocallyBounded V) (bF : LocallyBounded F)
    (tu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (tV : ∀ x, Tendsto (fun n => V n x) atTop
      (𝓝 (Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x))))
    (tF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0))
    (hw : ∀ n, C2WeakOn (Ω n) (u n) (V n) (F n)) :
    PDELibNextR33.WholePlaneWeak.Equation δ ξ v := by
  have H := c2_limit hΩ hu hV hF bu bV bF tu tV tF hw
  intro φ hφ hc
  simpa only [zero_mul,integral_zero] using H φ hφ hc (subset_univ _)

end PDELibNextR34.WeakLimit
