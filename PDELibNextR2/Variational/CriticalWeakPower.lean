module
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic

/-! Bounded a.e.-convergent Lᵖ sequences converge against each fixed conjugate
Lᵠ test on finite-measure spaces. This identifies the critical quintic term
on bounded three-dimensional domains. 有界五次幂序列的弱收敛。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace PDELib.Variational.CriticalWeakPower
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Weak convergence against a fixed conjugate test from an a.e. limit and
a uniform norm bound, without pointwise domination of the sequence. -/
theorem pair_tendsto {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] (hq : 1 ≤ q) (hqf : q ≠ ∞)
    {f : ℕ → X → ℝ} {g v : X → ℝ} (B : ℝ≥0) (hb : ∀ n, eLpNorm (f n) p μ ≤ B)
    (hv : MemLp v q μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, g x*v x ∂μ)) := by
  have hf (n : ℕ) : MemLp (f n) p μ := (hb n).trans_lt ENNReal.coe_lt_top
  have gm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hae
  have hg : MemLp g p μ := (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
    (fun n => (hf n).aestronglyMeasurable) gm hae).trans_lt ENNReal.coe_lt_top
  let F (n : ℕ) (x : X) := f n x * v x
  let G (x : X) := g x * v x
  have mf (n : ℕ) : MemLp (F n) 1 μ := (hf n).fun_mul hv
  have mg : MemLp G 1 μ := hg.fun_mul hv
  have ui : UnifIntegrable F 1 μ := by
    apply unifIntegrable_iff.mpr
    intro ε hε
    let C : ℝ≥0∞ := (B : ℝ≥0∞)+1
    have hc0 : C ≠ 0 := by dsimp [C]; positivity
    have hct : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,by norm_num⟩
    obtain ⟨δ,hδ,hsv⟩ := (unifIntegrable_iff.mp
      (unifIntegrable_const (ι := ℕ) hq hqf hv)) (ε/C) (ENNReal.div_pos hε.ne' hct)
    refine ⟨δ,hδ,fun n s hs => ?_⟩
    have hs1 : eLpNorm (f n) p (μ.restrict s) ≤ C :=
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n)).trans (le_add_of_nonneg_right zero_le)
    have hs2 := hsv 0 s hs
    exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f n) (f := v) (p := p) (q := q)
      (μ := μ.restrict s) (zero_lt_one : (0:ℝ≥0∞)<1)).trans
        ((mul_le_mul' hs1 hs2).trans_eq (ENNReal.mul_div_cancel hc0 hct))
  have hlim := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl (by norm_num)
    (fun n => (mf n).aestronglyMeasurable) mg ui
    (hae.mono fun x hx => hx.mul_const (v x))
  exact tendsto_integral_of_L1' G (Eventually.of_forall fun n => (mf n).integrable le_rfl) hlim

omit [IsFiniteMeasure μ] in
private theorem quintic_norm {u : X → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x => (u x)^5) (ENNReal.ofReal (6/5)) μ = (eLpNorm u (ENNReal.ofReal 6) μ)^5 := by
  rw [← eLpNorm_norm (fun x => (u x)^5) (hu.pow 5)]
  simp_rw [norm_pow]
  have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (6/5)) u hu (by norm_num : 0 < (5:ℝ))
  rw [← ENNReal.ofReal_mul (by norm_num), show (6/5:ℝ)*5=6 by norm_num] at h
  simpa only [Real.rpow_ofNat,ENNReal.rpow_ofNat] using h

/-- The critical response converges against every L⁶ test under boundedness
in L⁶ and almost-everywhere convergence. -/
theorem quintic_pair {u : ℕ → X → ℝ} {w v : X → ℝ} (B : ℝ≥0)
    (hb : ∀ n, eLpNorm (u n) (ENNReal.ofReal 6) μ ≤ B)
    (hv : MemLp v (ENNReal.ofReal 6) μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => ∫ x, |u n x|^4*u n x*v x ∂μ) atTop (𝓝 (∫ x, |w x|^4*w x*v x ∂μ)) := by
  have hc : Real.HolderConjugate (6/5:ℝ) 6 := Real.holderConjugate_iff.mpr (by norm_num)
  let : ENNReal.HolderTriple (ENNReal.ofReal (6/5)) (ENNReal.ofReal 6) 1 := hc.ennrealOfReal
  have h := pair_tendsto (p := ENNReal.ofReal (6/5)) (q := ENNReal.ofReal 6)
    (by norm_num) ENNReal.ofReal_ne_top (f := fun n x => (u n x)^5) (g := fun x => (w x)^5)
    (B^5) (fun n => by
      rw [quintic_norm (show MemLp (u n) (ENNReal.ofReal 6) μ from (hb n).trans_lt ENNReal.coe_lt_top).aestronglyMeasurable,
        ENNReal.coe_pow]; gcongr; exact hb n) hv (hae.mono (fun x hx => hx.pow 5))
  have eq (a : ℝ) : |a|^4*a = a^5 := by rw [Even.pow_abs (by decide : Even 4)]; ring
  simpa only [eq] using h

end PDELib.Variational.CriticalWeakPower
