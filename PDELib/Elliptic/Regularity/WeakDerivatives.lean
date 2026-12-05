module

public import PDELib.Elliptic.Regularity.SobolevGain

/-!
# L² representatives of distributional derivatives

Derives first and second L² weak derivatives from actual Sobolev membership.
The integration-by-parts identities hold on Schwartz and smooth compact tests.
These results do not identify arbitrary local distributions with tempered distributions.

Extracted from the author's `Regularity213233.lean`; source hashes and
exact extraction records are recorded in the v2 provenance manifest.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real Laplacian

namespace PDELib.Elliptic.Regularity

open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Laplacian ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The massive elliptic operator maps H^(s+2) to H^s. -/
theorem massiveOperator_memSobolev {s : ℝ} {u : 𝓢'(E, ℂ)}
    (hu : MemSobolev (s + 2) 2 u) : MemSobolev s 2 (u - Δ u) := by
  have hu0 : MemSobolev s 2 u := hu.mono (by linarith)
  have hu2 : MemSobolev s 2 (Δ u) := by
    simpa only [add_sub_cancel_right] using hu.laplacian
  exact hu0.sub hu2

/-- Iterated distributional directional derivatives lower Sobolev order by n. -/
theorem iteratedLineDeriv_memSobolev {s : ℝ} {u : 𝓢'(E, ℂ)}
    (hu : MemSobolev s 2 u) {n : ℕ} (m : Fin n → E) :
    MemSobolev (s - n) 2 (∂^{m} u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    have h := (ih (Fin.tail m)).lineDerivOp (m := m 0)
    simpa only [Nat.cast_add, Nat.cast_one, sub_sub,
      LineDeriv.iteratedLineDerivOp_succ_left] using h

/-- Every distributional directional derivative of order at most s has an
actual square-integrable representative. -/
theorem iteratedLineDeriv_exists_L2 {s : ℝ} {u : 𝓢'(E, ℂ)}
    (hu : MemSobolev s 2 u) {n : ℕ} (hn : (n : ℝ) ≤ s) (m : Fin n → E) :
    ∃ v : Lp ℂ 2 (volume : Measure E), (∂^{m} u) = (v : 𝓢'(E, ℂ)) := by
  apply memSobolev_zero_iff.mp
  exact (iteratedLineDeriv_memSobolev hu m).mono (by linarith)

/-- Every H² distribution has L² representatives of itself and its first and
second directional weak derivatives. This is the forward implication only. -/
theorem H2_weak_derivative_representatives {u : 𝓢'(E, ℂ)}
    (hu : MemSobolev 2 2 u) :
    (∃ v : Lp ℂ 2 (volume : Measure E), u = (v : 𝓢'(E, ℂ))) ∧
    (∀ a : E, ∃ v : Lp ℂ 2 (volume : Measure E),
      (∂_{a} u) = (v : 𝓢'(E, ℂ))) ∧
    (∀ a b : E, ∃ v : Lp ℂ 2 (volume : Measure E),
      (∂_{a} (∂_{b} u)) = (v : 𝓢'(E, ℂ))) := by
  refine ⟨memSobolev_zero_iff.mp (hu.mono (by norm_num)), ?_, ?_⟩
  · intro a
    apply memSobolev_zero_iff.mp
    exact (hu.lineDerivOp (m := a)).mono (by norm_num)
  · intro a b
    apply memSobolev_zero_iff.mp
    simpa only [show (2 : ℝ) - 1 - 1 = 0 by norm_num] using
      (hu.lineDerivOp (m := b)).lineDerivOp (m := a)

/-- An L² representative of a distributional derivative satisfies the usual
integration-by-parts identity against every Schwartz test function. -/
theorem L2_weak_derivative_integral {v w : Lp ℂ 2 (volume : Measure E)} {a : E}
    (h : (∂_{a} (v : 𝓢'(E, ℂ))) = (w : 𝓢'(E, ℂ))) (φ : 𝓢(E, ℂ)) :
    (∫ x, φ x * w x) = -(∫ x, lineDeriv ℝ φ x a * v x) := by
  have he := congrArg (fun T : 𝓢'(E, ℂ) => T φ) h
  simpa only [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    Lp.toTemperedDistribution_apply, SchwartzMap.lineDerivOp_apply, smul_eq_mul] using he.symm

/-- In particular, the weak derivative identity holds for all smooth compact
test functions, as in the classical definition of a weak partial derivative. -/
theorem L2_weak_derivative_compact_test {v w : Lp ℂ 2 (volume : Measure E)} {a : E}
    (h : (∂_{a} (v : 𝓢'(E, ℂ))) = (w : 𝓢'(E, ℂ)))
    (φ : E → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * w x) = -(∫ x, lineDeriv ℝ φ x a * v x) := by
  exact L2_weak_derivative_integral h (hc.toSchwartzMap hφ)

/-- Second weak derivatives satisfy the twice-integrated test identity. -/
theorem L2_second_weak_derivative_integral {v w : Lp ℂ 2 (volume : Measure E)}
    {a b : E} (h : (∂_{a} (∂_{b} (v : 𝓢'(E, ℂ)))) = (w : 𝓢'(E, ℂ)))
    (φ : 𝓢(E, ℂ)) :
    (∫ x, φ x * w x) = (∫ x, ((∂_{b} (∂_{a} φ)) : 𝓢(E, ℂ)) x * v x) := by
  have he := congrArg (fun T : 𝓢'(E, ℂ) => T φ) h
  simpa only [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    LineDeriv.lineDerivOp_neg, neg_neg, Lp.toTemperedDistribution_apply, smul_eq_mul] using he.symm

end PDELib.Elliptic.Regularity
