import PDELibNextR19.Bubble.ClassicalFourierCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact angular integrals for the actual three correction channels

Original private PDELib R20 proofs by OpenAI Codex, 2026. Orthogonality is
derived by the R19 proved periodic integrations by parts, and the diagonal
normalization uses Mathlib's actual elementary trigonometric integrals.
No orthogonality or normalization is an input assumption. All inherited
authorship and Mathlib acknowledgments are retained. Personal research use;
no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR20.AugmentedSourceFourierTrig
open PDELibNextR19.ClassicalFourierCalculus

/-- Actual distinct nonnegative integer angular frequencies are orthogonal. -/
theorem integral_trig_mul_trig_of_ne (c b : Bool) {m n : ℕ} (hne : m≠n) :
    (∫θ in (0:ℝ)..2*Real.pi, trig c m θ*trig b n θ)=0 := by
  have H := integral_second_transfer (trig_hasDerivAt c m) (trigD_hasDerivAt c m)
    (trig_hasDerivAt b n) (trigD_hasDerivAt b n)
    (continuous_const.mul (trig_contDiff c m (m:=0)).continuous)
    (continuous_const.mul (trig_contDiff b n (m:=0)).continuous)
    (trig_endpoints c m).1 (trig_endpoints c m).2
    (trig_endpoints b n).1 (trig_endpoints b n).2
  simp_rw [show ∀θ, (-(m:ℝ)^2*trig c m θ)*trig b n θ =
    (-(m:ℝ)^2)*(trig c m θ*trig b n θ) by intro θ;ring,
    show ∀θ, trig c m θ*(-(n:ℝ)^2*trig b n θ) =
    (-(n:ℝ)^2)*(trig c m θ*trig b n θ) by intro θ;ring] at H
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  have hs : (m:ℝ)^2≠(n:ℝ)^2 := by
    intro he
    have hm : (0:ℝ)≤m := Nat.cast_nonneg m
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    have heq : (m:ℝ)=(n:ℝ) := (sq_eq_sq₀ hm hn).mp he
    exact hne (Nat.cast_injective heq)
  have Z : ((m:ℝ)^2-(n:ℝ)^2)*
      (∫θ in (0:ℝ)..2*Real.pi, trig c m θ*trig b n θ)=0 := by linarith
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr hs)

/-- The zero cosine frequency has integral 2π; all other mean coefficients vanish. -/
theorem integral_trig (b : Bool) (n : ℕ) :
    (∫θ in (0:ℝ)..2*Real.pi, trig b n θ)=if b=true ∧ n=0 then 2*Real.pi else 0 := by
  by_cases hn : n=0
  · subst n
    cases b <;> simp [trig]
  · have H := integral_trig_mul_trig_of_ne true b (m:=0) (n:=n) (Ne.symm hn)
    simpa [trig,hn] using H

/-- At frequency one, the diagonal integral is exactly π and the cross integral is zero. -/
theorem integral_trig_one_mul_one (c b : Bool) :
    (∫θ in (0:ℝ)..2*Real.pi, trig c 1 θ*trig b 1 θ)=if c=b then Real.pi else 0 := by
  cases c <;> cases b
  · simp only [trig,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,ite_true]
    simp_rw [←pow_two]
    simp
  · simp only [trig,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,one_mul]
    simp
  · simp only [trig,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,one_mul]
    rw [show (fun θ => Real.cos θ*Real.sin θ)=fun θ => Real.sin θ*Real.cos θ by funext θ;ring]
    simp
  · simp only [trig,ite_true,Nat.cast_one,one_mul]
    simp_rw [←pow_two]
    simp

/-- All exact projections of either first angular harmonic in one formula. -/
theorem integral_trig_one_mul (c b : Bool) (n : ℕ) :
    (∫θ in (0:ℝ)..2*Real.pi, trig c 1 θ*trig b n θ)=
      if c=b ∧ n=1 then Real.pi else 0 := by
  by_cases hn : n=1
  · subst n
    simpa using integral_trig_one_mul_one c b
  · rw [integral_trig_mul_trig_of_ne c b (Ne.symm hn)]
    simp [hn]

end PDELibNextR20.AugmentedSourceFourierTrig
