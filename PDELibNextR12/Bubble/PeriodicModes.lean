import PDELibNextR11.Bubble.HighWeakTensor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The actual high Green series on the angular quotient

Original private PDELib R12 proofs, 2026. Integer sine and cosine modes descend
to Mathlib's Real.Angle = AddCircle (2*pi), and the actual improper Green series
is continuous on its angular quotient cylinder. This supplies the branch-cut
invariance needed for Cartesian pullback; no principal-argument continuity is
assumed. Preserve inherited PDELib and Mathlib author/source notices.
-/
noncomputable section
open Real Set Filter Topology
namespace PDELibNextR12.PeriodicModes
open PDELibNextR11.HighWeakTensor
open PDELibNextR10.HighHalfSeries
open PDELibNextR10.HighHalfLine
open PDELibNextR9.HighModeSeries (summable_majorant)

/-- A true integer angular mode on the circle quotient. -/
def angleMode (b : Bool) (k : ℕ) (θ : Real.Angle) : ℝ :=
  if b then Real.Angle.cos ((k+2) • θ) else Real.Angle.sin ((k+2) • θ)

theorem angleMode_coe (b : Bool) (k : ℕ) (θ : ℝ) :
    angleMode b k (θ : Real.Angle)=angularFamily b k θ := by
  cases b <;> simp [angleMode,angularFamily,angular,← Real.Angle.coe_nsmul,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]

theorem angleMode_continuous (b : Bool) (k : ℕ) : Continuous (angleMode b k) := by
  cases b
  · exact Real.Angle.continuous_sin.comp (continuous_id.nsmul (k+2))
  · exact Real.Angle.continuous_cos.comp (continuous_id.nsmul (k+2))

theorem angleMode_bound (b : Bool) (k : ℕ) (θ : Real.Angle) : |angleMode b k θ|≤1 := by
  induction θ using Real.Angle.induction_on
  rw [angleMode_coe]
  exact angular_bound b ((k:ℝ)+2) _

/-- The full real-frequency family has exact period 2*pi. -/
theorem angularFamily_periodic (b : Bool) (k : ℕ) :
    Function.Periodic (angularFamily b k) (2*Real.pi) := by
  intro θ
  rw [←angleMode_coe,←angleMode_coe,Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]

/-- The actual series is invariant under angular representatives, even before
summability is invoked. -/
theorem series_periodic (b : Bool) (T t : ℝ) (g : ℕ → ℝ → ℝ) :
    Function.Periodic (fun θ => series T g (angularFamily b) (t,θ)) (2*Real.pi) := by
  intro θ
  unfold series
  apply tsum_congr
  intro k
  simp only [modeTerm,angularFamily_periodic b k θ]

def circleCylinder (T : ℝ) : Set (ℝ × Real.Angle) := {z | z.1≤T}

def circleSeries (b : Bool) (T : ℝ) (g : ℕ → ℝ → ℝ) (z : ℝ × Real.Angle) : ℝ :=
  ∑' k : ℕ, inverse T ((k:ℝ)+2) (g k) z.1*angleMode b k z.2

theorem circleSeries_coe (b : Bool) (T t θ : ℝ) (g : ℕ → ℝ → ℝ) :
    circleSeries b T g (t,(θ : Real.Angle))=series T g (angularFamily b) (t,θ) := by
  unfold circleSeries series
  apply tsum_congr
  intro k
  simp only [angleMode_coe,modeTerm]

/-- The angular quotient series is continuous up to the outer cylinder edge. -/
theorem circleSeries_continuousOn (b : Bool) {T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M) :
    ContinuousOn (circleSeries b T g) (circleCylinder T) := by
  unfold circleSeries
  apply continuousOn_tsum (u:=fun k : ℕ => 12*M/((k:ℝ)+2)^2)
  · intro k
    exact (((inverse_continuous T ((k:ℝ)+2) (hg k)).comp continuous_fst).mul
      ((angleMode_continuous b k).comp continuous_snd)).continuousOn
  · exact summable_majorant M
  · intro k z hz
    rw [Real.norm_eq_abs,abs_mul]
    have H := inverse_bound (n:=(k:ℝ)+2)
      (by have := Nat.cast_nonneg (α:=ℝ) k;linarith) hz hM (hg k) (hb k)
    exact (mul_le_mul_of_nonneg_left (angleMode_bound b k z.2) (abs_nonneg _)).trans
      (by simpa only [mul_one] using H)

end PDELibNextR12.PeriodicModes
