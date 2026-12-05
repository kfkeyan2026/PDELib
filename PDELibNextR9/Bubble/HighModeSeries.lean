import PDELibNextR9.Bubble.HighModeBounds

/-!
# Uniformly convergent series of actual high-mode Green inverses

Original private PDELib proofs, 2026. The radial coefficients are the actual
R6 AngularGreen.inverse, bounded by the R9 Green kernel estimate. Mathlib's
function-series theorems supply the Weierstrass argument. The slab is finite in
the logarithmic radial variable and unrestricted in the angle. This file proves
absolute convergence, uniform convergence, continuity, and outer zero trace.
It does not interchange derivatives with the infinite sum, impose an inner
Dirichlet trace, or assert a full PDE inverse. Retain inherited attributions.
-/
noncomputable section
open Real Set Filter
namespace PDELibNextR9.HighModeSeries
open PDELibNextR6.AngularGreen PDELibNextR9.HighModeBounds

/-- The finite radial slab; the angular variable remains unrestricted. -/
def slab (L T : ℝ) : Set (ℝ × ℝ) := {z | z.1 ∈ Icc L T}

/-- A genuine Green inverse coefficient multiplied by an angular mode. -/
def modeTerm (L T : ℝ) (g : ℕ → ℝ → ℝ) (angular : ℕ → ℝ → ℝ)
    (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  inverse L T ((k:ℝ)+2) (g k) z.1 * angular k z.2

def modeSeries (L T : ℝ) (g : ℕ → ℝ → ℝ) (angular : ℕ → ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ := ∑' k, modeTerm L T g angular k z

/-- Summability of the explicit inverse-square majorant. -/
theorem summable_majorant (M : ℝ) :
    Summable (fun k : ℕ => 12*M/((k:ℝ)+2)^2) := by
  have H : Summable (fun k : ℕ => 1/((k:ℝ)+2)^2) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 2).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ)))
  simpa only [mul_one_div] using H.mul_left (12*M)

/-- All actual coefficients are continuous; this follows from the proved ODE
variation-of-constants formula rather than a continuity hypothesis on an inverse. -/
theorem inverse_continuous (L T n : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (inverse L T n g) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((source_deriv L T n t hg).sub
    ((q_deriv n t).const_mul (source L T n g T/q n T))).continuousAt

theorem modeTerm_continuous (L T : ℝ) {g angular : ℕ → ℝ → ℝ}
    (hg : ∀ k, Continuous (g k)) (ha : ∀ k, Continuous (angular k)) (k : ℕ) :
    Continuous (modeTerm L T g angular k) :=
  ((inverse_continuous L T ((k:ℝ)+2) (hg k)).comp continuous_fst).mul
    ((ha k).comp continuous_snd)

/-- A summable majorant uniform in both radial and angular variables. The loads
need only be uniformly bounded, and need not decay as the mode number grows. -/
theorem modeTerm_bound {L T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M)
    (ha : ∀ k θ, |angular k θ|≤1) (k : ℕ) {z : ℝ × ℝ} (hz : z∈slab L T) :
    ‖modeTerm L T g angular k z‖≤12*M/((k:ℝ)+2)^2 := by
  rw [Real.norm_eq_abs,modeTerm,abs_mul]
  have H := inverse_sup_bound (n:=(k:ℝ)+2)
    (by have := Nat.cast_nonneg (α:=ℝ) k; linarith) hz.1 hz.2 hM (hg k) (hb k)
  calc
    _ ≤ |inverse L T ((k:ℝ)+2) (g k) z.1| * 1 :=
      mul_le_mul_of_nonneg_left (ha k z.2) (abs_nonneg _)
    _ ≤ 12*M/((k:ℝ)+2)^2 := by simpa only [mul_one] using H

theorem summable_norm_modeTerm {L T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M)
    (ha : ∀ k θ, |angular k θ|≤1) {z : ℝ × ℝ} (hz : z∈slab L T) :
    Summable (fun k => ‖modeTerm L T g angular k z‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => modeTerm_bound hM hg hb ha k hz)
    (summable_majorant M)

theorem summable_modeTerm {L T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M)
    (ha : ∀ k θ, |angular k θ|≤1) {z : ℝ × ℝ} (hz : z∈slab L T) :
    Summable (fun k => modeTerm L T g angular k z) :=
  (summable_norm_modeTerm hM hg hb ha hz).of_norm

/-- A uniform absolute bound for the actual sum, with its convergent majorant. -/
theorem modeSeries_norm_bound {L T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M)
    (ha : ∀ k θ, |angular k θ|≤1) {z : ℝ × ℝ} (hz : z∈slab L T) :
    ‖modeSeries L T g angular z‖≤∑' k : ℕ, 12*M/((k:ℝ)+2)^2 := by
  have H := summable_norm_modeTerm hM hg hb ha hz
  exact (norm_tsum_le_tsum_norm H).trans
    (H.tsum_le_tsum (fun k => modeTerm_bound hM hg hb ha k hz) (summable_majorant M))

theorem modeSeries_uniform {L T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1) :
    TendstoUniformlyOn (fun N z => ∑ k∈Finset.range N, modeTerm L T g angular k z)
      (modeSeries L T g angular) atTop (slab L T) :=
  tendstoUniformlyOn_tsum_nat (summable_majorant M) (fun k _ hz => modeTerm_bound hM hg hb ha k hz)

theorem modeSeries_continuousOn {L T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M)
    (ha : ∀ k θ, |angular k θ|≤1) (hac : ∀ k, Continuous (angular k)) :
    ContinuousOn (modeSeries L T g angular) (slab L T) :=
  continuousOn_tsum (fun k => (modeTerm_continuous L T hg hac k).continuousOn)
    (summable_majorant M) (fun k _ hz => modeTerm_bound hM hg hb ha k hz)

/-- Exact outer trace of the infinite sum of the constructed inverse modes. -/
theorem modeSeries_outer_trace (L T : ℝ) (g angular : ℕ → ℝ → ℝ) (θ : ℝ) :
    modeSeries L T g angular (T,θ)=0 := by
  have H (k : ℕ) : modeTerm L T g angular k (T,θ)=0 := by
    rw [modeTerm,trace (by have := Nat.cast_nonneg (α:=ℝ) k; linarith : 1<(k:ℝ)+2),zero_mul]
  simp only [modeSeries,H,tsum_zero]

def cosineMode (k : ℕ) (θ : ℝ) : ℝ := Real.cos (((k:ℝ)+2)*θ)
def sineMode (k : ℕ) (θ : ℝ) : ℝ := Real.sin (((k:ℝ)+2)*θ)

theorem cosineMode_bound (k : ℕ) (θ : ℝ) : |cosineMode k θ|≤1 := Real.abs_cos_le_one _
theorem sineMode_bound (k : ℕ) (θ : ℝ) : |sineMode k θ|≤1 := Real.abs_sin_le_one _
theorem cosineMode_continuous (k : ℕ) : Continuous (cosineMode k) := by unfold cosineMode; fun_prop
theorem sineMode_continuous (k : ℕ) : Continuous (sineMode k) := by unfold sineMode; fun_prop

/-- The actual cosine series has an absolutely summable inverse-square bound. -/
theorem cosineSeries_absolute {L T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M) {z : ℝ × ℝ} (hz : z∈slab L T) :
    Summable (fun k => ‖modeTerm L T g cosineMode k z‖) :=
  summable_norm_modeTerm hM hg hb cosineMode_bound hz

theorem cosineSeries_uniform {L T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M) :
    TendstoUniformlyOn (fun N z => ∑ k∈Finset.range N, modeTerm L T g cosineMode k z)
      (modeSeries L T g cosineMode) atTop (slab L T) :=
  modeSeries_uniform hM hg hb cosineMode_bound

theorem cosineSeries_continuousOn {L T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M) :
    ContinuousOn (modeSeries L T g cosineMode) (slab L T) :=
  modeSeries_continuousOn hM hg hb cosineMode_bound cosineMode_continuous

theorem sineSeries_uniform {L T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M) :
    TendstoUniformlyOn (fun N z => ∑ k∈Finset.range N, modeTerm L T g sineMode k z)
      (modeSeries L T g sineMode) atTop (slab L T) :=
  modeSeries_uniform hM hg hb sineMode_bound

theorem sineSeries_continuousOn {L T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t∈Icc L T → |g k t|≤M) :
    ContinuousOn (modeSeries L T g sineMode) (slab L T) :=
  modeSeries_continuousOn hM hg hb sineMode_bound sineMode_continuous

end PDELibNextR9.HighModeSeries
