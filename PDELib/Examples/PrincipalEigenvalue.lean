module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Tactic

/-! Principal Dirichlet eigenvalue of the interval operator `-a u'' + q u`.
The interval length, diffusion and constant potential may all vary.
The lower bound applies to all nonzero real classical eigenfunctions. 
给出区间上含常扩散系数和常势的 Dirichlet 主特征值、单重性和联合解析性。
-/
@[expose] public section
noncomputable section
open Set Real

namespace PDELib.Examples.PrincipalEigenvalue

/-- The value and first derivative solve the eigenvalue ODE up to the endpoints. -/
def DirichletMode (L a q μ : ℝ) (u v : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u L = 0 ∧
    (∀ x ∈ Icc 0 L, HasDerivAt u (v x) x ∧ HasDerivAt v (((q-μ)/a)*u x) x)

/-- The first eigenvalue in physical coordinates on (0,L). -/
def principal (L a q : ℝ) : ℝ := q + a * (π / L)^2

private theorem constant_on_interval {L : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 L, HasDerivAt f 0 x) : ∀ x ∈ Icc 0 L, f x = f 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)

private theorem mul_deriv_mode {L a q μ : ℝ} {u v : ℝ → ℝ}
    (h : DirichletMode L a q μ u v) (hL : 0 < L) (ha : 0 < a)
    (hn : ∃ x ∈ Ioo 0 L, u x ≠ 0) : q < μ := by
  by_contra! hμ
  let w (x : ℝ) := u x * v x
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) :
      HasDerivAt w (v x * v x + u x * (((q-μ)/a)*u x)) x :=
    (h.2.2 x hx).1.mul (h.2.2 x hx).2
  have hw : MonotoneOn w (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      nlinarith [sq_nonneg (v x), mul_nonneg (div_nonneg (sub_nonneg.mpr hμ) ha.le) (sq_nonneg (u x))]
  have hz (x : ℝ) (hx : x ∈ Icc 0 L) : w x = 0 := by
    have h₁ := hw (left_mem_Icc.mpr hL.le) hx hx.1
    have h₂ := hw hx (right_mem_Icc.mpr hL.le) hx.2
    have h0 : w 0 = 0 := by simp [w,h.1]
    have hL0 : w L = 0 := by simp [w,h.2.1]
    exact le_antisymm (h₂.trans_eq hL0) (h0 ▸ h₁)
  obtain ⟨x,hx,hnx⟩ := hn
  have hs := constant_on_interval (f := fun y => u y * u y) (L := L) (fun y hy => by
    convert ((h.2.2 y hy).1.mul (h.2.2 y hy).1) using 1
    have hw₀ : u y * v y = 0 := hz y hy
    linarith [mul_comm (u y) (v y)]) x ⟨hx.1.le,hx.2.le⟩
  simp [h.1,hnx] at hs

/-- Uniqueness of the normalized sine solution, by conservation of oscillator energy. -/
private theorem mode_formula {L a q μ k : ℝ} {u v : ℝ → ℝ}
    (h : DirichletMode L a q μ u v) (hk : (q-μ)/a = -k^2) :
    ∀ x ∈ Icc 0 L, k*u x = v 0 * sin (k*x) := by
  let U (y : ℝ) := k*u y - v 0 * sin (k*y)
  let V (y : ℝ) := v y - v 0 * cos (k*y)
  have hd (y : ℝ) (hy : y ∈ Icc 0 L) :
      HasDerivAt (fun t => U t * U t + V t * V t) 0 y := by
    have ht : HasDerivAt (fun t : ℝ => k*t) k y := by simpa using (hasDerivAt_id y).const_mul k
    have hU : HasDerivAt U (k*V y) y := by
      convert ((h.2.2 y hy).1.const_mul k).sub (ht.sin.const_mul (v 0)) using 1
      dsimp [V]
      ring
    have hV : HasDerivAt V (-k*U y) y := by
      convert ((h.2.2 y hy).2).sub (ht.cos.const_mul (v 0)) using 1
      dsimp [U]
      rw [hk]
      ring
    convert (hU.mul hU).add (hV.mul hV) using 1
    ring
  intro x hx
  have hh := constant_on_interval hd x hx
  have hz : U 0 = 0 := by simp [U,h.1]
  have hv : V 0 = 0 := by simp [V]
  simp only [hz,hv,mul_zero,add_zero] at hh
  have : U x = 0 := by nlinarith [sq_nonneg (V x),sq_nonneg (U x)]
  exact sub_eq_zero.mp this

/-- This sine is a positive classical Dirichlet eigenfunction. -/
theorem sine_mode {L : ℝ} (hL : 0 < L) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    DirichletMode L a q (principal L a q) (fun x => sin ((π/L)*x))
      (fun x => (π/L)*cos ((π/L)*x)) ∧
      ∀ x ∈ Ioo 0 L, 0 < sin ((π/L)*x) := by
  have hp : π / L * L = π := div_mul_cancel₀ _ hL.ne'
  refine ⟨⟨by simp, by simp [hp],?_⟩,?_⟩
  · intro x _
    have ht : HasDerivAt (fun t : ℝ => π/L*t) (π/L) x := by simpa using (hasDerivAt_id x).const_mul (π/L)
    refine ⟨by convert ht.sin using 1; ring, ?_⟩
    convert ht.cos.const_mul (π/L) using 1
    unfold principal
    field_simp
    ring
  · intro x hx
    apply sin_pos_of_pos_of_lt_pi (mul_pos (div_pos pi_pos hL) hx.1)
    exact (mul_lt_mul_of_pos_left hx.2 (div_pos pi_pos hL)).trans_eq hp

/-- The first eigenvalue is the least among all real classical Dirichlet eigenvalues;
no sign assumption is made on competing eigenfunctions. -/
theorem isLeast_eigenvalue {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (q : ℝ) :
    IsLeast {μ : ℝ | ∃ u v : ℝ → ℝ, DirichletMode L a q μ u v ∧ ∃ x ∈ Ioo 0 L, u x ≠ 0}
      (principal L a q) := by
  have hs := sine_mode hL ha q
  refine ⟨⟨_,_,hs.1,L/2,⟨by linarith,by linarith⟩,(hs.2 _ ⟨by linarith,by linarith⟩).ne'⟩,?_⟩
  intro μ ⟨u,v,h,hn⟩
  have hμ := mul_deriv_mode h hL ha hn
  let k := sqrt ((μ-q)/a)
  have hk : 0 < k := sqrt_pos.mpr (div_pos (sub_pos.mpr hμ) ha)
  have hk₂ : k^2 = (μ-q)/a := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hμ.le) ha.le)
  have hf := mode_formula h (k := k) (by rw [hk₂]; ring)
  have hv : v 0 ≠ 0 := by
    rintro hz
    obtain ⟨x,hx,hnx⟩ := hn
    simpa [hz,hk.ne',hnx] using hf x ⟨hx.1.le,hx.2.le⟩
  have hz : sin (k*L) = 0 := by
    simpa [h.2.1,hv,eq_comm (a := (0:ℝ))] using hf L (right_mem_Icc.mpr hL.le)
  have hπ : π ≤ k*L := by
    by_contra! hlt
    exact (sin_pos_of_pos_of_lt_pi (mul_pos hk hL) hlt).ne' hz
  have hfreq := (div_le_iff₀ hL).mpr hπ
  have hh := sq_le_sq' (by linarith [div_nonneg pi_pos.le hL.le] : -k ≤ π/L) hfreq
  have he := (eq_div_iff ha.ne').mp hk₂
  unfold principal
  nlinarith [mul_le_mul_of_nonneg_left hh ha.le]

/-- Every first eigenfunction is a scalar multiple of the displayed mode, with
its scalar determined by the initial derivative. -/
theorem principal_mode_simple {L a q : ℝ} (hL : 0 < L) (ha : 0 < a)
    {u v : ℝ → ℝ} (h : DirichletMode L a q (principal L a q) u v) :
    ∀ x ∈ Icc 0 L, u x = (v 0 / (π/L)) * sin ((π/L)*x) := by
  have hratio : (q - principal L a q) / a = -(π / L)^2 := by
    unfold principal
    field_simp
    ring
  have he := mode_formula h hratio
  intro x hx
  have hfreq : π/L ≠ 0 := (div_pos pi_pos hL).ne'
  have hux := he x hx
  field_simp [hfreq]
  field_simp [hL.ne'] at hux
  linarith

/-- Below the second Dirichlet frequency every nonzero eigenfunction belongs to the
first eigenspace. -/
theorem below_second {L a q μ : ℝ} (hL : 0 < L) (ha : 0 < a)
    {u v : ℝ → ℝ} (h : DirichletMode L a q μ u v) (hn : ∃ x ∈ Ioo 0 L, u x ≠ 0)
    (hgap : μ < q + a * (2*π/L)^2) :
    μ = principal L a q ∧ ∀ x ∈ Icc 0 L, u x = (v 0 / (π/L)) * sin ((π/L)*x) := by
  have hμ := mul_deriv_mode h hL ha hn
  let k := sqrt ((μ-q)/a)
  have hk : 0 < k := sqrt_pos.mpr (div_pos (sub_pos.mpr hμ) ha)
  have hk₂ : k^2 = (μ-q)/a := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hμ.le) ha.le)
  have hf := mode_formula h (k := k) (by rw [hk₂]; ring)
  have hv : v 0 ≠ 0 := by
    rintro hz
    obtain ⟨x,hx,hnx⟩ := hn
    simpa [hz,hk.ne',hnx] using hf x ⟨hx.1.le,hx.2.le⟩
  have hz : sin (k*L) = 0 := by
    simpa [h.2.1,hv,eq_comm (a := (0:ℝ))] using hf L (right_mem_Icc.mpr hL.le)
  have he := (eq_div_iff ha.ne').mp hk₂
  have hklt : k < 2*π/L := by
    have hsq : k^2 < (2*π/L)^2 := (mul_lt_mul_iff_left₀ ha).mp (by linarith)
    nlinarith [show 0 < 2*π/L by positivity]
  obtain ⟨n,hnπ⟩ := sin_eq_zero_iff.mp hz
  have hn₀ : (0:ℝ) < n := (mul_pos_iff_of_pos_right pi_pos).mp (hnπ ▸ mul_pos hk hL)
  have hn₂ : (n:ℝ) < 2 := (mul_lt_mul_iff_left₀ pi_pos).mp (hnπ ▸ (lt_div_iff₀ hL).mp hklt)
  have hn₀' : (0:ℤ) < n := by exact_mod_cast hn₀
  have hn₂' : n < 2 := by exact_mod_cast hn₂
  have hn₁ : n = 1 := by omega
  have hp : k = π/L := (eq_div_iff hL.ne').mpr (by simpa [hn₁] using hnπ.symm)
  have hm : μ = principal L a q := by unfold principal; rw [← hp]; linarith
  exact ⟨hm,principal_mode_simple hL ha (hm ▸ h)⟩

/-- Joint real analyticity in the interval length, diffusion and potential. -/
theorem principal_analyticAt (z : ℝ × ℝ × ℝ) (hL : 0 < z.1) :
    AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ => principal t.1 t.2.1 t.2.2) z := by
  unfold principal
  have hL' : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ => t.1) z := analyticAt_fst
  have ha' : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ => t.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hq' : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ => t.2.2) z := analyticAt_snd.comp analyticAt_snd
  exact hq'.add (ha'.mul ((analyticAt_const.div hL' hL.ne').pow 2))

end PDELib.Examples.PrincipalEigenvalue
