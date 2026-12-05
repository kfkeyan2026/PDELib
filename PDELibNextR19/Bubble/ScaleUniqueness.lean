import PDELibNextR19.Bubble.HighUniquenessBasis
import PDELibNextR13.Bubble.ScaleOrthogonal
import PDELibNextR13.Bubble.ScaleGrowth

/-!
# Bounded scale-channel uniqueness from the actual differential equation

Original private PDELib R19 proofs by OpenAI Codex, 2026. The R5 Jacobi
fundamental solutions and R12/R13 compact scale source and response are reused
with their inherited authorship and acknowledgements. Boundedness itself rules
out the logarithmically growing mode; no Wronskian endpoint condition is assumed.
This is classical modal uniqueness, not a weak-to-classical regularity theorem
or a general-domain complement inverse. Private research use only.
-/

noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR19.ScaleUniqueness
open PDELibBubble.Jacobi
open PDELibNextR12
open PDELibNextR13
open ScaleSource (source)
open ScaleResolvent (moment response denominator threshold)

/-- Reflection symmetry of the actual bounded scale fundamental solution. -/
theorem z_neg (t : ℝ) : z (-t) = -z t := by
  have he : Real.exp (2*t) ≠ 0 := (Real.exp_pos _).ne'
  have hp : Real.exp (2*t)+1 ≠ 0 := by positivity
  unfold z
  rw [show 2 * -t = -(2*t) by ring, Real.exp_neg]
  field_simp
  ring

/-- Quantitative growth of the second actual scale fundamental solution. -/
theorem h_lower {t : ℝ} (ht : t ≤ -1) : -t/2-1 ≤ h t := by
  have Z := ScaleProfile.z_half (T := -t) (by linarith)
  rw [z_neg] at Z
  have H := mul_le_mul_of_nonpos_left (show z t ≤ -(1/2:ℝ) by linarith)
    (show t ≤ 0 by linarith)
  unfold h
  linarith

/-- A bounded linear combination has no logarithmically growing component. -/
theorem bounded_combination {A B M T : ℝ}
    (hb : ∀ t ≤ T, |A*z t+B*h t| ≤ M) : B = 0 := by
  by_contra hn
  have bp : 0 < |B| := abs_pos.mpr hn
  let C := (|M|+|A|)/|B|
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  let t := min T (-2*(C+2))
  have tT : t ≤ T := min_le_left _ _
  have tC : t ≤ -2*(C+2) := min_le_right _ _
  have t1 : t ≤ -1 := by linarith
  have H := h_lower t1
  have H0 : 0 ≤ h t := by linarith
  have AZ : |A*z t| ≤ |A| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_z t)
  have E : B*h t = (A*z t+B*h t)-A*z t := by ring
  have BH : |B| *h t ≤ M+|A| := by
    calc
      _ = |B*h t| := by rw [abs_mul,abs_of_nonneg H0]
      _ = |(A*z t+B*h t)-A*z t| := congrArg abs E
      _ ≤ |A*z t+B*h t|+|A*z t| := abs_sub _ _
      _ ≤ M+|A| := add_le_add (hb t tT) AZ
  have BC : |B| *C = |M|+|A| := by
    dsimp [C]
    field_simp
  have HC : C+1 ≤ h t := by linarith
  have Q := mul_le_mul_of_nonneg_left HC bp.le
  have Mabs := le_abs_self M
  nlinarith

/-- The two conserved Wronskians give the actual fundamental representation. -/
theorem homogeneous_representation {T t : ℝ} {u du : ℝ → ℝ}
    (D : ∀ x ≤ T, HasDerivAt u (du x) x)
    (DD : ∀ x ≤ T, HasDerivAt du (-2*p x*u x) x) (ht : t ≤ T) :
    u t = (k T*u T-h T*du T)*z t+(z T*du T-p T*u T)*h t := by
  have Wz := ODEBasis.mixed_wronskian_const
    (u := z) (du := p) (v := u) (dv := du) (V := fun x => -2*p x)
    (fun x _ => dz x) (fun x _ => dp x) D DD ht
  have Wh := ODEBasis.mixed_wronskian_const
    (u := h) (du := k) (v := u) (dv := du) (V := fun x => -2*p x)
    (fun x _ => dh x) (fun x _ => dk x) D DD ht
  linear_combination h t*Wz-z t*Wh-u t*wronskian t

/-- Bounded actual homogeneous solutions consist only of the bounded scale mode. -/
theorem homogeneous_bounded_span {T M : ℝ} {u du : ℝ → ℝ}
    (D : ∀ x ≤ T, HasDerivAt u (du x) x)
    (DD : ∀ x ≤ T, HasDerivAt du (-2*p x*u x) x)
    (hb : ∀ t ≤ T, |u t| ≤ M) :
    ∃ A : ℝ, ∀ t ≤ T, u t = A*z t := by
  have B : z T*du T-p T*u T = 0 := by
    apply bounded_combination (A := k T*u T-h T*du T) (M := M) (T := T)
    intro t ht
    rw [←homogeneous_representation D DD ht]
    exact hb t ht
  refine ⟨k T*u T-h T*du T, fun t ht => ?_⟩
  simpa only [B,zero_mul,add_zero] using homogeneous_representation D DD ht

/-- Bounded homogeneous scale solutions with zero outer trace vanish. -/
theorem homogeneous_zero {T M : ℝ} {u du : ℝ → ℝ} (hz : z T ≠ 0)
    (D : ∀ x ≤ T, HasDerivAt u (du x) x)
    (DD : ∀ x ≤ T, HasDerivAt du (-2*p x*u x) x)
    (hb : ∀ t ≤ T, |u t| ≤ M) (htrace : u T = 0) :
    ∀ t ≤ T, u t = 0 := by
  obtain ⟨A,HA⟩ := homogeneous_bounded_span D DD hb
  have AZ : A*z T = 0 := (HA T le_rfl).symm.trans htrace
  have A0 : A = 0 := (mul_eq_zero.mp AZ).resolve_right hz
  intro t ht
  simp only [HA t ht,A0,zero_mul]

/-- Actual compact moment equality needs profile equality only on its support. -/
theorem moment_congr {u v : ℝ → ℝ} (heq : ∀ t ∈ Icc (-1:ℝ) 1, u t = v t) :
    moment u = moment v := by
  unfold ScaleResolvent.moment prim
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  simp only [Pi.mul_apply,heq t ht]

/-- The actual ODE, boundedness, trace and compact moment close the augmented kernel.
No inward derivative or Wronskian limit is an input. -/
theorem augmented_zero {T c M : ℝ} {u du : ℝ → ℝ} (hT : threshold ≤ T)
    (D : ∀ x ≤ T, HasDerivAt u (du x) x)
    (DD : ∀ x ≤ T, HasDerivAt du (-2*p x*u x-c*source x) x)
    (hb : ∀ t ≤ T, |u t| ≤ M) (htrace : u T = 0) (hm : moment u = 0) :
    c = 0 ∧ ∀ t ≤ T, u t = 0 := by
  have HT : 1 ≤ T := by linarith [ScaleResolvent.threshold_ge_eight]
  have Z : z T ≠ 0 := (ScaleSource.z_pos (by linarith : 0 < T)).ne'
  let w : ℝ → ℝ := fun t => u t+c*response T t
  let dw : ℝ → ℝ := fun t => du t+c*ScaleOrthogonal.inverseSlope T source t
  have DW : ∀ x ≤ T, HasDerivAt w (dw x) x := by
    intro x hx
    exact (D x hx).add ((ScaleOrthogonal.inverse_hasDeriv T x
      ScaleSource.source_continuous).const_mul c)
  have DDW : ∀ x ≤ T, HasDerivAt dw (-2*p x*w x) x := by
    intro x hx
    convert (DD x hx).add ((ScaleOrthogonal.slope_hasDeriv T x
      ScaleSource.source_continuous).const_mul c) using 1
    dsimp [w,ScaleResolvent.response]
    ring
  have BW : ∀ t ≤ T, |w t| ≤ M+|c| *(3*(T+2)*ScaleSource.sourceSize) := by
    intro t ht
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb t ht) (mul_le_mul_of_nonneg_left
      (ScaleGrowth.zeroTrace_source_bound HT ht) (abs_nonneg c))
  have WT : w T = 0 := by
    simp [w,ScaleResolvent.response,htrace,PDELibBubble.HalfLine.boundary T source Z]
  have W0 := homogeneous_zero Z DW DDW BW WT
  have U : ∀ t ≤ T, u t = (-c)*response T t := by
    intro t ht
    have H := W0 t ht
    dsimp [w] at H
    linarith
  have UM : moment u = (-c)*denominator T := by
    calc
      _ = moment (fun t => (-c)*response T t) := moment_congr
        (fun t ht => U t (ht.2.trans HT))
      _ = (-c)*denominator T := ScaleResolvent.moment_const_mul (-c) (response T)
  have C0 : c = 0 := by
    have P : (-c)*denominator T = 0 := UM.symm.trans hm
    have N := (mul_eq_zero.mp P).resolve_right (ScaleResolvent.denominator_ne hT)
    linarith
  refine ⟨C0, fun t ht => ?_⟩
  simpa only [C0,neg_zero,zero_mul] using U t ht

/-- Compact moments subtract under continuity only on the actual support. -/
theorem moment_sub_on {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-1:ℝ) 1))
    (hv : ContinuousOn v (Icc (-1:ℝ) 1)) :
    moment (fun t => u t-v t) = moment u-moment v := by
  have iu := (ScaleSource.source_continuous.continuousOn.mul hu).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (-1:ℝ) ≤ 1)
  have iv := (ScaleSource.source_continuous.continuousOn.mul hv).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (-1:ℝ) ≤ 1)
  unfold ScaleResolvent.moment prim
  simp only [Pi.mul_apply,mul_sub]
  exact intervalIntegral.integral_sub iu iv

/-- Two bounded classical scale profiles with the same actual source, trace and
compact moment have the same multiplier and agree on the entire half-line. -/
theorem same_source {T c b Mu Mv : ℝ} {g u du v dv : ℝ → ℝ}
    (hT : threshold ≤ T)
    (DU : ∀ x ≤ T, HasDerivAt u (du x) x)
    (DDU : ∀ x ≤ T, HasDerivAt du (g x-2*p x*u x-c*source x) x)
    (DV : ∀ x ≤ T, HasDerivAt v (dv x) x)
    (DDV : ∀ x ≤ T, HasDerivAt dv (g x-2*p x*v x-b*source x) x)
    (BU : ∀ t ≤ T, |u t| ≤ Mu) (BV : ∀ t ≤ T, |v t| ≤ Mv)
    (htrace : u T = v T) (hm : moment u = moment v) :
    c = b ∧ ∀ t ≤ T, u t = v t := by
  have HT : 1 ≤ T := by linarith [ScaleResolvent.threshold_ge_eight]
  have CU : ContinuousOn u (Icc (-1:ℝ) 1) :=
    fun t ht => (DU t (ht.2.trans HT)).continuousAt.continuousWithinAt
  have CV : ContinuousOn v (Icc (-1:ℝ) 1) :=
    fun t ht => (DV t (ht.2.trans HT)).continuousAt.continuousWithinAt
  have D : ∀ x ≤ T, HasDerivAt (fun t => u t-v t) (du x-dv x) x :=
    fun x hx => (DU x hx).sub (DV x hx)
  have DD : ∀ x ≤ T, HasDerivAt (fun t => du t-dv t)
      (-2*p x*(u x-v x)-(c-b)*source x) x := by
    intro x hx
    convert (DDU x hx).sub (DDV x hx) using 1; ring
  have B : ∀ t ≤ T, |u t-v t| ≤ Mu+Mv :=
    fun t ht => (abs_sub _ _).trans (add_le_add (BU t ht) (BV t ht))
  have Bdry : u T-v T = 0 := sub_eq_zero.mpr htrace
  have Mom : moment (fun t => u t-v t) = 0 := by
    rw [moment_sub_on CU CV,hm,sub_self]
  obtain ⟨C,U⟩ := augmented_zero hT D DD B Bdry Mom
  exact ⟨sub_eq_zero.mp C,fun t ht => sub_eq_zero.mp (U t ht)⟩

end PDELibNextR19.ScaleUniqueness
