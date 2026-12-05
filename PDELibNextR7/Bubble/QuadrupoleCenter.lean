import PDELibNextR6.Bubble.Quadrupole
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Quadrupole right inverse through the physical bubble centre

Original private PDELib Lean proofs, 2026. We reuse the R6 Cartesian n=2
calculation and prove that inner-vanishing data leave the regular rational
quadrupole mode. This supplies actual smoothness at the centre, the full-plane
pointwise PDE, and the disk bound without a puncture or inner-annulus hypothesis.
The source is continuous and vanishes below a finite log-radius endpoint;
no full Fourier reconstruction or general-domain boundary correction is claimed.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PDELibNextR7.QuadrupoleCenter
open PDELibBubble.Disk PDELibBubble.Physical PDELibBubble.Jacobi
open PDELibNextR6

def coefficient (L T : ℝ) (g : ℝ → ℝ) :=
  prim L (AngularGreen.q (-2)*g) T/AngularGreen.W 2-
    AngularGreen.source L T 2 g T/AngularGreen.q 2 T

/-- The regular Cartesian homogeneous quadrupole, including its centre. -/
def mode (a x y : ℝ) := (x^2-y^2)*(radiusSq x y+3*a)/(a*(radiusSq x y+a))

private theorem empty {L t : ℝ} (ht : t≤L) {g : ℝ → ℝ} (hg : ∀ s≤L, g s=0)
    (v : ℝ → ℝ) : prim L (v*g) t=0 := by
  unfold prim
  calc
    _ = ∫ _ in L..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_comm,uIcc_of_le ht] at hs
      simp [hg s hs.2]
    _ = 0 := by simp

/-- At and below the inner endpoint only the regular n=2 fundamental solution remains. -/
theorem inverse_inner {L t : ℝ} (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (ht : t≤L) (hvan : ∀ s≤L, g s=0) :
    AngularGreen.inverse L T 2 g t=coefficient L T g*AngularGreen.q 2 t := by
  have cq : Continuous (AngularGreen.q (-2)) :=
    continuous_iff_continuousAt.mpr fun s => (AngularGreen.q_deriv (-2) s).continuousAt
  have I := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((cq.mul hg).intervalIntegrable L t) ((cq.mul hg).intervalIntegrable t T)
  change prim L (AngularGreen.q (-2)*g) t+prim t (AngularGreen.q (-2)*g) T=
    prim L (AngularGreen.q (-2)*g) T at I
  rw [empty ht hvan] at I
  simp only [zero_add] at I
  unfold AngularGreen.inverse coefficient
  unfold AngularGreen.source
  rw [empty ht hvan,I]
  ring

private theorem q2_mono : Monotone (AngularGreen.q 2) := by
  apply monotone_of_hasDerivAt_nonneg (AngularGreen.q_deriv 2)
  intro t
  unfold AngularGreen.dq p
  apply mul_nonneg (Real.exp_pos _).le
  nlinarith [sq_nonneg (z t-1)]

/-- The R6 channel bound extends through the entire inner half-line for inner-zero data. -/
theorem channel_bound {L T t : ℝ} (hLT : L≤T) (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hvan : ∀ s≤L, g s=0) :
    |AngularGreen.inverse L T 2 g t|≤3*AngularGreen.mass L T g := by
  by_cases hinner : L≤t
  · exact AngularGreen.uniform (by norm_num) hinner ht hg
  · have htl : t≤L := (lt_of_not_ge hinner).le
    have A := AngularGreen.uniform (n:=(2:ℝ)) (L:=L) (T:=T) (t:=L)
      (by norm_num) le_rfl hLT hg
    rw [inverse_inner T hg htl hvan,inverse_inner T hg le_rfl hvan] at *
    rw [abs_mul,abs_of_pos (AngularGreen.q_positive (by norm_num) t)]
    rw [abs_mul,abs_of_pos (AngularGreen.q_positive (by norm_num) L)] at A
    exact (mul_le_mul_of_nonneg_left (q2_mono htl) (abs_nonneg _)).trans A

theorem inner {a L x y : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) (hinner : radiusSq x y<a*Real.exp (2*L)) :
    Quadrupole.solution a L g x y=coefficient L (outer a) g*mode a x y := by
  by_cases H : radiusSq x y=0
  · have hx : x=0 := by unfold radiusSq at H;nlinarith [sq_nonneg x,sq_nonneg y]
    have hy : y=0 := by unfold radiusSq at H;nlinarith [sq_nonneg x,sq_nonneg y]
    simp [Quadrupole.solution,Quadrupole.field,mode,hx,hy]
  have hs : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm H)
  have ht : logRadius a (radiusSq x y)≤L := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    rw [Real.log_le_iff_le_exp (div_pos hs ha)]
    apply (div_le_iff₀ ha).2
    simpa [mul_comm] using hinner.le
  rw [Quadrupole.solution_formula,inverse_inner (outer a) hg ht hvan]
  unfold AngularGreen.q
  rw [exp_chart ha hs,dilation ha hs]
  unfold mode
  have haS : radiusSq x y+a≠0 := by positivity
  field_simp
  ring

/-- The extended quadrupole is genuinely smooth in both Cartesian variables at the centre. -/
theorem smooth_at_center {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => Quadrupole.solution a L g z.1 z.2) (0,0) := by
  have M : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => coefficient L (outer a) g*mode a z.1 z.2) (0,0) := by
    unfold mode radiusSq
    fun_prop (disch := positivity)
  apply M.congr_of_eventuallyEq
  have U : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), radiusSq z.1 z.2<a*Real.exp (2*L) :=
    (isOpen_lt (show Continuous (fun z : ℝ × ℝ => radiusSq z.1 z.2) by unfold radiusSq;fun_prop)
      continuous_const).mem_nhds (by simp [radiusSq];positivity)
  exact U.mono fun z hz => inner ha hg hvan hz

/-- The ODE solution is C² for continuous forcing; no forcing derivative is assumed. -/
theorem channel_contDiff (L T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (AngularGreen.inverse L T 2 g) := by
  let c := AngularGreen.source L T 2 g T/AngularGreen.q 2 T
  let v' := fun t => AngularGreen.sourceSlope L T 2 g t-c*AngularGreen.dq 2 t
  let v'' := fun t => (2^2-2*p t)*AngularGreen.source L T 2 g t+g t-
    c*((2^2-2*p t)*AngularGreen.q 2 t)
  have D (t : ℝ) : HasDerivAt (AngularGreen.inverse L T 2 g) (v' t) t :=
    (AngularGreen.source_deriv L T 2 t hg).sub ((AngularGreen.q_deriv 2 t).const_mul c)
  have DD (t : ℝ) : HasDerivAt v' (v'' t) t :=
    (AngularGreen.slope_deriv (by norm_num : (1:ℝ)<2) L T t hg).sub
      ((AngularGreen.dq_deriv 2 t).const_mul c)
  have Cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have Cs : Continuous (AngularGreen.source L T 2 g) :=
    continuous_iff_continuousAt.mpr fun t => (AngularGreen.source_deriv L T 2 t hg).continuousAt
  have Cq : Continuous (AngularGreen.q 2) :=
    continuous_iff_continuousAt.mpr fun t => (AngularGreen.q_deriv 2 t).continuousAt
  have Cv : Continuous v'' := by dsimp [v''];fun_prop
  have C1 : ContDiff ℝ 1 v' := contDiff_one_iff_deriv.mpr
    ⟨fun t => (DD t).differentiableAt,by rwa [show deriv v'=v'' from funext fun t => (DD t).deriv]⟩
  change ContDiff ℝ ((1:ℕ∞ω)+1) (AngularGreen.inverse L T 2 g)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (D t).differentiableAt,by norm_num,?_⟩
  rwa [show deriv (AngularGreen.inverse L T 2 g)=v' from funext fun t => (D t).deriv]

/-- Global joint C² regularity includes the centre and all nonzero Cartesian points. -/
theorem solution_contDiff {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Quadrupole.solution a L g z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases H : radiusSq z.1 z.2=0
  · have hx : z.1=0 := by unfold radiusSq at H;nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    have hy : z.2=0 := by unfold radiusSq at H;nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    have Z : z=(0,0) := Prod.ext hx hy
    rw [Z]
    exact (smooth_at_center ha hg hvan).of_le (by norm_num)
  · have hs : 0<radiusSq z.1 z.2 := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm H)
    have V : ContDiff ℝ 2 (AngularGreen.inverse L (outer a) 2 g) := channel_contDiff L (outer a) hg
    have H1 : z.1^2+z.2^2≠0 := H
    have H2 : (z.1^2+z.2^2)/a≠0 := div_ne_zero H1 ha.ne'
    unfold Quadrupole.solution Quadrupole.field Quadrupole.radial logRadius radiusSq
    fun_prop (disch := assumption)

/-- Antisymmetry identity for the total derivative operator. Classical regularity
for inner-zero data is certified separately by `classical_solution`. -/
theorem center_equation (a L : ℝ) (g : ℝ → ℝ) :
    lap (Quadrupole.solution a L g) 0 0+
      8*a/(a+radiusSq 0 0)^2*Quadrupole.solution a L g 0 0=0 := by
  have E : (fun y => Quadrupole.solution a L g 0 y)=fun y => -Quadrupole.solution a L g y 0 := by
    funext y;exact Quadrupole.interchange a L y 0 g
  unfold lap
  rw [E]
  have N : deriv (fun y => -Quadrupole.solution a L g y 0)=
      -deriv (fun y => Quadrupole.solution a L g y 0) := by
    funext t
    exact deriv.neg
  rw [N]
  change deriv (deriv (fun y => Quadrupole.solution a L g y 0)) 0+
    deriv (-deriv (fun y => Quadrupole.solution a L g y 0)) 0+_=0
  rw [deriv.neg]
  have Z : Quadrupole.solution a L g 0 0=0 := by simp [Quadrupole.solution,Quadrupole.field]
  rw [Z]
  ring

def forcing (a : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  if radiusSq x y=0 then 0 else
    (x^2-y^2)/(radiusSq x y)^2*g (logRadius a (radiusSq x y))

/-- Pointwise identity for the total derivative operator, including the centre.
Use `classical_solution` for the PDE certificate with global C² regularity. -/
theorem equation {a : ℝ} (ha : 0<a) (L : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (x y : ℝ) :
    lap (Quadrupole.solution a L g) x y+8*a/(a+radiusSq x y)^2*Quadrupole.solution a L g x y=
      forcing a g x y := by
  by_cases H : radiusSq x y=0
  · have hx : x=0 := by unfold radiusSq at H;nlinarith [sq_nonneg x,sq_nonneg y]
    have hy : y=0 := by unfold radiusSq at H;nlinarith [sq_nonneg x,sq_nonneg y]
    subst x;subst y
    simpa [forcing,radiusSq] using center_equation a L g
  have hs : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm H)
  have E := Quadrupole.equation ha L hg hs
  simp only [forcing,ite_eq_right H]
  field_simp at E ⊢
  nlinarith

/-- Classical whole-plane right inverse: global C², actual PDE at every point, and zero outer trace. -/
theorem classical_solution {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ}
    (hg : Continuous g) (hvan : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Quadrupole.solution a L g z.1 z.2) ∧
    (∀ x y, lap (Quadrupole.solution a L g) x y+
      8*a/(a+radiusSq x y)^2*Quadrupole.solution a L g x y=forcing a g x y) ∧
    (∀ x y, radiusSq x y=1 → Quadrupole.solution a L g x y=0) :=
  ⟨solution_contDiff ha hg hvan,equation ha L hg,fun _ _ hb => Quadrupole.outer_zero hb⟩

/-- Whole-disk bound, with the original R6 constant 3 and unweighted log-radius L¹ norm. -/
theorem uniform_bound {a L x y : ℝ} (ha : 0<a) (hLT : L≤outer a)
    (hb : radiusSq x y≤1) {g : ℝ → ℝ} (hg : Continuous g) (hvan : ∀ t≤L, g t=0) :
    |Quadrupole.solution a L g x y|≤3*AngularGreen.mass L (outer a) g := by
  by_cases H : radiusSq x y=0
  · have hx : x=0 := by unfold radiusSq at H;nlinarith [sq_nonneg x,sq_nonneg y]
    have hy : y=0 := by unfold radiusSq at H;nlinarith [sq_nonneg x,sq_nonneg y]
    have M : 0≤AngularGreen.mass L (outer a) g :=
      intervalIntegral.integral_nonneg_of_forall hLT fun t => abs_nonneg (g t)
    simp [Quadrupole.solution,Quadrupole.field,hx,hy]
    linarith
  have hs : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm H)
  have houter : logRadius a (radiusSq x y)≤outer a := by
    change Real.log (radiusSq x y/a)/2≤Real.log (1/a)/2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hs ha) (div_le_div_of_nonneg_right hb ha.le)) (by norm_num)
  have A := channel_bound hLT houter hg hvan
  have Q : |(x^2-y^2)/radiusSq x y|≤1 := by
    rw [abs_div,abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    apply abs_le.mpr
    constructor <;> dsimp [radiusSq] <;> nlinarith [sq_nonneg x,sq_nonneg y]
  rw [Quadrupole.solution_formula,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) Q).trans A

end PDELibNextR7.QuadrupoleCenter
