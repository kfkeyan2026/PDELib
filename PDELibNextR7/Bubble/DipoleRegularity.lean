import PDELibNextR7.Bubble.Dipole
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Joint Cartesian regularity of the physical translation inverse

Original private PDELib Lean proofs, 2026. This module supplements the R7 dipole
PDE identity with genuine global C² regularity for continuous forcing vanishing
near the centre. It uses the proved regular rational inner mode, not a convention
for derivatives at nondifferentiability points. No Fourier or general-domain
inverse is asserted here.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace PDELibNextR7.DipoleRegularity
open PDELibBubble.Disk PDELibBubble.Physical PDELibBubble.Jacobi

/-- Two derivatives of the channel inverse exist continuously for continuous data. -/
theorem channel_contDiff (L T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (TranslationGreen.inverse L T g) := by
  let v := TranslationGreen.inverse L T g
  let v' := fun t => TranslationGreen.slope L g t-
    (TranslationGreen.green L g T/TranslationGreen.w T)*TranslationGreen.dw t
  let v'' := fun t => (1-2*p t)*v t+g t
  have D (t : ℝ) : HasDerivAt v (v' t) t := TranslationGreen.inverse_deriv L T t hg
  have DD (t : ℝ) : HasDerivAt v' (v'' t) t := TranslationGreen.inverse_second_deriv L T t hg
  have Cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have Cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (D t).continuousAt
  have Cvv : Continuous v'' := by dsimp [v''];fun_prop
  have C1 : ContDiff ℝ 1 v' := contDiff_one_iff_deriv.mpr
    ⟨fun t => (DD t).differentiableAt,by rwa [show deriv v'=v'' from funext fun t => (DD t).deriv]⟩
  change ContDiff ℝ ((1:ℕ∞ω)+1) v
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (D t).differentiableAt,by norm_num,?_⟩
  rwa [show deriv v=v' from funext fun t => (D t).deriv]

theorem smooth_at_center {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hvan : ∀ t≤L, g t=0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => Dipole.lift a L g z.1 z.2) (0,0) := by
  let c := -(TranslationGreen.green L g (outer a)/TranslationGreen.w (outer a))*(2*a/Real.sqrt a)
  have M : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => c*PDELibNextR6.Bubble.translationX a z.1 z.2) (0,0) := by
    unfold PDELibNextR6.Bubble.translationX radiusSq
    fun_prop (disch := positivity)
  apply M.congr_of_eventuallyEq
  have U : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), radiusSq z.1 z.2<a*Real.exp (2*L) :=
    (isOpen_lt (show Continuous (fun z : ℝ × ℝ => radiusSq z.1 z.2) by unfold radiusSq;fun_prop)
      continuous_const).mem_nhds (by simp [radiusSq];positivity)
  exact U.mono fun z hz => Dipole.inner ha hvan hz

/-- Global joint Cartesian C² regularity of the actual physical inverse. -/
theorem lift_contDiff {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Dipole.lift a L g z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases H : radiusSq z.1 z.2=0
  · have hx : z.1=0 := by unfold radiusSq at H;nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    have hy : z.2=0 := by unfold radiusSq at H;nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    have Z : z=(0,0) := Prod.ext hx hy
    rw [Z]
    exact (smooth_at_center ha hvan).of_le (by norm_num)
  · have hs : 0<radiusSq z.1 z.2 := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm H)
    have V : ContDiff ℝ 2 (TranslationGreen.inverse L (outer a) g) := channel_contDiff L (outer a) hg
    have H1 : z.1^2+z.2^2≠0 := H
    have H2 : (z.1^2+z.2^2)/a≠0 := div_ne_zero H1 ha.ne'
    have M : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Dipole.solution a L g z.1 z.2) z := by
      unfold Dipole.solution Dipole.field Dipole.radial logRadius radiusSq
      fun_prop (disch := assumption)
    apply M.congr_of_eventuallyEq
    have U : ∀ᶠ w : ℝ × ℝ in 𝓝 z, 0<radiusSq w.1 w.2 :=
      (isOpen_lt continuous_const
        (show Continuous (fun w : ℝ × ℝ => radiusSq w.1 w.2) by unfold radiusSq;fun_prop)).mem_nhds hs
    exact U.mono fun w hw => by simp [Dipole.lift,hw.ne']

theorem liftY_contDiff {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Dipole.liftY a L g z.1 z.2) := by
  have H := lift_contDiff ha hg hvan
  simpa [Dipole.liftY,Function.comp_def] using H.comp (contDiff_snd.prodMk contDiff_fst)

/-- Classical solution certificate: C², the original Cartesian linearized PDE, and zero trace. -/
theorem classical_solution {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ}
    (hg : Continuous g) (hvan : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Dipole.lift a L g z.1 z.2) ∧
    (∀ x y, lap (Dipole.lift a L g) x y+
      PDELibNextR6.Bubble.potential a x y*Dipole.lift a L g x y=Dipole.forcing a g x y) ∧
    (∀ x y, radiusSq x y=1 → Dipole.lift a L g x y=0) :=
  ⟨lift_contDiff ha hg hvan,Dipole.full_equation ha hg hvan,fun _ _ hb => Dipole.outer_zero hb⟩

end PDELibNextR7.DipoleRegularity
