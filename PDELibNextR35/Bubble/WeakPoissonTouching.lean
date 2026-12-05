import PDELibNextR35.Bubble.WeakPoissonMollification

/-!
# Pointwise touching inequalities for actual continuous weak Jacobi solutions

Original private PDELib R35 proof by OpenAI Codex (contributor weak_laplacian_r35).
The original compact-test weak equation is mollified on a genuinely contained
ball. Uniform convergence of the actual state and its actual Laplacian, a
strict quadratic perturbation, and the classical maximum principle prove the
contact inequality. The test is only C² near the contact point; no classical
regularity of the weak solution or assumed viscosity property is used.
Retain inherited Mathlib, DifferentialGeometry and PDELib author credits.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology ContDiff
namespace PDELibNextR35.WeakPoissonTouching
open PDELibNextR22.SmoothWeakApproximation
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR35.WeakPoissonMollification

/-- A continuous solution of the actual compact C² weak equation satisfies the
upper-touching Laplacian inequality for every test that is C² at the contact
point. This is proved from the weak equation, not supplied as an extra premise. -/
theorem laplacian_le_of_localMax {Ω : Set ℂ} {u V F φ : ℂ → ℝ} {x : ℂ}
    (ho : IsOpen Ω) (hx : x∈Ω)
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hw : C2WeakOn Ω u V F) (hφ : ContDiffAt ℝ 2 φ x)
    (hm : IsLocalMax (fun y => u y-φ y) x) :
    F x-u x*V x ≤ Laplacian.laplacian φ x := by
  by_contra hle
  have hgap : 0<F x-u x*V x-Laplacian.laplacian φ x := by linarith
  let a := (F x-u x*V x-Laplacian.laplacian φ x)/16
  have ha : 0<a := by dsimp [a]; positivity
  have hg : ContinuousAt (fun y => F y-u y*V y-Laplacian.laplacian φ y) x :=
    (hF.continuousAt.sub (hu.continuousAt.mul hV.continuousAt)).sub
      hφ.continuousAt_laplacian
  have h8 : 8*a<F x-u x*V x-Laplacian.laplacian φ x := by dsimp [a]; linarith
  have hev : ∀ᶠ y in 𝓝 x, y∈Ω ∧ ContDiffAt ℝ 2 φ y ∧
      u y-φ y≤u x-φ x ∧ 8*a<F y-u y*V y-Laplacian.laplacian φ y := by
    filter_upwards [ho.mem_nhds hx,hφ.eventually (by norm_num),hm,
      hg.eventually (lt_mem_nhds h8)] with y hy hc hm' hg'
    exact ⟨hy,hc,hm',hg'⟩
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp hev
  let r := ρ/2
  have hr : 0<r := by dsimp [r]; positivity
  have hball : closedBall x r ⊆ ball x ρ := closedBall_subset_ball (by dsimp [r]; linarith)
  have hKΩ : closedBall x r ⊆ Ω := fun y hy => (hρsub (hball hy)).1
  have hφK (y : ℂ) (hy : y∈closedBall x r) : ContDiffAt ℝ 2 φ y :=
    (hρsub (hball hy)).2.1
  have hmK (y : ℂ) (hy : y∈closedBall x r) : u y-φ y≤u x-φ x :=
    (hρsub (hball hy)).2.2.1
  have hgK (y : ℂ) (hy : y∈closedBall x r) :
      8*a<F y-u y*V y-Laplacian.laplacian φ y := (hρsub (hball hy)).2.2.2
  let η := a*r^2/4
  have hη : 0<η := by dsimp [η]; positivity
  have heU := Metric.tendstoUniformlyOn_iff.mp
    (smooth_uniformOn hu (isCompact_closedBall x r)) η hη
  have heL := Metric.tendstoUniformlyOn_iff.mp
    (laplacian_smooth_uniformOn ho (isCompact_closedBall x r) hKΩ hu hV hF hw) a ha
  obtain ⟨n,hn,hL⟩ := (heU.and heL).exists
  have hU (y : ℂ) (hy : y∈closedBall x r) : |smooth u n y-u y|<η := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hn y hy
  have hD (y : ℂ) (hy : y∈closedBall x r) :
      |Laplacian.laplacian (smooth u n) y-(F y-u y*V y)|<a := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hL y hy
  have hsc : ContDiff ℝ 2 (smooth u n) := (smooth_contDiff hu n).of_le (by simp)
  have hq : ContDiff ℝ 2 (fun y : ℂ => ‖x-y‖^2) :=
    (contDiff_const.sub contDiff_id).norm_sq ℝ
  have hqL (y : ℂ) : Laplacian.laplacian (fun z : ℂ => a*‖x-z‖^2) y=4*a := by
    change Laplacian.laplacian (a • (fun z : ℂ => ‖x-z‖^2)) y=4*a
    rw [laplacian_smul a hq.contDiffAt,
      laplacian_comp_const_sub (fun z : ℂ => ‖z‖^2) x y,
      InnerProductSpace.laplacian_norm_sq]
    norm_num
    ring
  let f : ℂ → ℝ := fun y => smooth u n y-φ y-a*‖x-y‖^2
  have hfC : ContinuousOn f (closedBall x r) :=
    (hsc.continuous.continuousOn.sub (fun y hy =>
      (hφK y hy).continuousAt.continuousWithinAt)).sub
      (continuous_const.mul hq.continuous).continuousOn
  have hs : closure (ball x r)=closedBall x r := closure_ball x hr.ne'
  have hcmp := PDELib.Elliptic.MaximumPrinciple.le_of_laplacian_pos_of_le_frontier
    (s:=ball x r) (f:=f) (C:=u x-φ x-η)
    (hs ▸ isCompact_closedBall x r)
    (hs ▸ hfC.upperSemicontinuousOn) ?_ ?_ ?_
  · have hxK : x∈closedBall x r := mem_closedBall_self hr.le
    have H := hcmp x (hs.symm ▸ hxK)
    have E := (abs_lt.mp (hU x hxK)).1
    dsimp [f] at H
    simp only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,sub_zero] at H
    linarith
  · intro y hy
    have hyK : y∈closedBall x r := ball_subset_closedBall (interior_subset hy)
    exact (hsc.contDiffAt.sub (hφK y hyK)).sub (contDiffAt_const.mul hq.contDiffAt)
  · intro y hy
    have hyK : y∈closedBall x r := ball_subset_closedBall (interior_subset hy)
    change 0<Laplacian.laplacian ((smooth u n-φ)-(fun z => a*‖x-z‖^2)) y
    have hd1 : ContDiffAt ℝ 2 (smooth u n-φ) y := hsc.contDiffAt.sub (hφK y hyK)
    have hd2 : ContDiffAt ℝ 2 (fun z : ℂ => a*‖x-z‖^2) y :=
      contDiffAt_const.mul hq.contDiffAt
    rw [hd1.laplacian_sub hd2,hqL]
    rw [hsc.contDiffAt.laplacian_sub (hφK y hyK)]
    have E := (abs_lt.mp (hD y hyK)).1
    have G := hgK y hyK
    linarith
  · intro y hy
    have hyK : y∈closedBall x r := hs ▸ frontier_subset_closure hy
    have hyn : ‖x-y‖=r := by
      rw [frontier_ball x hr.ne'] at hy
      simpa only [mem_sphere,dist_eq_norm,norm_sub_rev] using hy
    have E := (abs_lt.mp (hU y hyK)).2
    have M := hmK y hyK
    dsimp [f]
    rw [hyn]
    dsimp [η] at E ⊢
    nlinarith [mul_pos ha (sq_pos_of_pos hr)]

end PDELibNextR35.WeakPoissonTouching
