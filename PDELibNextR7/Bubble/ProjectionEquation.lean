import PDELibNextR7.Bubble.MovingProjection

/-!
# Physical equation of the actual projected moving bubble
Original Lean proofs, private research scope. The complex-plane Laplacian is
mathlib's coordinate-independent Laplacian. The centre belongs to the domain;
all derivatives below hold there too, without a puncture or a supplied PDE.
-/
noncomputable section
open Set Metric InnerProductSpace Real
namespace PDELibNextR7.MovingProjection

set_option maxHeartbeats 1000000

theorem sqDist_cartesian (ξ z : ℂ) :
    sqDist ξ z=(z.re-ξ.re)^2+(z.im-ξ.im)^2 := by
  unfold sqDist
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pow_two]

def coreGradient (a : ℝ) (ξ z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-4*(z.re-ξ.re)/(a+sqDist ξ z)) • Complex.reCLM +
  (-4*(z.im-ξ.im)/(a+sqDist ξ z)) • Complex.imCLM

theorem core_fderiv {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    HasFDerivAt (core a ξ) (coreGradient a ξ z) z := by
  have hr := (Complex.reCLM.hasFDerivAt (x:=z)).sub_const ξ.re
  have hi := (Complex.imCLM.hasFDerivAt (x:=z)).sub_const ξ.im
  have hQ := ((hr.pow 2).add (hi.pow 2)).const_add a
  have hn : a+((z.re-ξ.re)^2+(z.im-ξ.im)^2)≠0 := by positivity
  have h := (hQ.log hn).const_mul (-2)
  convert h using 1
  · funext w; simp only [core,sqDist_cartesian,Complex.reCLM_apply,Complex.imCLM_apply];rfl
  · ext w
    simp [coreGradient,sqDist_cartesian]
    ring

theorem core_smooth {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    ContDiffAt ℝ 2 (core a ξ) z := by
  unfold core
  apply contDiffAt_const.mul
  apply ContDiffAt.log
  · unfold sqDist
    exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  · unfold sqDist; positivity

/-- Exact all-plane source of the translated core, including z=ξ. -/
theorem core_laplacian {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    -Laplacian.laplacian (core a ξ) z = 8*a/(a+sqDist ξ z)^2 := by
  have hr := (Complex.reCLM.hasFDerivAt (x:=z)).sub_const ξ.re
  have hi := (Complex.imCLM.hasFDerivAt (x:=z)).sub_const ξ.im
  have hQ := ((hr.pow 2).add (hi.pow 2)).const_add a
  have hn : a+((z.re-ξ.re)^2+(z.im-ξ.im)^2)≠0 := by positivity
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt z hQ
  have hX := ((hr.const_mul (-4)).mul hInv).smul_const Complex.reCLM
  have hY := ((hi.const_mul (-4)).mul hInv).smul_const Complex.imCLM
  have H := hX.add hY
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,Complex.reCLM_apply,
    Complex.imCLM_apply,← sqDist_cartesian,← div_eq_mul_inv] at H
  change HasFDerivAt (𝕜:=ℝ) (coreGradient a ξ) _ z at H
  have hfull : fderiv ℝ (core a ξ)=coreGradient a ξ := funext fun w => (core_fderiv ha ξ w).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hfull]
  rw [H.fderiv]
  simp [sqDist_cartesian]
  field_simp
  ring

/-- The constructed projected bubble is a genuine solution of the projected
linear Poisson equation on an arbitrary regular planar domain. -/
theorem projected_equation {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ D.region) :
    -Laplacian.laplacian (projected D a ξ) z = 8*a/(a+sqDist ξ z)^2 := by
  have hH := regularLift_harmonic hd hsep
  have hE := (error_harmonic_bounds ha.le hd hsep).1
  change -Laplacian.laplacian ((core a ξ + regularLift D ξ)+error D a ξ) z = _
  erw [((core_smooth ha ξ z).add (hH.1 z hz).1).laplacian_add (hE.1 z hz).1,
    (core_smooth ha ξ z).laplacian_add (hH.1 z hz).1,
    (hH.1 z hz).2.self_of_nhds,(hE.1 z hz).2.self_of_nhds]
  simpa using core_laplacian ha ξ z

/-- Classical regularity at the moving centre and everywhere else in the domain. -/
theorem projected_smooth {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ D.region) :
    ContDiffAt ℝ 2 (projected D a ξ) z :=
  ((core_smooth ha ξ z).add ((regularLift_harmonic hd hsep).1 z hz).1).add
    (((error_harmonic_bounds ha.le hd hsep).1.1 z hz).1)

end PDELibNextR7.MovingProjection
