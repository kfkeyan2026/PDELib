import PDELibNextR14.Bubble.PhysicalWeakGeometry
import PDELibNextR13.Bubble.AngularPhysical

/-!
# Actual Cartesian Laplacian products and punctured test construction

Original private PDELib R15 proofs by OpenAI Codex, 2026. All directional
terms are actual real Fréchet derivatives, and center exclusion follows from
an actual neighbourhood plateau. Mathlib and inherited PDELib authorship and
source notices are retained. For the commissioning researcher's private use.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
namespace PDELibNextR15.PhysicalProduct

/-- First derivative of a physical test along a fixed affine line. -/
theorem deriv_line {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x v : ℂ) :
    deriv (fun s : ℝ => f (x+s • v)) 0=fderiv ℝ f x v := by
  have hγ : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have hfd : HasFDerivAt f (fderiv ℝ f (x+(0:ℝ) • v)) (x+(0:ℝ) • v) :=
    (hf.differentiable (by norm_num) _).hasFDerivAt
  have H := hfd.comp_hasDerivAt 0 hγ
  simpa only [Function.comp_def,zero_smul,add_zero] using H.deriv

/-- The actual second derivative along an affine physical line. -/
theorem second_line {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x v : ℂ) :
    deriv (deriv (fun s : ℝ => f (x+s • v))) 0=
      fderiv ℝ (fderiv ℝ f) x v v := by
  have H := PDELibNextR13.PolarDifferential.second_curve hf
    (fun s => by simpa only [one_smul] using
      (((hasDerivAt_id s).smul_const v).const_add x))
    (hasDerivAt_const (0:ℝ) v)
  simpa only [id_eq,zero_smul,add_zero,map_zero] using H

/-- Product rule for the genuine directional Hessian. -/
theorem second_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x v : ℂ) :
    fderiv ℝ (fderiv ℝ (fun y => f y*g y)) x v v=
      fderiv ℝ (fderiv ℝ f) x v v*g x+
      2*fderiv ℝ f x v*fderiv ℝ g x v+
      f x*fderiv ℝ (fderiv ℝ g) x v v := by
  have hc : ContDiff ℝ 2 (fun s : ℝ => x+s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have H := PDELibNextR13.AngularPhysical.second_product (hf.comp hc) (hg.comp hc) 0
  simpa only [Function.comp_def,second_line (hf.mul hg),second_line hf,second_line hg,deriv_line hf,
    deriv_line hg,zero_smul,add_zero] using H

/-- The Cartesian Laplacian product formula, with actual coordinate gradients. -/
theorem laplacian_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℂ) :
    Laplacian.laplacian (fun y => f y*g y) x=
      g x*Laplacian.laplacian f x+f x*Laplacian.laplacian g x+
      2*(fderiv ℝ f x 1*fderiv ℝ g x 1+
        fderiv ℝ f x Complex.I*fderiv ℝ g x Complex.I) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,second_mul hf hg]
  ring

/-- Remove the center using a cutoff which is genuinely one near the center. -/
def truncated (f β : ℂ → ℝ) (x : ℂ) : ℝ := f x*(1-β x)

theorem truncated_contDiff {f β : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hβ : ContDiff ℝ 2 β) : ContDiff ℝ 2 (truncated f β) :=
  hf.mul (contDiff_const.sub hβ)

theorem truncated_support (f β : ℂ → ℝ) : tsupport (truncated f β) ⊆ tsupport f :=
  tsupport_mul_subset_left

theorem truncated_compact {f β : ℂ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (truncated f β) := hf.mul_right

theorem truncated_avoids_center {f β : ℂ → ℝ} {ξ : ℂ}
    (hβ : β =ᶠ[𝓝 ξ] (fun _ => (1:ℝ))) : ξ∉tsupport (truncated f β) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [hβ] with x hx
  simp only [truncated,hx,sub_self,mul_zero,Pi.zero_apply]

/-- Explicit cutoff-test Laplacian, including both error contributions. -/
theorem laplacian_truncated {f β : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hβ : ContDiff ℝ 2 β) (x : ℂ) :
    Laplacian.laplacian (truncated f β) x=
      (1-β x)*Laplacian.laplacian f x-f x*Laplacian.laplacian β x-
      2*(fderiv ℝ f x 1*fderiv ℝ β x 1+
        fderiv ℝ f x Complex.I*fderiv ℝ β x Complex.I) := by
  change Laplacian.laplacian (fun y => f y*(1-β y)) x=_
  rw [laplacian_mul hf (contDiff_const.sub hβ)]
  have E : Laplacian.laplacian (fun y : ℂ => 1-β y) x= -Laplacian.laplacian β x := by
    simpa only [Pi.sub_def,laplacian_const,Pi.zero_apply,zero_sub] using
      (show ContDiffAt ℝ 2 (fun _ : ℂ => (1:ℝ)) x from contDiff_const.contDiffAt).laplacian_sub hβ.contDiffAt
  have D : fderiv ℝ (fun y : ℂ => 1-β y) x= -fderiv ℝ β x := by
    change fderiv ℝ ((fun _ : ℂ => (1:ℝ))-β) x = _
    rw [fderiv_sub (differentiableAt_const (c:=(1:ℝ)))
      (hβ.differentiable (by norm_num) x)]
    simp only [fderiv_const_apply,zero_sub]
  rw [E,D]
  simp only [neg_apply]
  ring

end PDELibNextR15.PhysicalProduct
