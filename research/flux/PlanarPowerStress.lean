import PDELib.External.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.GreenIdentity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The planar stress tensor of a cross-coupled Lane–Emden system

The potential and both entries of the gradients are evaluated on the given functions.
The hypotheses on the Laplacians are precisely the two pointwise field equations.
The last identity is centred at an arbitrary point in the plane.

Original PDELib private research code by OpenAI Codex. The Cartesian divergence and
Laplacian coordinate identity are from the R58 adaptation of
qinz1yang/differential-geometry (commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3,
Apache-2.0). Hessian symmetry and real-power differentiation use mathlib.
The application follows Proposition 2.8 of the owner's planar Lane–Emden manuscript.
-/

noncomputable section

open InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis

namespace PlanarLE.Prop28.PowerStress

/-- Directional derivative in a constant planar direction. -/
def directional (f : ℂ → ℝ) (e z : ℂ) : ℝ := fderiv ℝ f z e

/-- The first diagonal entry of the gradient part of the stress tensor. -/
def diagonal (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  directional u 1 z * directional v 1 z - directional u Complex.I z * directional v Complex.I z

/-- The common off-diagonal entry of the stress tensor. -/
def xy (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  directional u 1 z * directional v Complex.I z + directional u Complex.I z * directional v 1 z

def primitive (s : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (s + 1)⁻¹ * f z ^ (s + 1)

def potential (p q : ℝ) (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  primitive q u z + primitive p v z

def xx (p q : ℝ) (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  diagonal u v z + potential p q u v z

def yy (p q : ℝ) (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  potential p q u v z - diagonal u v z

/-- One component of the stress tensor contracted with the centred position vector. -/
def moment (a : ℂ) (f g : ℂ → ℝ) (z : ℂ) : ℝ :=
  (z.re - a.re) * f z + (z.im - a.im) * g z

def dilationX (a : ℂ) (p q : ℝ) (u v : ℂ → ℝ) : ℂ → ℝ :=
  moment a (xx p q u v) (xy u v)

def dilationY (a : ℂ) (p q : ℝ) (u v : ℂ → ℝ) : ℂ → ℝ :=
  moment a (xy u v) (yy p q u v)

private theorem directional_c1 {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (e : ℂ) :
    ContDiffAt ℝ 1 (directional f e) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem directional_deriv {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (e h : ℂ) :
    fderiv ℝ (directional f e) z h = fderiv ℝ (fderiv ℝ f) z h e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

private theorem primitive_c1 {s : ℝ} {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hs : 0 ≤ s) : ContDiffAt ℝ 1 (primitive s f) z := by
  have hf₁ : ContDiffAt ℝ 1 f z := hf.of_le (by norm_num)
  have hpow : ContDiffAt ℝ 1 (fun x => f x ^ (s + 1)) z :=
    hf₁.rpow_const_of_le (m := 1) (by norm_num; linarith)
  exact contDiffAt_const.mul hpow

theorem primitive_hasFDerivAt {s : ℝ} {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hs : 0 ≤ s) :
    HasFDerivAt (primitive s f) (f z ^ s • fderiv ℝ f z) z := by
  have hden : s + 1 ≠ 0 := by linarith
  have hpow := hf.hasFDerivAt.rpow_const (p := s + 1) (Or.inr (by linarith))
  have h := hpow.const_smul (s + 1)⁻¹
  change HasFDerivAt (primitive s f) _ z at h
  simpa [smul_smul, smul_eq_mul, ← mul_assoc, hden] using h

theorem potential_hasFDerivAt {p q : ℝ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    HasFDerivAt (potential p q u v) (u z ^ q • fderiv ℝ u z + v z ^ p • fderiv ℝ v z) z :=
  (primitive_hasFDerivAt hu hq).add (primitive_hasFDerivAt hv hp)

theorem entries_contDiffAt {p q : ℝ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ContDiffAt ℝ 1 (xx p q u v) z ∧ ContDiffAt ℝ 1 (xy u v) z ∧
      ContDiffAt ℝ 1 (yy p q u v) z := by
  have hdiag : ContDiffAt ℝ 1 (diagonal u v) z :=
    ((directional_c1 hu 1).mul (directional_c1 hv 1)).sub
      ((directional_c1 hu Complex.I).mul (directional_c1 hv Complex.I))
  have hxy : ContDiffAt ℝ 1 (xy u v) z :=
    ((directional_c1 hu 1).mul (directional_c1 hv Complex.I)).add
      ((directional_c1 hu Complex.I).mul (directional_c1 hv 1))
  have hF : ContDiffAt ℝ 1 (potential p q u v) z := (primitive_c1 hu hq).add (primitive_c1 hv hp)
  exact ⟨hdiag.add hF, hxy, hF.sub hdiag⟩

private theorem moment_c1 (a : ℂ) {f g : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z) : ContDiffAt ℝ 1 (moment a f g) z :=
  ((Complex.reCLM.contDiff.contDiffAt.sub contDiffAt_const).mul hf).add
    ((Complex.imCLM.contDiff.contDiffAt.sub contDiffAt_const).mul hg)

theorem dilations_contDiffAt (a : ℂ) {p q : ℝ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ContDiffAt ℝ 1 (dilationX a p q u v) z ∧ ContDiffAt ℝ 1 (dilationY a p q u v) z := by
  obtain ⟨hxx, hxy, hyy⟩ := entries_contDiffAt hu hv hp hq
  exact ⟨moment_c1 a hxx hxy, moment_c1 a hxy hyy⟩

/-- Both Cartesian translation identities follow at the point at which the PDE holds. -/
theorem translation_divergence {p q : ℝ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hΔu : -Laplacian.laplacian u z = v z ^ p)
    (hΔv : -Laplacian.laplacian v z = u z ^ q) :
    complexDivergence (xx p q u v) (xy u v) z = 0 ∧
      complexDivergence (xy u v) (yy p q u v) z = 0 := by
  have du (e : ℂ) := ((directional_c1 hu e).differentiableAt (by norm_num)).hasFDerivAt
  have dv (e : ℂ) := ((directional_c1 hv e).differentiableAt (by norm_num)).hasFDerivAt
  have dA := ((du 1).mul (dv 1)).sub ((du Complex.I).mul (dv Complex.I))
  have dB := ((du 1).mul (dv Complex.I)).add ((du Complex.I).mul (dv 1))
  change HasFDerivAt (diagonal u v) _ z at dA
  change HasFDerivAt (xy u v) _ z at dB
  have dF := potential_hasFDerivAt (hu.differentiableAt (by norm_num))
    (hv.differentiableAt (by norm_num)) hp hq
  have dX := dA.add dF
  have dY := dF.sub dA
  change HasFDerivAt (xx p q u v) _ z at dX
  change HasFDerivAt (yy p q u v) _ z at dY
  have su := (hu.isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) Complex.I
  have sv := (hv.isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) Complex.I
  constructor
  · unfold complexDivergence
    rw [dX.fderiv, dB.fderiv]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      directional_deriv hu, directional_deriv hv, ← hΔu, ← hΔv, laplacian_complex_eq_fderiv, su, sv]
    unfold directional
    ring
  · unfold complexDivergence
    rw [dB.fderiv, dY.fderiv]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      directional_deriv hu, directional_deriv hv, ← hΔu, ← hΔv, laplacian_complex_eq_fderiv, su, sv]
    unfold directional
    ring

/-- Divergence of a planar symmetric tensor contracted with the centred position. -/
theorem moment_divergence (a : ℂ) {f g h : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    complexDivergence (moment a f g) (moment a g h) z =
      f z + h z + (z.re - a.re) * complexDivergence f g z +
        (z.im - a.im) * complexDivergence g h z := by
  have hr := (Complex.reCLM.hasFDerivAt (x := z)).sub_const a.re
  have hi := (Complex.imCLM.hasFDerivAt (x := z)).sub_const a.im
  have dx := (hr.mul hf.hasFDerivAt).add (hi.mul hg.hasFDerivAt)
  have dy := (hr.mul hg.hasFDerivAt).add (hi.mul hh.hasFDerivAt)
  change HasFDerivAt (moment a f g) _ z at dx
  change HasFDerivAt (moment a g h) _ z at dy
  unfold complexDivergence
  rw [dx.fderiv, dy.fderiv]
  simp [smul_eq_mul]
  ring

/-- The gradient stress has zero trace in two dimensions. -/
theorem stress_trace (p q : ℝ) (u v : ℂ → ℝ) (z : ℂ) :
    xx p q u v z + yy p q u v z = 2 * potential p q u v z := by
  unfold xx yy
  ring

/-- The local dilation identity at an arbitrary centre, before integration on a disk. -/
theorem dilation_divergence (a : ℂ) {p q : ℝ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hΔu : -Laplacian.laplacian u z = v z ^ p)
    (hΔv : -Laplacian.laplacian v z = u z ^ q) :
    complexDivergence (dilationX a p q u v) (dilationY a p q u v) z =
      2 * potential p q u v z := by
  obtain ⟨hx, hm, hy⟩ := entries_contDiffAt hu hv hp hq
  obtain ⟨h₁, h₂⟩ := translation_divergence hu hv hp hq hΔu hΔv
  rw [dilationX, dilationY, moment_divergence a (hx.differentiableAt (by norm_num))
    (hm.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num)), h₁, h₂]
  simpa only [mul_zero, add_zero] using stress_trace p q u v z

end PlanarLE.Prop28.PowerStress
