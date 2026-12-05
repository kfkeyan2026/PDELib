module
public import PDELibNextR2.Elliptic.NewtonPointSource

/-! # The Newton fundamental solution in physical coordinates
The pole can be any Euclidean point. The normalization, local harmonicity
and distributional pairing fix the sign for Dirichlet Green functions.
New PDELib proof using OpenAI/math's radial calculation and Mathlib Haar volume. -/
@[expose] public noncomputable section
open MeasureTheory Metric Set InnerProductSpace Filter
open scoped Topology
open PDELib.External.OpenAI.Analysis.PDE.Schauder
namespace PDELib.Elliptic.NewtonPotential
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def coefficient (d : ℕ) : ℝ :=
  ((d:ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (d-2))⁻¹

def pole (a : X) (y : X) : ℝ :=
  coefficient d * ‖y-a‖ ^ (2-(d:ℝ))

theorem pole_pairing (hd : 3 ≤ d) {φ : X → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (a : X) :
    ∫ y, pole a y * (-Laplacian.laplacian φ y) = φ a := by
  let F (y : X) := pole a y * (-Laplacian.laplacian φ y)
  have htrans := integral_sub_left_eq_self F volume a
  change ∫ y, F y = _
  rw [← htrans]
  have he : (fun y => F (a-y)) = fun y =>
      coefficient d * (‖y‖ ^ (2-(d:ℝ)) * (-Laplacian.laplacian φ (a-y))) := by
    funext y
    simp [F,pole,sub_sub_cancel_left,mul_assoc]
  rw [he,integral_const_mul]
  exact fundamental_pairing hd hφ hc a

theorem laplacian_translate (f : X → ℝ) (a y : X) :
    Laplacian.laplacian (fun z => f (a+z)) y = Laplacian.laplacian f (a+y) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left]

theorem pole_harmonic {a y : X} (hya : y ≠ a) : HarmonicAt (pole a) y := by
  let f : X → ℝ := newtonianKernel d
  have hf (z : X) (hz : z ≠ 0) : HarmonicAt f z := by
    simpa only [f,finrank_euclideanSpace_fin] using (harmonicAt_newtonianKernel hz)
  have hzero : -a+y ≠ 0 := by simpa [neg_add_eq_sub,sub_eq_zero] using hya
  have htr : HarmonicAt (fun z => f (-a+z)) y := by
    refine ⟨((hf _ hzero).1.comp y (contDiffAt_const.add contDiffAt_id)),?_⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hya] with z hz
    rw [laplacian_translate]
    exact (hf _ (by simpa [neg_add_eq_sub,sub_eq_zero] using hz)).2.self_of_nhds
  convert htr.const_smul (c := coefficient d) using 1
  funext z
  simp [pole,f,newtonianKernel_eq_norm_rpow,neg_add_eq_sub]

end PDELib.Elliptic.NewtonPotential
