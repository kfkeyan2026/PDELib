module

public import PDELib.Variational.DualEquation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Energy minimization and the weak Euler–Lagrange equation on a real energy space. -/
@[expose] public section
noncomputable section
namespace PDELib.Variational.FirstVariation
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def energy (a : V →L[ℝ] V →L[ℝ] ℝ) (P : V → ℝ) (u : V) : ℝ :=
  (2:ℝ)⁻¹ * a u u - P u

theorem derivative (a : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ x y, a x y = a y x)
    {P : V → ℝ} {u : V} {f : StrongDual ℝ V} (hP : HasFDerivAt P f u) :
    HasFDerivAt (energy a P) (a u - f) u := by
  have hh := (a.hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)
  have he := hh.const_mul (2:ℝ)⁻¹
  have heq : (2:ℝ)⁻¹ • ((a u).comp (ContinuousLinearMap.id ℝ V) + a.flip u) = a u := by
    ext v
    change (2:ℝ)⁻¹ * (a u v + a v u) = a u v
    rw [hs v u]
    ring
  exact (he.congr_fderiv heq).sub hP

/-- A local energy minimizer solves the weak equation for every test vector. -/
theorem equation_of_localMin (a : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ x y, a x y = a y x)
    {P : V → ℝ} {u : V} {f : StrongDual ℝ V} (hP : HasFDerivAt P f u)
    (hmin : IsLocalMin (energy a P) u) (v : V) : a u v = f v := by
  have eq : a u - f = 0 := (derivative a hs hP).fderiv.symm.trans hmin.fderiv_eq_zero
  exact congrArg (fun g : StrongDual ℝ V => g v) (sub_eq_zero.mp eq)

/-- For a symmetric form the energy gap at a weak solution is exactly quadratic. -/
theorem gap (a : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ x y, a x y = a y x)
    (f : StrongDual ℝ V) {u : V} (hu : ∀ v, a u v = f v) (v : V) :
    energy a f v - energy a f u = a (v-u) (v-u) / 2 := by
  simp only [energy, map_sub, sub_apply, hs v u, hu]
  ring

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coercivity gives the unique global minimizer and a quantitative energy gap. -/
theorem exists_minimizer (a : H →L[ℝ] H →L[ℝ] ℝ) (hs : ∀ x y, a x y = a y x)
    {c : ℝ} (hc : 0 < c) (hb : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (f : StrongDual ℝ H) :
    ∃ u : H, (∀ v, a u v = f v) ∧
      (∀ v, c * ‖v-u‖ ^ 2 / 2 ≤ energy a f v - energy a f u) ∧
      (∀ v, energy a f v ≤ energy a f u → v = u) := by
  let ha : IsCoercive a := ⟨c,hc,hb⟩
  let u := DualEquation.solve ha f
  have he := DualEquation.solves ha f
  have hh (v : H) : c * ‖v-u‖ ^ 2 / 2 ≤ energy a f v - energy a f u := by
    rw [gap a hs f he]
    linarith [hb (v-u)]
  refine ⟨u,he,hh,fun v hv => ?_⟩
  by_contra hn
  have hp : 0 < c * ‖v-u‖ ^ 2 / 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    positivity
  linarith [hh v]
end Hilbert
end PDELib.Variational.FirstVariation
