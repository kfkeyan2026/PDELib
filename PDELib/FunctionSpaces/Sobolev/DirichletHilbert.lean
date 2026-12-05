module

public import PDELib.FunctionSpaces.Sobolev.DirichletGradient

/-! # Three-dimensional Dirichlet energy
Short three-dimensional forms of the dimension-parametrized energy equivalence.
三维情形的简记，与一般维数共用同一组梯度与能量恒等式。 -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace PDELib.FunctionSpaces.Sobolev.DirichletHilbert

abbrev Point := EuclideanSpace ℝ (Fin 3)
variable {Ω : Set Point}

abbrev gradient (hΩ : IsOpen Ω) := DirichletGradient.gradient hΩ
abbrev Energy (hΩ : IsOpen Ω) := DirichletGradient.Energy hΩ

/-- Identify the Sobolev graph norm space with the pure-gradient Hilbert space. -/
abbrev equiv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) : H10 hΩ ≃L[ℝ] Energy hΩ :=
  DirichletGradient.equiv hΩ hb (by norm_num)

/-- Completeness for the Dirichlet norm. -/
theorem complete (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) : CompleteSpace (Energy hΩ) :=
  DirichletGradient.complete hΩ hb (by norm_num)

/-- The Hilbert pairing is the sum of the weak-partial-derivative integrals. -/
theorem dirichlet_form (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u v : H10 hΩ) :
    inner ℝ (equiv hΩ hb u) (equiv hΩ hb v) =
      ∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x :=
  DirichletGradient.dirichlet_form hΩ hb (by norm_num) u v

end PDELib.FunctionSpaces.Sobolev.DirichletHilbert
