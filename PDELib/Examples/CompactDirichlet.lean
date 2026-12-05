module

public import PDELib.FunctionSpaces.Sobolev.CompactOperator
public import PDELib.Operators.Fredholm

/-! A bounded map into the complete zero-boundary Sobolev space factors through
a compact L² map. The existing Fredholm interface then turns trivial kernel
into invertibility. The bounded map is supplied; this example does not assume
its compactness and does not claim to construct a PDE solution operator.
-/

@[expose] public noncomputable section
open PDELib.FunctionSpaces.Sobolev

namespace PDELib.Examples

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- A bounded regularizing map with values in H¹₀ becomes compact in L². -/
theorem compact_H10_factorization (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (G : DomainL2 Ω →L[ℝ] H10 hΩ) :
    IsCompactOperator ((H10.toL2 hΩ).comp G) :=
  (H10.isCompactOperator_toL2 hΩ hbounded).comp_clm G

/-- The Sobolev compact embedding supplies the compactness needed by Fredholm.
No small operator norm is required; the remaining hypothesis is trivial kernel. -/
theorem invertible_of_H10_factorization (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (G : DomainL2 Ω →L[ℝ] H10 hΩ)
    (hkernel : ∀ u, H10.toL2 hΩ (G u) = u → u = 0) :
    Function.Bijective (fun u => u - H10.toL2 hΩ (G u)) :=
  PDELib.Operators.Fredholm.compact_fixed_point_inverse ((H10.toL2 hΩ).comp G)
    (compact_H10_factorization hΩ hbounded G) hkernel

end PDELib.Examples
