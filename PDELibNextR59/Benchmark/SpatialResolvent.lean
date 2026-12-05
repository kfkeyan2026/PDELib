import PDELib.Examples.SmallParameterDomain
import Mathlib.MeasureTheory.Function.Holder
import PDELib.Perturbation.RegularExpansion

/-!
# An energy-space power series for a spatially varying bounded potential

Original PDELib research code. This module uses the weak Dirichlet inverse of
PDELib, the finite Neumann expansion of PDELib, and the Mathlib Hölder product
on Lebesgue spaces. The geometric remainder concerns the actual weak PDE.
-/

open Set MeasureTheory
open scoped ENNReal
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
open PDELib.Perturbation.Expansion PDELib.Operators.Neumann
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PDELibNextR59.Benchmark.SpatialResolvent

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

abbrev Potential (Ω : Set (EuclideanSpace ℝ (Fin d))) := Lp ℝ ∞ (volume.restrict Ω)

/-- The bounded spatial potential acts by multiplication on source functions. -/
def multiply (a : Potential Ω) : DomainL2 Ω →L[ℝ] DomainL2 Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict Ω) ∞ 2 2 a

theorem multiply_ae (a : Potential Ω) (v : DomainL2 Ω) :
    ⇑(multiply a v) =ᵐ[volume.restrict Ω] fun x => a x * v x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder a v

section OperatorCalculation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The coefficient equations and the finite-order energy error for a weak response. -/
def HasExpansion (P : Y →L[ℝ] X) (B : X →L[ℝ] Y) (S : X → Y → Prop) (g : Y) : Prop :=
  let A := P.comp B
  let c (j : ℕ) := (A ^ j) (P g)
  S (c 0) g ∧ (∀ j, S (c (j+1)) (B (c j))) ∧
    ∀ ε : ℝ, ‖ε • A‖ < 1 →
      ∃ u : X, S u (ε • (g + B u)) ∧
        (∀ z, S z (ε • (g + B z)) → z = u) ∧
        ∀ n : ℕ, ‖u - ∑ j ∈ Finset.range n, ε^(j+1) • c j‖ ≤
          |ε|^(n+1) * ‖A‖^n * ‖P g‖ / (1 - ‖ε • A‖)

private theorem operator_expansion [CompleteSpace X] (P : Y →L[ℝ] X) (B : X →L[ℝ] Y)
    (S : X → Y → Prop) (hP : ∀ f u, S u f ↔ u = P f) (g : Y) :
    HasExpansion P B S g := by
  unfold HasExpansion
  intro A c
  refine ⟨(hP _ _).2 (by simp [c]), ?_, ?_⟩
  · intro j
    apply (hP _ _).2
    simp only [c, pow_succ' A]
    rfl
  · intro ε hε
    have reform (z : X) : S z (ε • (g + B z)) ↔ z - (ε • A) z = ε • P g := by
      rw [hP, sub_eq_iff_eq_add, map_smul, map_add, smul_add]
      rfl
    let u := oneSubInverse (ε • A) hε (ε • P g)
    refine ⟨u, (reform u).2 (oneSubInverse_equation _ _ _), ?_, ?_⟩
    · intro z hz
      exact oneSubInverse_unique _ _ _ z ((reform z).1 hz)
    · intro n
      have poly : partialSum A ε (ε • P g) n = ∑ j ∈ Finset.range n, ε^(j+1) • c j := by
        simp only [partialSum, c, map_smul, smul_smul, pow_succ]
      rw [← poly]
      have bound := error_le A ε (ε • P g) n hε
      rw [norm_smul, Real.norm_eq_abs] at bound
      exact bound.trans_eq (by rw [pow_succ]; ring)

end OperatorCalculation

/-- For a spatial L∞ potential, all coefficients solve Poisson equations against every
zero-trace energy test. The truncation after degree n has energy error of order |ε|^(n+1). -/
theorem weak_expansion (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (a : Potential Ω) (g : DomainL2 Ω),
        HasExpansion P ((multiply a).comp (H10.toL2 h)) (Solves h) g := by
  obtain ⟨P, hP⟩ := PDELib.Examples.SmallParameterDomain.inverse h hb hd
  exact ⟨P, hP, fun a g => @operator_expansion (H10 h) (DomainL2 Ω)
    inferInstance inferInstance inferInstance inferInstance (H10.completeSpace h) P
    ((multiply a).comp (H10.toL2 h)) (Solves h) hP g⟩

end PDELibNextR59.Benchmark.SpatialResolvent
