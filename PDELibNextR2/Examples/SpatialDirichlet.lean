module

public import PDELib.Examples.SmallParameterDomain
public import PDELibNextR2.Examples.SpatialPicard
public import PDELibNextR2.FunctionSpaces.Caratheodory

/-! # Small-parameter Dirichlet equations with spatially varying reaction

For every bounded Euclidean open set in dimension at least two, this constructs
the unique weak H¹₀ solution of −Δu = ε f(x,u). The first signed derivative is
the Dirichlet solution of −Δw = f(x,0). -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped NNReal
open PDELib.FunctionSpaces PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
open PDELib.Examples.SmallParameterDomain
namespace PDELib.Examples.SpatialDirichlet

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private theorem composed_branch (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] X) (V : X →L[ℝ] Y) (N : Y → Y) {L : ℝ≥0} (hN : LipschitzWith L N)
    (S : X → Y → Prop) (hP : ∀ f u, S u f ↔ u = P f) :
    let K := operatorBound Y X P * (L * operatorBound X Y V)
    ∃ u : ℝ → X, u 0 = 0 ∧ HasDerivAt u (P (N 0)) 0 ∧ ∀ ε : ℝ, ‖ε‖₊ * K < 1 →
      S (u ε) (ε • N (V (u ε))) ∧ (∀ v, S v (ε • N (V v)) → v = u ε) ∧
      ∀ n : ℕ, dist ((fun w => ε • P (N (V w)))^[n] 0) (u ε) ≤
        (|ε| * (K : ℝ)) ^ n * (|ε| * ‖P (N 0)‖) / (1 - |ε| * (K : ℝ)) := by
  intro K
  let R (w : X) := P (N (V w))
  have hR : LipschitzWith K R := P.lipschitzWith.comp (hN.comp V.lipschitzWith)
  obtain ⟨u,h0,hd,hu⟩ := SpatialPicard.exists_branch R hR
  refine ⟨u,h0,by simpa [R] using hd,fun ε hs => ?_⟩
  obtain ⟨he,huniq,hiter⟩ := hu ε hs
  refine ⟨(hP _ _).mpr (by simpa [R] using he),fun v hv => ?_,?_⟩
  · exact huniq v (by simpa [R] using (hP _ _).mp hv)
  · simpa [R] using hiter

/-- A signed differentiable branch, full weak-solution uniqueness and
geometric error for every Picard approximation. No boundary regularity
is assumed. The derivative uses the original reaction's value at zero. -/
theorem exists_unique_expansion (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (L : ℝ≥0) (F : Caratheodory (volume.restrict Ω) L),
      let K := operatorBound (DomainL2 Ω) (H10 h) P * (L * operatorBound (H10 h) (DomainL2 Ω) (H10.toL2 h))
      ∃ u : ℝ → H10 h, u 0 = 0 ∧ HasDerivAt u (P (F.atZero.toLp _)) 0 ∧
        ∀ ε : ℝ, ‖ε‖₊ * K < 1 →
          Solves h (u ε) (ε • F.onL2 (H10.toL2 h (u ε))) ∧
          (∀ v, Solves h v (ε • F.onL2 (H10.toL2 h v)) → v = u ε) ∧
          ∀ n : ℕ, dist ((fun w => ε • P (F.onL2 (H10.toL2 h w)))^[n] 0) (u ε) ≤
            (|ε| * (K : ℝ)) ^ n * (|ε| * ‖P (F.atZero.toLp _)‖) / (1 - |ε| * (K : ℝ)) := by
  obtain ⟨P,hP⟩ := inverse h hb hd
  refine ⟨P,hP,fun L F => ?_⟩
  have hb' := @composed_branch (H10 h) (DomainL2 Ω) inferInstance inferInstance (H10.completeSpace h)
    inferInstance inferInstance P (H10.toL2 h) F.onL2 L F.lipschitz_onL2 (Solves h) hP
  simpa only [F.onL2_zero] using hb'

end PDELib.Examples.SpatialDirichlet
