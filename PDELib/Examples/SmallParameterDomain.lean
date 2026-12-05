module

public import PDELib.Elliptic.SemilinearBarriers
public import PDELib.FunctionSpaces.Sobolev.PlanarEnergy
public import PDELib.Perturbation.PicardExpansion

/-! # Semilinear Dirichlet perturbations on bounded Euclidean open sets

在任意有界开集、维数至少二、L² 源项及全局 Lipschitz 反应下，给出零迹
弱解的唯一性、首项和每一阶 Picard 逼近的显式能量空间误差。 -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped NNReal InnerProductSpace
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
namespace PDELib.Examples.SmallParameterDomain
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- A bounded Dirichlet solution operator, including uniqueness against all energy tests. -/
theorem inverse (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, ∀ f u, Solves h u f ↔ u = P f := by
  have he : ∃ e : H10 h ≃L[ℝ] DirichletGradient.Energy h,
      CompleteSpace (DirichletGradient.Energy h) ∧ ∀ u v,
        inner ℝ (e u) (e v) = inner ℝ (DirichletGradient.gradient h u) (DirichletGradient.gradient h v) := by
    rcases eq_or_lt_of_le hd with h2 | h3
    · subst d
      exact ⟨DirichletGradient.planarEquiv h hb, DirichletGradient.planarComplete h hb, fun _ _ => rfl⟩
    · have hd' : 2 < (d : ℝ) := by exact_mod_cast h3
      exact ⟨DirichletGradient.equiv h hb hd', DirichletGradient.complete h hb hd', fun _ _ => rfl⟩
  obtain ⟨e,hc,form⟩ := he
  let := hc
  let j := (H10.toL2 h).comp e.symm.toContinuousLinearMap
  let P := e.symm.toContinuousLinearMap.comp j.adjoint
  have pairing (f : DomainL2 Ω) (v : H10 h) :
      inner ℝ (e (P f)) (e v) = inner ℝ f (H10.toL2 h v) := by
    change inner ℝ (e (e.symm (j.adjoint f))) (e v) = _
    rw [e.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
    simp [j]
  refine ⟨P,fun f u => ⟨fun sol => ?_,fun eq v => ?_⟩⟩
  · apply e.injective
    apply ext_inner_right ℝ
    intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    exact ((form u v).trans (sol v)).trans (pairing f v).symm
  · rw [eq, ← form]
    exact pairing f v

/-- The operator norm, with the two underlying spaces fixed before the map. -/
def operatorBound (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : ℝ≥0 := ‖T‖₊

private theorem operatorBound_lipschitz (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    LipschitzWith (operatorBound X Y T) T := T.lipschitzWith

private theorem expansion (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] X) (V : X →L[ℝ] Y) (S : X → Y → Prop)
    (hP : ∀ f u, S u f ↔ u = P f) (g : Y) (N : Y → Y) (L : ℝ≥0)
    (hN : LipschitzWith L N) (hzero : N 0 = 0) (ε : ℝ) :
    let K := operatorBound Y X P * (L * operatorBound X Y V)
    let T := fun u => ε • P (g + N (V u))
    ‖ε‖₊ * K < 1 → ∃ u : X, S u (ε • (g + N (V u))) ∧
      (∀ v, S v (ε • (g + N (V v))) → v = u) ∧ T 0 = ε • P g ∧
      ∀ n : ℕ, dist (T^[n] 0) u ≤
        (|ε| * (K : ℝ)) ^ n * (|ε| * ‖P g‖) / (1 - |ε| * (K : ℝ)) := by
  intro K T hs
  let R := fun u : X => P (g + N (V u))
  have hNV := hN.comp (operatorBound_lipschitz X Y V)
  have hg : LipschitzWith (L * operatorBound X Y V) (fun u => g + N (V u)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_add_left,Function.comp_apply] using hNV.dist_le_mul x y
  have hR : LipschitzWith K R := (operatorBound_lipschitz Y X P).comp hg
  obtain ⟨u,hu,uniq,bound⟩ := PDELib.Perturbation.Expansion.nonlinear_picard R 0 hR ε hs
  refine ⟨u,(hP _ _).mpr (by simpa [R] using hu),?_,?_,?_⟩
  · intro v hv
    exact uniq v (by simpa [R] using (hP _ _).mp hv)
  · simp [T,hzero]
  · intro n
    simpa [R,T,hzero] using bound n

/-- All Picard approximations of −Δu = ε(g+β(u)). The iterates start at zero,
so the first approximation is exactly ε P g and the n-th error is O(|ε|^(n+1)).
The smallness condition uses the actual domain-dependent operator norms. -/
theorem exists_unique_expansion (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (g : DomainL2 Ω) (β : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L β) (h0 : β 0 = 0)
        (ε : ℝ), let K := operatorBound (DomainL2 Ω) (H10 h) P * (L * operatorBound (H10 h) (DomainL2 Ω) (H10.toL2 h))
        let T := fun u : H10 h => ε • P (g + hL.compLp h0 (H10.toL2 h u))
        ‖ε‖₊ * K < 1 → ∃ u : H10 h,
          Solves h u (ε • (g + hL.compLp h0 (H10.toL2 h u))) ∧
          (∀ v, Solves h v (ε • (g + hL.compLp h0 (H10.toL2 h v))) → v = u) ∧
          T 0 = ε • P g ∧ ∀ n : ℕ, dist (T^[n] 0) u ≤
          (|ε| * (K : ℝ)) ^ n * (|ε| * ‖P g‖) / (1 - |ε| * (K : ℝ)) := by
  obtain ⟨P,hP⟩ := inverse h hb hd
  refine ⟨P,hP,?_⟩
  intro g β L hL h0 ε
  exact @expansion (H10 h) (DomainL2 Ω) inferInstance inferInstance (H10.completeSpace h)
    inferInstance inferInstance P (H10.toL2 h) (Solves h) hP g (hL.compLp h0) L
    (hL.lipschitzWith_compLp h0) (hL.compLp_zero h0) ε

end PDELib.Examples.SmallParameterDomain
