module
public import PDELibNextR2.Elliptic.DistributionalInequalities

/-! # Distributional tests and energy tests for zero Dirichlet data -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
namespace PDELib.Elliptic.DistributionalInequalities
open PDELib.FunctionSpaces.Sobolev DirichletGradient
variable {d : ℕ}
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- No Lipschitz regularity of the state is needed in the graph Sobolev space. -/
theorem sobolev_pairing (u : H1 Ω) (φ : H1Test Ω) :
    negativeLaplacian (H1.toL2 u) φ = gradientPairing (fun i => H1.partialL2 i u) φ := by
  have hi (i : Fin d) : IntegrableOn (fun x => H1.toL2 u x * (partialTest (partialTest φ i) i).toFun x) Ω :=
    (Lp.memLp (H1.toL2 u)).integrable_mul (partialTest (partialTest φ i) i).memLp
  rw [integrate_test _ φ hi, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let ψ := partialTest φ i
  have h := u.weakPartialIdentity i ψ.toFun ψ.smooth ψ.compact ψ.support_subset
  exact neg_eq_iff_eq_neg.mpr h

theorem weak_pairing (hΩ : IsOpen Ω) (u : H10 hΩ) (φ : H1Test Ω) :
    inner ℝ (gradient hΩ u) (gradient hΩ (WeakComparison.test hΩ φ)) =
      negativeLaplacian (H10.toL2 hΩ u) φ := by
  rw [show H10.toL2 hΩ u = H1.toL2 u.val from rfl,sobolev_pairing,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.toH1_partialL2_ae hΩ i] with x hx
  change H1.partialL2 i (φ.toH1 hΩ) x * H1.partialL2 i u.val x = H1.partialL2 i u.val x * _
  rw [hx, mul_comm]
  rfl

theorem load_pairing (hΩ : IsOpen Ω) (f : DomainL2 Ω) (φ : H1Test Ω) :
    inner ℝ f (H10.toL2 hΩ (WeakComparison.test hΩ φ)) = ∫ x in Ω, f x * φ.toFun x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.toH1_toL2_ae hΩ] with x hx
  change H1.toL2 (φ.toH1 hΩ) x * f x = _
  rw [hx,mul_comm]

/-- Comparison using only the action of the distributions −Δu and −Δv
on nonnegative smooth tests, with arbitrary ordered L² loads. -/
theorem compare (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    {u v : H10 hΩ} {f g : DomainL2 Ω} (hfg : f ≤ g)
    (hu : ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
      negativeLaplacian (H10.toL2 hΩ u) φ ≤ ∫ x in Ω, f x * φ.toFun x)
    (hv : ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
      (∫ x in Ω, g x * φ.toFun x) ≤ negativeLaplacian (H10.toL2 hΩ v) φ) :
    H10.toL2 hΩ u ≤ H10.toL2 hΩ v := by
  apply WeakComparison.compare hΩ hb hd hfg
  · intro φ hφ
    simpa only [weak_pairing,load_pairing] using hu φ hφ
  · intro φ hφ
    simpa only [weak_pairing,load_pairing] using hv φ hφ

end PDELib.Elliptic.DistributionalInequalities
