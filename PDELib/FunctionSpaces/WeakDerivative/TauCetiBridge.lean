module

public import PDELib.External.TauCeti.WeakLineDeriv
public import PDELib.FunctionSpaces.WeakDerivative.Identity

/-! Equivalence of the bundled directional tests used by Tau Ceti and the
coordinate tests used by PDELib on an open subset of Euclidean space.
Original PDELib bridge, covered by the repository's root LICENSE. -/

public section
open MeasureTheory TopologicalSpace Set
open scoped Distributions

namespace PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {i : Fin d} {g g₁ g₂ f : (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- Smooth compactly supported tests and their directional derivatives vanish off
the open set, so both formulations of the integral identity agree. -/
private theorem test_identity_iff (U : Opens (EuclideanSpace ℝ (Fin d))) (φ : 𝓓(U, ℝ)) :
    (∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), f x * (fderiv ℝ (φ : (EuclideanSpace ℝ (Fin d)) → ℝ) x) (EuclideanSpace.single i 1) =
      -∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), g x * φ x) ↔
    (∫ x, lineDeriv ℝ (φ : (EuclideanSpace ℝ (Fin d)) → ℝ) x (EuclideanSpace.single i 1) • f x =
      -∫ x, φ x • g x) := by
  have hD := (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))
    (f := (φ : (EuclideanSpace ℝ (Fin d)) → ℝ))).trans φ.tsupport_subset
  have hd (x : (EuclideanSpace ℝ (Fin d))) : lineDeriv ℝ (φ : (EuclideanSpace ℝ (Fin d)) → ℝ) x (EuclideanSpace.single i 1) =
      (fderiv ℝ (φ : (EuclideanSpace ℝ (Fin d)) → ℝ) x) (EuclideanSpace.single i 1) :=
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [hd, smul_eq_mul]
    simp only [mul_comm]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), mul_zero]
  · intro x hx
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (f := fun y : (EuclideanSpace ℝ (Fin d)) => (fderiv ℝ (φ : (EuclideanSpace ℝ (Fin d)) → ℝ) y) (EuclideanSpace.single i 1))
      (fun h => hx (hD h)))

/-- With integrability required only inside the domain, the coordinate identity is
equivalent to Tau Ceti's weak derivative in the corresponding basis direction. -/
theorem tauCeti_weakLineDeriv_iff (hΩ : IsOpen Ω) :
    PDELib.External.TauCeti.HasWeakLineDerivOn volume (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin d)))
        f g (EuclideanSpace.single i 1) ↔
      LocallyIntegrableOn f Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
        WeakPartialIdentity i g f Ω := by
  rw [PDELib.External.TauCeti.hasWeakLineDerivOn_iff_testFunction]
  constructor
  · rintro ⟨_, hf, hg, h⟩
    refine ⟨hf, hg, ?_⟩
    intro φ hφ hc hs
    let ψ : 𝓓((⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := ⟨φ, hφ, hc, hs⟩
    exact (test_identity_iff (i := i) (f := f) (g := g) ⟨Ω, hΩ⟩ ψ).mpr (h ψ)
  · rintro ⟨hf, hg, h⟩
    refine ⟨inferInstance, hf, hg, fun φ => ?_⟩
    exact (test_identity_iff (i := i) (f := f) (g := g) ⟨Ω, hΩ⟩ φ).mp
      (h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset)

/-- Coordinate witnesses inherit almost-everywhere uniqueness from Tau Ceti. -/
theorem ae_eq_of_tauCeti_weakPartials (hΩ : IsOpen Ω)
    (h₁ : WeakPartialIdentity i g₁ f Ω) (h₂ : WeakPartialIdentity i g₂ f Ω)
    (hf : LocallyIntegrableOn f Ω volume) (hg₁ : LocallyIntegrableOn g₁ Ω volume)
    (hg₂ : LocallyIntegrableOn g₂ Ω volume) : g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have h₁' := (tauCeti_weakLineDeriv_iff hΩ).mpr ⟨hf, hg₁, h₁⟩
  have h₂' := (tauCeti_weakLineDeriv_iff hΩ).mpr ⟨hf, hg₂, h₂⟩
  exact h₁'.ae_eq h₂'

end PDELib.FunctionSpaces.WeakDerivative
