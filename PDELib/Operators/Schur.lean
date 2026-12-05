module

/-
Extracted for PDELib from MultiPeak/LEMultipeaks/SchurAlgebra.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Tactic

@[expose] public section

/-! Algebra on specified vector spaces, applicable once the PDE operator
domains and invertibility have been established separately. No spectral
or Fredholm theorem is assumed or asserted here. -/
namespace PDELib.Operators.Schur

section BlockElimination
variable {E F U V : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V]

/-- Exact two-block elimination. The operator domains E,F and the codomains
U,V may be different, as for H²-domain operators taking values in L². -/
theorem schur_equations_iff
    (C : E →ₗ[ℝ] U) (R : E →ₗ[ℝ] V) (Rt : F →ₗ[ℝ] U)
    (D : F ≃ₗ[ℝ] V) (x : E) (y : F) (f : U) (g : V) :
    (C x + Rt y = f ∧ R x + D y = g) ↔
    (C x - Rt (D.symm (R x)) = f - Rt (D.symm g) ∧
      y = D.symm (g - R x)) := by
  have hy : R x + D y = g ↔ y = D.symm (g - R x) := by
    constructor
    · intro h
      apply D.injective
      simp only [LinearEquiv.apply_symm_apply]
      exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)
    · intro h
      rw [h, LinearEquiv.apply_symm_apply]
      abel
  rw [hy]
  constructor
  · rintro ⟨h, rfl⟩
    constructor
    · simp only [map_sub] at h
      apply eq_sub_iff_add_eq.mpr
      calc
        C x - Rt (D.symm (R x)) + Rt (D.symm g) =
            C x + (Rt (D.symm g) - Rt (D.symm (R x))) := by abel
        _ = f := h
    · rfl
  · rintro ⟨h, rfl⟩
    constructor
    · simp only [map_sub]
      calc
        C x + (Rt (D.symm g) - Rt (D.symm (R x))) =
            C x - Rt (D.symm (R x)) + Rt (D.symm g) := by abel
        _ = f := eq_sub_iff_add_eq.mp h
    · rfl

theorem schur_kernel_iff
    (C : E →ₗ[ℝ] U) (R : E →ₗ[ℝ] V) (Rt : F →ₗ[ℝ] U)
    (D : F ≃ₗ[ℝ] V) (x : E) (y : F) :
    (C x + Rt y = 0 ∧ R x + D y = 0) ↔
    (C x - Rt (D.symm (R x)) = 0 ∧ y = -D.symm (R x)) := by
  simpa using schur_equations_iff C R Rt D x y 0 0
end BlockElimination

section QuadraticForm
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Completion of the negative square; B(z,·)=R(x,·) is the solved equation. -/
theorem negative_block_complete_square
    (C B R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (x y z : E)
    (hz : ∀ v, B z v = R x v) :
    C x x - 2 * R x y - B y y =
      (C x x + B z z) - B (y + z) (y + z) := by
  simp only [map_add, LinearMap.add_apply]
  rw [hB y z, hz y]
  ring

theorem negative_block_fibre_maximum
    (C B R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x)
    (hpos : ∀ v, 0 ≤ B v v) (x z : E)
    (hz : ∀ v, B z v = R x v) :
    (∀ y, C x x - 2 * R x y - B y y ≤ C x x + B z z) ∧
      C x x - 2 * R x (-z) - B (-z) (-z) = C x x + B z z := by
  constructor
  · intro y
    rw [negative_block_complete_square C B R hB x y z hz]
    exact sub_le_self _ (hpos _)
  · rw [negative_block_complete_square C B R hB x (-z) z hz]
    simp
end QuadraticForm

/-- The maximum over eliminated variables preserves pointwise decrease.
Existence of those maximizers is an explicit premise, not a PDE result. -/
theorem schur_maximum_antitone {Z : Type*} (Q : ℝ → Z → ℝ)
    (K : ℝ → ℝ) (z : ℝ → Z)
    (hmax : ∀ t w, Q t w ≤ K t)
    (hattain : ∀ t, Q t (z t) = K t)
    (hmono : ∀ w, Antitone (fun t => Q t w)) : Antitone K := by
  intro s t hst
  calc
    K t = Q t (z t) := (hattain t).symm
    _ ≤ Q s (z t) := hmono (z t) hst
    _ ≤ K s := hmax s (z t)

end PDELib.Operators.Schur
