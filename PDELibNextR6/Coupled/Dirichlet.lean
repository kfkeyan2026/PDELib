import PDELibNextR6.Coupled.SchurInverse
import PDELib.Elliptic.SemilinearBarriers
import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Coefficient

/-! # Two-component, strongly indefinite Dirichlet equation

The spatial operator is the distributional Dirichlet Laplacian on the existing
H¹₀ space, not a finite matrix. Bounded real multiplication is taken from the
Apache-2.0 OpenAI/math adaptation already present in PDELib. The Schur algebra
and Dirichlet gradient equivalence are reused. New proofs: private PDELib R6.
This does not establish the nondegeneracy of a concentrated nonlinear system.
-/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace PDELibNextR6.Coupled.Dirichlet
open PDELib.FunctionSpaces.Sobolev DirichletGradient
open PDELib.External.OpenAI.Analysis.PDE.Weak

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The bounded embedding of the energy Hilbert space into actual scalar L². -/
def inclusion (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    Energy hΩ →L[ℝ] DomainL2 Ω :=
  (H10.toL2 hΩ).comp (equiv hΩ hb hd).symm.toContinuousLinearMap

/-- Distributional `-Δu + M v = f`, `M u + Δv = g`, with zero traces. -/
def WeakSystem (hΩ : IsOpen Ω) (M : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f g : DomainL2 Ω) (u v : H10 hΩ) : Prop :=
  (∀ w : H10 hΩ, inner ℝ (gradient hΩ u) (gradient hΩ w) +
      inner ℝ (M (H10.toL2 hΩ v)) (H10.toL2 hΩ w) = inner ℝ f (H10.toL2 hΩ w)) ∧
  (∀ w : H10 hΩ, inner ℝ (M (H10.toL2 hΩ u)) (H10.toL2 hΩ w) -
      inner ℝ (gradient hΩ v) (gradient hΩ w) = inner ℝ g (H10.toL2 hΩ w))

/-- The inverse estimate depends on the domain embedding, but not on the
size of the symmetric bounded coupling. No invertibility premise occurs. -/
theorem exists_unique_uniform (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (M : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (hM : ∀ x y, inner ℝ (M x) y = inner ℝ x (M y)) (f g : DomainL2 Ω) :
    ∃ u v : H10 hΩ, WeakSystem hΩ M f g u v ∧
      (∀ u' v', WeakSystem hΩ M f g u' v' → u'=u ∧ v'=v) ∧
      ‖gradient hΩ u‖ + ‖gradient hΩ v‖ ≤
        2 * ‖inclusion hΩ hb hd‖ * (‖f‖ + ‖g‖) := by
  let : CompleteSpace (Energy hΩ) := complete hΩ hb hd
  let e := equiv hΩ hb hd
  let j := inclusion hΩ hb hd
  have je (w : H10 hΩ) : j (e w) = H10.toL2 hΩ w := by
    simp [j,inclusion,e]
  have js (w : Energy hΩ) : j w = H10.toL2 hΩ (e.symm w) := rfl
  have eg (u v : H10 hΩ) : inner ℝ (e u) (e v) =
      inner ℝ (gradient hΩ u) (gradient hΩ v) := rfl
  have bridge (u v : H10 hΩ) : WeakSystem hΩ M f g u v ↔
      Coupled.EmbeddedSystem j M f g (e u) (e v) := by
    constructor
    · rintro ⟨hu,hv⟩
      constructor
      · intro w
        have h := hu (e.symm w)
        change inner ℝ (e u) (e (e.symm w)) + inner ℝ (M (H10.toL2 hΩ v))
          (H10.toL2 hΩ (e.symm w)) = inner ℝ f (H10.toL2 hΩ (e.symm w)) at h
        rw [e.apply_symm_apply] at h
        simpa only [je,js] using h
      · intro w
        have h := hv (e.symm w)
        change inner ℝ (M (H10.toL2 hΩ u)) (H10.toL2 hΩ (e.symm w)) -
          inner ℝ (e v) (e (e.symm w)) = inner ℝ g (H10.toL2 hΩ (e.symm w)) at h
        rw [e.apply_symm_apply] at h
        simpa only [je,js] using h
    · rintro ⟨hu,hv⟩
      constructor
      · intro w
        simpa only [je,eg] using hu (e w)
      · intro w
        simpa only [je,eg] using hv (e w)
  obtain ⟨U,V,hs,hu,hbnd⟩ := Coupled.embedded_exists_unique j M hM f g
  refine ⟨e.symm U,e.symm V,(bridge _ _).mpr ?_,?_,?_⟩
  · simpa only [e.apply_symm_apply] using hs
  · intro u' v' huv
    obtain ⟨hu',hv'⟩ := hu (e u') (e v') ((bridge u' v').mp huv)
    exact ⟨e.injective (by simpa using hu'),e.injective (by simpa using hv')⟩
  · have hn (x : Energy hΩ) : ‖gradient hΩ (e.symm x)‖ = ‖x‖ := by
      change ‖e (e.symm x)‖ = ‖x‖
      rw [e.apply_symm_apply]
    simpa only [hn] using hbnd

/-- In particular, the coupling may be an arbitrary continuous bounded
spatially varying real coefficient. -/
theorem exists_coefficient (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous c)
    {B : ℝ} (hB : ∀ x, |c x| ≤ B) (f g : DomainL2 Ω) :
    ∃ u v : H10 hΩ, WeakSystem hΩ (cutoffL2 c hc hB) f g u v ∧
      (∀ u' v', WeakSystem hΩ (cutoffL2 c hc hB) f g u' v' → u'=u ∧ v'=v) ∧
      ‖gradient hΩ u‖ + ‖gradient hΩ v‖ ≤
        2 * ‖inclusion hΩ hb hd‖ * (‖f‖ + ‖g‖) :=
  exists_unique_uniform hΩ hb hd _ (fun x y => (inner_cutoffL2 c hc hB x y).symm) f g

end PDELibNextR6.Coupled.Dirichlet
