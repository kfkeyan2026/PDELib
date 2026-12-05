import PDELibNextR33.Bubble.WholePlaneModes
import PDELibNextR33.Bubble.WholePlaneReconstruction
import PDELibNextR33.Bubble.JacobiFourier

/-!
# Complete bounded continuous weak kernel of the planar Liouville bubble

Original private PDELib R33 proof by OpenAI Codex (contributor whole_plane_r33), 2026.
Starting with the genuine whole-plane weak Cartesian PDE and a physical uniform
bound, we derive every angular ODE, classify the entire logarithmic channels,
compute the genuine three Jacobi coefficients, and use Fourier completeness to
recover the field at every point including the center. No modal equation,
projection identity, classical regularity, boundary trace, or claimed kernel
classification is assumed. This is the entire-plane limiting operator; no
concentrating-domain compactness or uniform complement inverse is asserted.
Inherited PDELib, DifferentialGeometry and Mathlib authors are acknowledged.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR33.WholePlaneKernel
open PDELibNextR28.BubbleMomentModes (jacobi jacobi_continuous)
open PDELibNextR19.ClassicalFourier (coefficient)
open PDELibBubble.Jacobi (z)
open PDELibNextR7.TranslationGreen (w)

/-- Actual coefficient of the complete three-mode physical combination. -/
theorem coefficient_combination {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) (b : Bool) (n : ℕ) (t : ℝ) :
    coefficient δ ξ (fun x => ∑ i : Fin 3,a i*jacobi δ ξ i x) b n t=
      a 0*(if b=true ∧ n=0 then 2*z t else 0)+
      a 1*(if true=b ∧ n=1 then w t else 0)+
      a 2*(if false=b ∧ n=1 then w t else 0) := by
  rw [WholePlaneReconstruction.coefficient_sum δ ξ a (jacobi δ ξ)
    (jacobi_continuous hδ ξ)]
  have E₁ := JacobiFourier.coefficient_translation true hδ ξ b n t
  have E₂ := JacobiFourier.coefficient_translation false hδ ξ b n t
  simp only [ite_true,Bool.false_eq_true,ite_false] at E₁ E₂
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change a 0*coefficient δ ξ (jacobi δ ξ 0) b n t+
    (a 1*coefficient δ ξ (jacobi δ ξ 1) b n t+
      a 2*coefficient δ ξ (jacobi δ ξ 2) b n t)=_
  rw [JacobiFourier.coefficient_scale hδ ξ b n t,E₁,E₂]
  ring

/-- Every globally bounded continuous weak whole-plane Liouville kernel is an
actual linear combination of precisely the scale and two translation modes.
The coefficients are independent of the point and logarithmic radius. -/
theorem kernel_span {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x|≤M) (hw : WholePlaneWeak.Equation δ ξ u) :
    ∃ a : Fin 3 → ℝ, ∀ x, u x=∑ i,a i*jacobi δ ξ i x := by
  obtain ⟨A₀,H₀⟩ := WholePlaneModes.scale_span hδ ξ hu hb hw
  obtain ⟨A₁,H₁⟩ := WholePlaneModes.translation_span hδ ξ hu hb hw true
  obtain ⟨A₂,H₂⟩ := WholePlaneModes.translation_span hδ ξ hu hb hw false
  let a : Fin 3 → ℝ := ![A₀/2,A₁,A₂]
  have CV : Continuous (fun x => ∑ i,a i*jacobi δ ξ i x) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (jacobi_continuous hδ ξ i)
  have E : u=(fun x => ∑ i,a i*jacobi δ ξ i x) := by
    apply WholePlaneReconstruction.ext hδ ξ hu CV
    intro b n t
    rw [coefficient_combination hδ ξ a]
    by_cases hn₀ : n=0
    · subst n
      cases b
      · simp [WholePlaneModes.sine_zero]
      · rw [H₀]
        simp [a]; ring
    by_cases hn₁ : n=1
    · subst n
      cases b
      · simpa [a] using H₂ t
      · simpa [a] using H₁ t
    have hn₂ : 2≤n := by omega
    rw [WholePlaneModes.high_zero hδ ξ hu hb hw b hn₂ t]
    simp only [hn₀,hn₁,and_false,ite_false,mul_zero,add_zero]
  exact ⟨a,fun x => congrFun E x⟩

end PDELibNextR33.WholePlaneKernel
