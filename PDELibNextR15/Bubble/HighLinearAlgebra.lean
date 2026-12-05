import PDELibNextR14.Bubble.ScaleLinearAlgebra
import PDELibNextR14.Bubble.PhysicalWeakGeometry

/-!
# Actual high-channel superposition on the used half-line

Original private PDELib R15 proofs by OpenAI Codex, 2026. Reuses the R10
improper Green formula and R14 source-local integral superposition. No linearity
of a chosen ambient Tietze extension is assumed. Inherited authorship and the
commissioning researcher's private-use scope are preserved.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.HighLinearAlgebra
open PDELibBubble.Jacobi (prim)
open PDELibNextR6.AngularGreen (q W)
open PDELibNextR10.HighHalfLine
open PDELibNextR14.ScaleLinearAlgebra

private theorem tail_superposition {T t a b : ℝ} (ht : t≤T) {f g h w : ℝ → ℝ}
    (he : ∀s≤T, f s=a*g s+b*h s) (hg : Continuous g) (hh : Continuous h)
    (hw : Continuous w) :
    prim t (w*f) T=a*prim t (w*g) T+b*prim t (w*h) T := by
  have E := prim_superposition ht he hg hh hw
  unfold prim at E ⊢
  simp_rw [intervalIntegral.integral_symm t T] at E
  linarith

/-- The genuinely improper source formula uses only values on Iic T. -/
theorem source_superposition {T t n a b : ℝ} (ht : t≤T) {f g h : ℝ → ℝ}
    (he : ∀s≤T, f s=a*g s+b*h s) (hg : Continuous g) (hh : Continuous h)
    (ig : IntegrableOn (q n*g) (Iic T)) (ih : IntegrableOn (q n*h) (Iic T)) :
    source T n f t=a*source T n g t+b*source T n h t := by
  have P := prim_superposition ht he hg hh (q_continuous n)
  have Q := tail_superposition ht he hg hh (q_continuous (-n))
  have I := total_superposition he ig ih
  unfold source PDELibNextR6.AngularGreen.source
  change PDELibNextR8.TranslationHalfLine.total T (q n*f)=
    a*PDELibNextR8.TranslationHalfLine.total T (q n*g)+
      b*PDELibNextR8.TranslationHalfLine.total T (q n*h) at I
  rw [P,Q,I]
  ring

/-- Actual high-channel inverse superposition, with no global extension premise. -/
theorem inverse_superposition {T t n a b : ℝ} (ht : t≤T) {f g h : ℝ → ℝ}
    (he : ∀s≤T, f s=a*g s+b*h s) (hg : Continuous g) (hh : Continuous h)
    (ig : IntegrableOn (q n*g) (Iic T)) (ih : IntegrableOn (q n*h) (Iic T)) :
    inverse T n f t=a*inverse T n g t+b*inverse T n h t := by
  unfold inverse
  rw [source_superposition ht he hg hh ig ih,
    source_superposition le_rfl he hg hh ig ih]
  ring

end PDELibNextR15.HighLinearAlgebra
