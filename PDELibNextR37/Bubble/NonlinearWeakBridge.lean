import PDELibNextR24.Bubble.GelfandWeakEquation
import PDELibNextR36.Bubble.DomainJacobiBridge

/-!
# Actual full-domain nonlinear weak equation from the physical Jacobi correction

Original private PDELib R37 proofs by OpenAI Codex /root.
The signed Taylor source is combined with the actual weak potential-change
identity and compact-test nonlinear identity. No nonlinear PDE or target
estimate is substituted for the derived conclusion. Inherited PDELib, Mathlib
and DifferentialGeometry authors/licenses retained. Personal research only.
-/
noncomputable section
open Set
namespace PDELibNextR37.NonlinearWeakBridge
open PDELibNextR7.Nonlinear.Exponential (remainder)

/-- The physical source for −Δ−B recovers the true exponential correction PDE
on the same open set; the augmentation q remains explicitly present. -/
theorem of_jacobi {Ω : Set ℂ} (ho : IsOpen Ω) {w A B q : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hA : ContinuousOn A Ω)
    (hB : ContinuousOn B Ω) (hq : ContinuousOn q Ω)
    (h : PDELibNextR22.SmoothWeakEquation.C2WeakOn Ω w B
      (fun x => (B x-A x)+(B x-A x)*w x-A x*(Real.exp (w x)-1-w x)-q x)) :
    PDELibNextR24.ProjectedNonlinearWeakEquation.SmoothWeakOn Ω w A
      (fun x => B x-A x-q x) := by
  have hR : ContinuousOn (fun x=>Real.exp (w x)-1-w x) Ω :=
    ((Real.continuous_exp.comp_continuousOn hw).sub continuousOn_const).sub hw
  have hF := (((hB.sub hA).add ((hB.sub hA).mul hw)).sub (hA.mul hR)).sub hq
  have H := (PDELibNextR23.WeakPotentialShift.c2_iff ho hw hA hB hF).mp h
  apply (PDELibNextR24.ProjectedNonlinearWeakEquation.smooth_iff_c2 ho hw hA
    ((hB.sub hA).sub hq)).mpr
  apply (PDELibNextR24.ProjectedNonlinearWeakEquation.c2_iff_linearized ho hw hA
    ((hB.sub hA).sub hq)).mpr
  apply PDELibNextR36.DomainJacobiBridge.c2_congr H (fun _ _=>rfl) (fun _ _=>rfl)
  intro x _
  dsimp [remainder]
  ring

end PDELibNextR37.NonlinearWeakBridge
