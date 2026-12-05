import PDELibNextR13.Bubble.ScaleCartesian

/-!
# Source superposition for the constructed scale inverse

Original private PDELib R14 proofs by OpenAI Codex, 2026. The selected Tietze
extension need not be linear. All identities below use only source values on
the actual lower half-line; the solution moment is inside that half-line.
Inherited PDELib and Mathlib authorship and personal research restrictions apply.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR14.ScaleLinearAlgebra
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total center zeroTrace)
open PDELibNextR12
open PDELibNextR13

/-- A genuine integral identity from an equality only on the used half-line. -/
theorem total_superposition {T a b : ℝ} {f g q w : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s)
    (ig : IntegrableOn (w*g) (Iic T)) (iq : IntegrableOn (w*q) (Iic T)) :
    total T (w*f)=a*total T (w*g)+b*total T (w*q) := by
  unfold total
  calc
    _ = ∫ s in Iic T, a*(w*g) s+b*(w*q) s := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro s hs
      simp only [Pi.mul_apply,he s hs];ring
    _ = _ := by rw [integral_add (ig.const_mul a) (iq.const_mul b),integral_const_mul,integral_const_mul]

theorem prim_superposition {T t a b : ℝ} (ht : t≤T) {f g q w : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (hw : Continuous w) :
    prim T (w*f) t=a*prim T (w*g) t+b*prim T (w*q) t := by
  unfold prim
  calc
    _ = ∫ s in T..t, a*(w*g) s+b*(w*q) s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge ht] at hs
      simp only [Pi.mul_apply,he s hs.2];ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hw.mul hg).const_mul a |>.intervalIntegrable _ _)
        ((hw.mul hq).const_mul b |>.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem center_superposition {T t a b : ℝ} (ht : t≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    center T f t=a*center T g t+b*center T q t := by
  unfold PDELibBubble.HalfLine.center green
  rw [prim_superposition ht he hg hq cz,prim_superposition ht he hg hq ch,
    total_superposition he (ScaleSource.moment_integrable hg ig) (ScaleSource.moment_integrable hq iq),
    total_superposition he (ScaleInner.h_moment_integrable hg ig) (ScaleInner.h_moment_integrable hq iq)]
  ring

theorem zeroTrace_superposition {T t a b : ℝ} (ht : t≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    zeroTrace T f t=a*zeroTrace T g t+b*zeroTrace T q t := by
  unfold zeroTrace
  rw [center_superposition ht he hg hq ig iq,center_superposition le_rfl he hg hq ig iq]
  ring

theorem coefficient_superposition {T a b : ℝ} {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ScaleSource.coefficient T f=a*ScaleSource.coefficient T g+b*ScaleSource.coefficient T q := by
  unfold ScaleSource.coefficient
  rw [total_superposition he (ScaleSource.moment_integrable hg ig) (ScaleSource.moment_integrable hq iq)]
  ring

theorem project_superposition {T a b : ℝ} {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ∀ s≤T, ScaleSource.project T f s=a*ScaleSource.project T g s+b*ScaleSource.project T q s := by
  intro s hs
  unfold ScaleSource.project
  rw [he s hs,coefficient_superposition he hg hq ig iq]
  ring

theorem raw_solution_superposition {T t a b : ℝ} (ht : t≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ScaleSource.solution T f t=a*ScaleSource.solution T g t+b*ScaleSource.solution T q t :=
  zeroTrace_superposition ht (project_superposition he hg hq ig iq)
    (ScaleSource.project_continuous T hg) (ScaleSource.project_continuous T hq)
    (ScaleSource.project_integrable hg ig) (ScaleSource.project_integrable hq iq)

theorem correction_superposition {T a b : ℝ} (hT : 1≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ScaleOrthogonal.correction T f=a*ScaleOrthogonal.correction T g+b*ScaleOrthogonal.correction T q := by
  have hu := ScaleResolvent.zeroTrace_continuous T (ScaleSource.project_continuous T hg)
  have hv := ScaleResolvent.zeroTrace_continuous T (ScaleSource.project_continuous T hq)
  have E : ScaleResolvent.moment (ScaleSource.solution T f)=
      a*ScaleResolvent.moment (ScaleSource.solution T g)+b*ScaleResolvent.moment (ScaleSource.solution T q) := by
    unfold ScaleResolvent.moment prim
    calc
      _ = ∫ s in (-1:ℝ)..1, a*(ScaleSource.source s*ScaleSource.solution T g s)+
          b*(ScaleSource.source s*ScaleSource.solution T q s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hs
        simp only [Pi.mul_apply,raw_solution_superposition (hs.2.trans hT) he hg hq ig iq];ring
      _ = _ := by
        simp only [ScaleSource.solution, ←Pi.mul_apply]
        rw [intervalIntegral.integral_add
          ((ScaleSource.source_continuous.mul hu).const_mul a |>.intervalIntegrable _ _)
          ((ScaleSource.source_continuous.mul hv).const_mul b |>.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold ScaleOrthogonal.correction
  rw [E];ring

theorem solution_superposition {T t a b : ℝ} (hT : 1≤T) (ht : t≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ScaleOrthogonal.solution T f t=a*ScaleOrthogonal.solution T g t+b*ScaleOrthogonal.solution T q t := by
  unfold ScaleOrthogonal.solution
  rw [raw_solution_superposition ht he hg hq ig iq,correction_superposition hT he hg hq ig iq];ring

theorem multiplier_superposition {T a b : ℝ} (hT : 1≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ScaleOrthogonal.multiplier T f=a*ScaleOrthogonal.multiplier T g+b*ScaleOrthogonal.multiplier T q := by
  unfold ScaleOrthogonal.multiplier
  rw [coefficient_superposition he hg hq ig iq,correction_superposition hT he hg hq ig iq];ring

theorem innerValue_superposition {T a b : ℝ} (hT : 1≤T) {f g q : ℝ → ℝ}
    (he : ∀ s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (weight g) (Iic T)) (iq : IntegrableOn (weight q) (Iic T)) :
    ScaleOrthogonal.innerValue T f=a*ScaleOrthogonal.innerValue T g+b*ScaleOrthogonal.innerValue T q := by
  unfold ScaleOrthogonal.innerValue ScaleInner.innerValue
  rw [center_superposition le_rfl (project_superposition he hg hq ig iq)
    (ScaleSource.project_continuous T hg) (ScaleSource.project_continuous T hq)
    (ScaleSource.project_integrable hg ig) (ScaleSource.project_integrable hq iq),
    correction_superposition hT he hg hq ig iq];ring

end PDELibNextR14.ScaleLinearAlgebra
