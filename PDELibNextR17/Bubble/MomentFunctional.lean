import PDELibNextR17.Bubble.MomentFunctionalBasic
import PDELibNextR17.Bubble.JacobiGram
import PDELibNextR17.Bubble.WeightMass

/-!
# The actual three bounded physical moment functionals

Original private PDELib R17 implementation by OpenAI Codex /moment_r17.
The functionals integrate the real annular Jacobi weights against closed-disk
continuous functions, with a proved extension-independent density and a uniform
L1 bound. Their values on the actual Jacobi modes are the computed Gram entries.
This does not assume a complement decomposition or a PDE inverse.
Inherited authorship and personal research-use restrictions remain applicable.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.MomentFunctional

/-- The genuine annular support is contained in every admissible closed disk. -/
theorem weight_support_disk (i : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    Function.support (JacobiGram.weight i δ ξ)⊆closedBall ξ (δ*Real.exp T) :=
  (JacobiGram.weight_support i hδ ξ).trans
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) hδ.le))

/-- A true bounded linear physical moment on the same closed-disk space as R16. -/
def moment (i : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    C(closedBall ξ (δ*Real.exp T),ℝ) →L[ℝ] ℝ :=
  MomentFunctionalBasic.functional ξ (δ*Real.exp T)
    (JacobiGram.weight_continuous i hδ ξ) (JacobiGram.weight_compactSupport i hδ ξ)
    (weight_support_disk i hδ ξ hT)

/-- The functional is the actual full-plane integral of any representative
agreeing on the disk. Integrability is a conclusion, not an extra assumption. -/
theorem moment_eq_integral (i : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    (u : C(closedBall ξ (δ*Real.exp T),ℝ)) {v : ℂ → ℝ}
    (hv : ∀ (x : ℂ) (hx : x∈closedBall ξ (δ*Real.exp T)), v x=u ⟨x,hx⟩) :
    moment i hδ ξ hT u=∫x : ℂ,JacobiGram.weight i δ ξ x*v x ∧
      Integrable (fun x : ℂ => JacobiGram.weight i δ ξ x*v x) :=
  MomentFunctionalBasic.functional_eq_integral ξ (δ*Real.exp T)
    (JacobiGram.weight_continuous i hδ ξ) (JacobiGram.weight_compactSupport i hδ ξ)
    (weight_support_disk i hδ ξ hT) u hv

/-- A function continuous only on the closed disk suffices for the exact identity. -/
theorem moment_continuousOn (i : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    {v : ℂ → ℝ} (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T))) :
    moment i hδ ξ hT ⟨fun x => v x,hv.domRestrict⟩=
      ∫x : ℂ,JacobiGram.weight i δ ξ x*v x ∧
      Integrable (fun x : ℂ => JacobiGram.weight i δ ξ x*v x) :=
  moment_eq_integral i hδ ξ hT _ (fun _ _ => rfl)

/-- The L1 norm of each actual weight is bounded independently of scale and center. -/
theorem weight_mass_bound (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    MomentFunctionalBasic.mass (JacobiGram.weight i δ ξ)≤WeightMass.mass :=
  WeightMass.factor_mass_bound hδ ξ (JacobiGram.mode_continuous i hδ ξ)
    (JacobiGram.mode_abs_le i hδ ξ)

/-- The operator norm has the same fixed bound for all admissible parameters. -/
theorem moment_norm (i : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    ‖moment i hδ ξ hT‖≤WeightMass.mass :=
  (MomentFunctionalBasic.functional_norm ξ (δ*Real.exp T)
    (JacobiGram.weight_continuous i hδ ξ) (JacobiGram.weight_compactSupport i hδ ξ)
    (weight_support_disk i hδ ξ hT)).trans (weight_mass_bound i hδ ξ)

/-- Actual Jacobi modes restricted to the closed disk, including the true center value. -/
def modeMap (j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) :
    C(closedBall ξ (δ*Real.exp T),ℝ) :=
  ⟨fun x => JacobiGram.mode j δ ξ x,(JacobiGram.mode_continuous j hδ ξ).comp continuous_subtype_val⟩

@[simp] theorem modeMap_apply (j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (x : closedBall ξ (δ*Real.exp T)) : modeMap j hδ ξ T x=JacobiGram.mode j δ ξ x := rfl

/-- The matrix of actual moment evaluations is the genuine computed Gram matrix. -/
theorem mode_pairing (i j : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    moment i hδ ξ hT (modeMap j hδ ξ T)=if i=j then JacobiGram.gram i else 0 := by
  rw [(moment_eq_integral i hδ ξ hT (modeMap j hδ ξ T) (v:=JacobiGram.mode j δ ξ)
    (fun _ _ => rfl)).1]
  exact JacobiGram.integral_pairing i j hδ ξ

end PDELibNextR17.MomentFunctional
