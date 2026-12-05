import PDELibNextR41.Bubble.TangentSolver

/-!
# Comparison of the actual augmented physical solution operators

Original private PDELib R42 proofs by OpenAI Codex (contributor resolvent_r42).
The resolvent identity is derived from the original weak Jacobi PDE, using
linearity of its actual Poisson representation and uniqueness on the original
zero-trace three-moment complement. The sign of the potential difference is
explicit. Source bounds use the unchanged physical cubic weight. This
intermediate comparison does not assume or assert nonlinear reduced zeros.
All inherited PDELib, Mathlib and DifferentialGeometry authors/licenses retained.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR42.TangentComparison
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm
open PDELibNextR37.ActualComplementCorrection (field)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Exactly the actual PDE, weighted bound and full pair uniqueness furnished
by the accepted R41 geometric solver. This is not a substitute PDE definition. -/
def SolverAt (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ)) (C : ℝ)
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ)) : Prop :=
  ∀ f : C(closure D.region,ℝ),
    IsJacobiSolution D V (f+sourceOperator D hδ ξ (T f).2)
      (field D hδ ξ hball (T f).1) ∧
    ‖(T f).1‖+‖(T f).2‖≤C*sourceNorm D hδ ξ f ∧
    ∀ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
      IsJacobiSolution D V (f+sourceOperator D hδ ξ a)
        (field D hδ ξ hball v) → (v,a)=T f

/-- Subtraction is justified by the proved physical Poisson/Jacobi equivalence. -/
theorem solution_sub (D : Domain) {V f g u v : C(closure D.region,ℝ)}
    (hu : IsJacobiSolution D V f u) (hv : IsJacobiSolution D V g v) :
    IsJacobiSolution D V (f-g) (u-v) := by
  rw [isJacobiSolution_iff] at hu hv ⊢
  rw [map_sub,map_sub,hu,hv]

/-- The sign is V-W, since L_V(Sf)=f+(W-V)Sf plus its physical multipliers. -/
theorem resolvent_identity (D : Domain) {δ CT CS : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V W : C(closure D.region,ℝ))
    (T S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V CT T)
    (hS : SolverAt D hδ ξ hball W CS S) (f : C(closure D.region,ℝ)) :
    T f-S f=T ((V-W)*field D hδ ξ hball (S f).1) := by
  have hSV := (PDELibNextR41.TangentSolver.potential_shift_iff D V W
    (f+sourceOperator D hδ ξ (S f).2) (field D hδ ξ hball (S f).1)).mpr (hS f).1
  have hd := solution_sub D (hT f).1 hSV
  apply (hT ((V-W)*field D hδ ξ hball (S f).1)).2.2
    ((T f).1-(S f).1) ((T f).2-(S f).2)
  convert hd using 1
  · rw [map_sub]
    ring

/-- The exact pair difference is controlled in the joint state/multiplier norm. -/
theorem joint_difference_bound (D : Domain) {δ CT CS : ℝ}
    (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V W : C(closure D.region,ℝ))
    (T S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hCT : 0≤CT)
    (hT : SolverAt D hδ ξ hball V CT T)
    (hS : SolverAt D hδ ξ hball W CS S) (f : C(closure D.region,ℝ)) :
    ‖(T f).1-(S f).1‖+‖(T f).2-(S f).2‖≤
      CT*sourceNorm D hδ ξ (V-W)*CS*sourceNorm D hδ ξ f := by
  have he := resolvent_identity D hδ ξ hball V W T S hT hS f
  have hj := (hT ((V-W)*field D hδ ξ hball (S f).1)).2.1
  have hm := PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ
    (V-W) (field D hδ ξ hball (S f).1)
  have hs : ‖(S f).1‖≤CS*sourceNorm D hδ ξ f :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hS f).2.1
  have hN := sourceNorm_nonneg D hδ ξ (V-W)
  calc
    _ = ‖(T ((V-W)*field D hδ ξ hball (S f).1)).1‖+
        ‖(T ((V-W)*field D hδ ξ hball (S f).1)).2‖ := by
      change ‖(T f-S f).1‖+‖(T f-S f).2‖=_
      rw [he]
    _ ≤ CT*sourceNorm D hδ ξ ((V-W)*field D hδ ξ hball (S f).1) := hj
    _ ≤ CT*(sourceNorm D hδ ξ (V-W)*‖(S f).1‖) := mul_le_mul_of_nonneg_left hm hCT
    _ ≤ CT*(sourceNorm D hδ ξ (V-W)*(CS*sourceNorm D hδ ξ f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hN) hCT
    _ = _ := by ring

/-- A supplied source-to-sup norm bound turns the physical resolvent estimate
into an operator norm estimate. The actual fixed-scale weight bound is proved
separately, and can be instantiated without any target continuity assumption. -/
theorem opNorm_difference_bound (D : Domain) {δ CT CS A : ℝ}
    (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V W : C(closure D.region,ℝ))
    (T S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hCT : 0≤CT) (hCS : 0≤CS) (hA : 0≤A)
    (hN : ∀ f : C(closure D.region,ℝ),sourceNorm D hδ ξ f≤A*‖f‖)
    (hT : SolverAt D hδ ξ hball V CT T)
    (hS : SolverAt D hδ ξ hball W CS S) :
    ‖T-S‖≤CT*CS*sourceNorm D hδ ξ (V-W)*A := by
  have hNV := sourceNorm_nonneg D hδ ξ (V-W)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hp : ‖(T-S) f‖≤‖(T f).1-(S f).1‖+‖(T f).2-(S f).2‖ := by
    change ‖T f-S f‖≤_
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  calc
    _ ≤ CT*sourceNorm D hδ ξ (V-W)*CS*sourceNorm D hδ ξ f :=
      hp.trans (joint_difference_bound D hδ ξ hball V W T S hCT hT hS f)
    _ ≤ CT*sourceNorm D hδ ξ (V-W)*CS*(A*‖f‖) :=
      mul_le_mul_of_nonneg_left (hN f) (by positivity)
    _ = _ := by ring

end PDELibNextR42.TangentComparison
