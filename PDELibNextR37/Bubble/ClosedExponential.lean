import PDELibNextR36.Bubble.SourceNorm
import PDELibNextR7.Nonlinear.ExponentialRemainder

/-!
# Actual exponential correction sources in the original closed-domain source norm

Original private PDELib R37 proofs by OpenAI Codex (contributor nonlinear_r37).
The scalar Taylor estimates are the accepted R7 exponential analysis, using
Mathlib's real derivative and mean-value theorem. These are actual continuous
physical fields on the domain closure and the unchanged R36 cubic source norm.
No inverse or nonlinear solution is assumed. The source sign is for -Δ-B.
All inherited authors and licenses are retained. Personal research use only.
-/
noncomputable section
open Set
namespace PDELibNextR37.ClosedExponential
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR36.SourceNorm
open PDELibNextR7.Nonlinear.Exponential (remainder remainder_zero remainder_quadratic remainder_difference)

/-- Multiplication is estimated using the actual weighted coefficient, rather
than an unweighted operator norm which may diverge in the concentrating scale. -/
theorem sourceNorm_mul_le (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f u : C(closure D.region,ℝ)) :
    sourceNorm D hδ ξ (f*u)≤sourceNorm D hδ ξ f*‖u‖ := by
  have he : weighted D hδ ξ (f*u)=weighted D hδ ξ f*u := by
    ext x
    simp only [weighted,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_assoc]
  simpa only [sourceNorm,he] using norm_mul_le (weighted D hδ ξ f) u

theorem sourceNorm_sub_le (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f g : C(closure D.region,ℝ)) :
    sourceNorm D hδ ξ (f-g)≤sourceNorm D hδ ξ f+sourceNorm D hδ ξ g := by
  simpa only [sub_eq_add_neg,sourceNorm_neg] using sourceNorm_add_le D hδ ξ f (-g)

/-- The actual exponential Taylor remainder is continuous on the entire closure. -/
def remainderMap (D : Domain) (u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  ⟨fun x=>remainder (u x),by unfold remainder; fun_prop⟩

@[simp] theorem remainderMap_apply (D : Domain) (u : C(closure D.region,ℝ))
    (x : closure D.region) : remainderMap D u x=Real.exp (u x)-1-u x := rfl

@[simp] theorem remainderMap_zero (D : Domain) : remainderMap D 0=0 := by
  ext x
  simp [remainderMap,remainder]

theorem remainderMap_quadratic (D : Domain) (u : C(closure D.region,ℝ))
    (hu : ‖u‖≤1) : ‖remainderMap D u‖≤Real.exp 1*‖u‖^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hx : |u x|≤‖u‖ := by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
  exact (remainder_quadratic (hx.trans hu)).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hx)
      (Real.exp_pos 1).le)

theorem remainderMap_difference (D : Domain) {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (u v : C(closure D.region,ℝ)) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    ‖remainderMap D u-remainderMap D v‖≤(Real.exp 1*θ)*‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hux : |u x|≤θ := (show |u x|≤‖u‖ by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x).trans hu
  have hvx : |v x|≤θ := (show |v x|≤‖v‖ by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm x).trans hv
  have hx : |u x-v x|≤‖u-v‖ := by
    simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using (u-v).norm_coe_le_norm x
  exact (remainder_difference hθ hθ1 hux hvx).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))

/-- The genuine coefficient times the actual exponential remainder. -/
def nonlinear (D : Domain) (A u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  A*remainderMap D u

@[simp] theorem nonlinear_apply (D : Domain) (A u : C(closure D.region,ℝ))
    (x : closure D.region) : nonlinear D A u x=A x*(Real.exp (u x)-1-u x) := rfl

@[simp] theorem nonlinear_zero (D : Domain) (A : C(closure D.region,ℝ)) :
    nonlinear D A 0=0 := by simp [nonlinear]

theorem nonlinear_quadratic (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (A u : C(closure D.region,ℝ)) (hu : ‖u‖≤1) :
    sourceNorm D hδ ξ (nonlinear D A u)≤sourceNorm D hδ ξ A*Real.exp 1*‖u‖^2 := by
  apply (sourceNorm_mul_le D hδ ξ A (remainderMap D u)).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (remainderMap_quadratic D u hu)
    (sourceNorm_nonneg D hδ ξ A)

theorem nonlinear_difference (D : Domain) {δ θ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (A : C(closure D.region,ℝ)) (hθ : 0≤θ) (hθ1 : θ≤1)
    (u v : C(closure D.region,ℝ)) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    sourceNorm D hδ ξ (nonlinear D A u-nonlinear D A v)≤
      (sourceNorm D hδ ξ A*Real.exp 1*θ)*‖u-v‖ := by
  unfold nonlinear
  rw [←mul_sub]
  apply (sourceNorm_mul_le D hδ ξ A _).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (remainderMap_difference D hθ hθ1 u v hu hv) (sourceNorm_nonneg D hδ ξ A)

/-- The actual physical correction source for L_B=-Δ-B, with E=B-A. -/
def source (D : Domain) (E A u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  -E-E*u+nonlinear D A u

@[simp] theorem source_apply (D : Domain) (E A u : C(closure D.region,ℝ))
    (x : closure D.region) :
    source D E A u x= -E x-E x*u x+A x*(Real.exp (u x)-1-u x) := rfl

@[simp] theorem source_zero (D : Domain) (E A : C(closure D.region,ℝ)) :
    source D E A 0= -E := by simp [source]

theorem source_quadratic (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (E A u : C(closure D.region,ℝ)) (hu : ‖u‖≤1) :
    sourceNorm D hδ ξ (source D E A u)≤
      sourceNorm D hδ ξ E*(1+‖u‖)+sourceNorm D hδ ξ A*Real.exp 1*‖u‖^2 := by
  have hE := sourceNorm_sub_le D hδ ξ (-E) (E*u)
  rw [sourceNorm_neg] at hE
  have hN := nonlinear_quadratic D hδ ξ A u hu
  have hP := sourceNorm_mul_le D hδ ξ E u
  have hS := sourceNorm_add_le D hδ ξ (-E-E*u) (nonlinear D A u)
  change sourceNorm D hδ ξ (-E-E*u+nonlinear D A u)≤_
  nlinarith

theorem source_difference (D : Domain) {δ θ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (E A : C(closure D.region,ℝ)) (hθ : 0≤θ) (hθ1 : θ≤1)
    (u v : C(closure D.region,ℝ)) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    sourceNorm D hδ ξ (source D E A u-source D E A v)≤
      (sourceNorm D hδ ξ E+sourceNorm D hδ ξ A*Real.exp 1*θ)*‖u-v‖ := by
  have he : source D E A u-source D E A v=
      -(E*(u-v))+(nonlinear D A u-nonlinear D A v) := by
    unfold source
    ring
  rw [he]
  have hS := sourceNorm_add_le D hδ ξ (-(E*(u-v))) (nonlinear D A u-nonlinear D A v)
  rw [sourceNorm_neg] at hS
  have hE := sourceNorm_mul_le D hδ ξ E (u-v)
  have hN := nonlinear_difference D hδ ξ A hθ hθ1 u v hu hv
  nlinarith

theorem source_difference_of_bounds (D : Domain) {δ θ a b : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (E A : C(closure D.region,ℝ))
    (hE : sourceNorm D hδ ξ E≤a) (hA : sourceNorm D hδ ξ A≤b)
    (hθ : 0≤θ) (hθ1 : θ≤1)
    (u v : C(closure D.region,ℝ)) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    sourceNorm D hδ ξ (source D E A u-source D E A v)≤
      (a+b*Real.exp 1*θ)*‖u-v‖ := by
  apply (source_difference D hδ ξ E A hθ hθ1 u v hu hv).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact add_le_add hE (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (Real.exp_pos 1).le) hθ)

theorem source_quadratic_of_bounds (D : Domain) {δ a b : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (E A u : C(closure D.region,ℝ))
    (hE : sourceNorm D hδ ξ E≤a) (hA : sourceNorm D hδ ξ A≤b) (hu : ‖u‖≤1) :
    sourceNorm D hδ ξ (source D E A u)≤a*(1+‖u‖)+b*Real.exp 1*‖u‖^2 := by
  apply (source_quadratic D hδ ξ E A u hu).trans
  exact add_le_add (mul_le_mul_of_nonneg_right hE (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.exp_pos 1).le) (sq_nonneg _))

end PDELibNextR37.ClosedExponential
