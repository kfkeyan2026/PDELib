import PDELibNextR26.Bubble.JacobiOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual moving bubble potential in the Banach space of continuous fields

Original private PDELib R28 proofs by OpenAI Codex /bubble_parameters_r28.
We reuse Mathlib's smooth inversion in complete normed algebras and the
continuous-map algebra API, retaining all pinned Mathlib author/license notices.
The denominator is the genuine positive quadratic bubble denominator, not an
assumed parameter-smooth field. The resulting statements use the uniform norm
on the original domain closure. Bounds away from zero scale do not assert a
uniform bound as the concentration scale tends to zero. Personal research use.
-/
noncomputable section
open Set
open scoped ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR28.BubblePotentialParameters
open PDELibNextR7.MovingProjection

abbrev Parameter := ℝ × ℂ
abbrev Field (D : Domain) := C(closure D.region,ℝ)

def realCoordinate (D : Domain) : Field D :=
  ⟨fun z => (z : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩

def imagCoordinate (D : Domain) : Field D :=
  ⟨fun z => (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩

/-- The genuine bubble denominator as a polynomial in the Banach algebra. -/
def denominator (D : Domain) (p : Parameter) : Field D :=
  ContinuousMap.const _ (p.1^2) +
    (realCoordinate D - ContinuousMap.const _ p.2.re)^2 +
    (imagCoordinate D - ContinuousMap.const _ p.2.im)^2

theorem denominator_apply (D : Domain) (p : Parameter) (z : closure D.region) :
    denominator D p z = p.1^2 + ‖(z : ℂ)-p.2‖^2 := by
  simp only [denominator,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.pow_apply,ContinuousMap.const_apply,realCoordinate,imagCoordinate,
    ContinuousMap.coe_mk,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem denominator_pos (D : Domain) {p : Parameter} (hp : 0<p.1)
    (z : closure D.region) : 0<denominator D p z := by
  rw [denominator_apply]
  positivity

theorem denominator_isUnit (D : Domain) {p : Parameter} (hp : 0<p.1) :
    IsUnit (denominator D p) := by
  let q : Field D := ⟨fun z => (denominator D p z)⁻¹,
    (denominator D p).continuous.inv₀ (fun z => (denominator_pos D hp z).ne')⟩
  refine ⟨⟨denominator D p,q,?_,?_⟩,rfl⟩
  · ext z
    exact mul_inv_cancel₀ (denominator_pos D hp z).ne'
  · ext z
    exact inv_mul_cancel₀ (denominator_pos D hp z).ne'

/-- Smooth Banach-valued denominator, on all parameters. -/
theorem denominator_contDiff (D : Domain) (n : ℕ∞ω) : ContDiff ℝ n (denominator D) := by
  have hc : ContDiff ℝ n (fun x : ℝ => ContinuousMap.const (closure D.region) x) :=
    (ContinuousLinearMap.const ℝ (closure D.region) : ℝ →L[ℝ] Field D).contDiff
  have hr : ContDiff ℝ n (fun p : Parameter => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have hi : ContDiff ℝ n (fun p : Parameter => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  exact ((hc.comp (contDiff_fst.pow 2)).add
    ((contDiff_const.sub (hc.comp hr)).pow 2)).add
    ((contDiff_const.sub (hc.comp hi)).pow 2)

/-- The physical potential 8 δ²/(δ²+|z−ξ|²)² on the positive-scale region. -/
def potential (D : Domain) (p : Parameter) : Field D :=
  (8*p.1^2) • (Ring.inverse (denominator D p))^2

theorem inverse_denominator_apply (D : Domain) {p : Parameter} (hp : 0<p.1)
    (z : closure D.region) :
    Ring.inverse (denominator D p) z = (denominator D p z)⁻¹ := by
  have H := congrArg (fun f : Field D => f z)
    (Ring.mul_inverse_cancel _ (denominator_isUnit D hp))
  change denominator D p z * Ring.inverse (denominator D p) z=1 at H
  apply mul_left_cancel₀ (denominator_pos D hp z).ne'
  rw [H,mul_inv_cancel₀ (denominator_pos D hp z).ne']

theorem potential_apply (D : Domain) {p : Parameter} (hp : 0<p.1)
    (z : closure D.region) :
    potential D p z = 8*p.1^2/(p.1^2+‖(z : ℂ)-p.2‖^2)^2 := by
  simp only [potential,ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,
    inverse_denominator_apply D hp,denominator_apply,inv_pow,div_eq_mul_inv]

/-- Genuine smoothness in uniform norm, obtained from algebra inversion at a proved unit. -/
theorem potential_contDiffAt (D : Domain) (n : ℕ∞ω) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ n (potential D) p := by
  obtain ⟨u,hu⟩ := denominator_isUnit D hp
  have hi : ContDiffAt ℝ n Ring.inverse (denominator D p) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).smul
    ((hi.comp p (denominator_contDiff D n).contDiffAt).pow 2))

theorem potential_contDiffOn (D : Domain) (n : ℕ∞ω) :
    ContDiffOn ℝ n (potential D) {p : Parameter | 0<p.1} :=
  fun _ hp => (potential_contDiffAt D n hp).contDiffWithinAt

theorem potential_norm_le (D : Domain) {p : Parameter} (hp : 0<p.1) :
    ‖potential D p‖ ≤ 8/p.1^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  rw [potential_apply D hp,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hs : 0<p.1^2 := sq_pos_of_pos hp
  have hn : 0≤‖(z : ℂ)-p.2‖^2 := sq_nonneg _
  apply (div_le_div_iff₀ (by positivity : 0<(p.1^2+‖(z : ℂ)-p.2‖^2)^2) hs).mpr
  nlinarith [sq_nonneg (‖(z : ℂ)-p.2‖^2)]

/-- This uniform bound is away from zero scale and is not a concentration-uniform estimate. -/
theorem potential_norm_le_of_scale_lower (D : Domain) {p : Parameter} {d : ℝ}
    (hd : 0<d) (hp : d≤p.1) : ‖potential D p‖ ≤ 8/d^2 := by
  apply (potential_norm_le D (lt_of_lt_of_le hd hp)).trans
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hd)
  exact pow_le_pow_left₀ hd.le hp 2

/-- The actual potential-to-Jacobi-term map is bounded linear in uniform norm. -/
def potentialOperator (D : Domain) : Field D →L[ℝ] (Field D →L[ℝ] Field D) :=
  ((ContinuousLinearMap.compL ℝ (Field D) (Field D) (Field D))
    (PDELibNextR25.DomainPoissonOperator.poisson D)).comp
    (ContinuousLinearMap.mul ℝ (Field D))

@[simp] theorem potentialOperator_apply (D : Domain) (V : Field D) :
    potentialOperator D V = PDELibNextR26.JacobiOperator.potential D V := rfl

/-- The same physical Jacobi operator as in R26, for the moving actual bubble potential. -/
def jacobi (D : Domain) (p : Parameter) : Field D →L[ℝ] Field D :=
  PDELibNextR26.JacobiOperator.jacobi D (potential D p)

theorem jacobi_contDiffAt (D : Domain) (n : ℕ∞ω) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ n (jacobi D) p := by
  have hlin : ContDiff ℝ n (potentialOperator D) := ContinuousLinearMap.contDiff _
  exact contDiffAt_const.sub
    (hlin.contDiffAt.comp p (potential_contDiffAt D n hp))

theorem jacobi_contDiffOn (D : Domain) (n : ℕ∞ω) :
    ContDiffOn ℝ n (jacobi D) {p : Parameter | 0<p.1} :=
  fun _ hp => (jacobi_contDiffAt D n hp).contDiffWithinAt

/-- The actual operator-norm derivative, expressed through the true potential derivative. -/
theorem jacobi_hasFDerivAt (D : Domain) {p : Parameter} (hp : 0<p.1) :
    HasFDerivAt (jacobi D)
      (-((potentialOperator D).comp (fderiv ℝ (potential D) p))) p := by
  have hv := (potential_contDiffAt D 1 hp).differentiableAt (by norm_num)
  have hlin : HasFDerivAt (potentialOperator D) (potentialOperator D) (potential D p) :=
    ContinuousLinearMap.hasFDerivAt _
  have hcomp : HasFDerivAt (fun q => potentialOperator D (potential D q))
      ((potentialOperator D).comp (fderiv ℝ (potential D) p)) p :=
    hlin.comp p hv.hasFDerivAt
  exact HasFDerivAt.const_sub (𝕜 := ℝ) (E := Parameter)
    (F := Field D →L[ℝ] Field D) hcomp (1 : Field D →L[ℝ] Field D)

theorem jacobi_fderiv (D : Domain) {p : Parameter} (hp : 0<p.1) :
    fderiv ℝ (jacobi D) p = -((potentialOperator D).comp (fderiv ℝ (potential D) p)) :=
  (jacobi_hasFDerivAt D hp).fderiv

end PDELibNextR28.BubblePotentialParameters
