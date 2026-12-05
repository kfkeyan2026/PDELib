import PDELibNextR7.Coupled.TwoPowerMap
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Spatial background-relative Banach spaces

Original PDELib R8 proofs for private research, 2026. Mathlib's contributors and
PDELib R6/R7 real-power estimates are gratefully acknowledged. A field is an
actual function in the range of multiplication by a positive continuous spatial
background. Its norm measures its bounded continuous quotient, not its ordinary
supremum. No uniform positive lower bound for the background is required.
Consequently backgrounds approaching zero at a boundary are included.

This file constructs the space and nonlinear estimates. It does not assert that
an elliptic inverse preserves the space, or that a concentrating solution exists.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace PDELibNextR8.Coupled.SpatialWeight
open PDELibNextR6.Nonlinear.Sublinear
open PDELibNextR7.Coupled
variable {α : Type*} [TopologicalSpace α]

/-- A positive interior background; it may tend to zero at the boundary. -/
structure Background (α : Type*) [TopologicalSpace α] where
  value : α → ℝ
  positive : ∀ x, 0 < value x
  continuous : Continuous value

/-- Multiplication takes relative coordinates to actual physical functions. -/
def multiply (U : Background α) : Functions α →ₗ[ℝ] (α → ℝ) where
  toFun v x := U.value x * v x
  map_add' v w := by ext x; simp; ring
  map_smul' a v := by ext x; simp; ring

theorem multiply_injective (U : Background α) : Function.Injective (multiply U) := by
  intro v w h
  apply BoundedContinuousFunction.ext
  intro x
  exact mul_left_cancel₀ (U.positive x).ne' (congrFun h x)

/-- Actual physical functions whose quotient by the background is bounded and
continuous. The range carries its quotient norm below. -/
def Space (U : Background α) : Type _ := LinearMap.range (multiply U)

instance (U : Background α) : AddCommGroup (Space U) := inferInstanceAs (AddCommGroup (LinearMap.range (multiply U)))
instance (U : Background α) : Module ℝ (Space U) := inferInstanceAs (Module ℝ (LinearMap.range (multiply U)))

def coordinates (U : Background α) : Space U ≃ₗ[ℝ] Functions α :=
  (LinearEquiv.ofInjective (multiply U) (multiply_injective U)).symm

instance (U : Background α) : NormedAddCommGroup (Space U) :=
  NormedAddCommGroup.induced (Space U) (Functions α) (coordinates U) (coordinates U).injective

instance (U : Background α) : NormedSpace ℝ (Space U) where
  norm_smul_le a f := by
    change ‖coordinates U (a • f)‖ ≤ ‖a‖ * ‖coordinates U f‖
    rw [map_smul, norm_smul]

/-- The quotient map is a surjective linear isometry, proving completeness. -/
def coordinateIsometry (U : Background α) : Space U ≃ₗᵢ[ℝ] Functions α where
  toLinearEquiv := coordinates U
  norm_map' _ := rfl

instance (U : Background α) : CompleteSpace (Space U) :=
  (coordinateIsometry U).toIsometryEquiv.completeSpace

/-- Return from bounded relative coordinates to the physical weighted space. -/
def ofCoordinates (U : Background α) (v : Functions α) : Space U :=
  (coordinates U).symm v

@[simp] theorem coordinates_ofCoordinates (U : Background α) (v : Functions α) :
    coordinates U (ofCoordinates U v) = v := (coordinates U).apply_symm_apply v

@[simp] theorem ofCoordinates_coordinates (U : Background α) (f : Space U) :
    ofCoordinates U (coordinates U f) = f := (coordinates U).symm_apply_apply f

@[simp] theorem norm_coordinates (U : Background α) (f : Space U) :
    ‖coordinates U f‖ = ‖f‖ := rfl

@[simp] theorem norm_ofCoordinates (U : Background α) (v : Functions α) :
    ‖ofCoordinates U v‖ = ‖v‖ := (coordinateIsometry U).symm.norm_map v

/-- Physical evaluation, kept distinct from the relative coordinates. -/
def value {U : Background α} (f : Space U) (x : α) : ℝ := f.val x

@[simp] theorem value_ofCoordinates (U : Background α) (v : Functions α) (x : α) :
    value (ofCoordinates U v) x = U.value x * v x := rfl

theorem physical_representation {U : Background α} (f : Space U) (x : α) :
    value f x = U.value x * coordinates U f x := by
  have h := congrArg (fun g : Space U => value g x) (ofCoordinates_coordinates U f)
  exact h.symm

theorem quotient_representation {U : Background α} (f : Space U) (x : α) :
    value f x / U.value x = coordinates U f x := by
  rw [physical_representation]
  exact mul_div_cancel_left₀ _ (U.positive x).ne'

theorem continuous_value {U : Background α} (f : Space U) : Continuous (value f) := by
  have H : value f = fun x => U.value x * coordinates U f x := funext (physical_representation f)
  rw [H]
  exact U.continuous.mul (coordinates U f).continuous

theorem pointwise_bound {U : Background α} (f : Space U) (x : α) :
    |value f x| ≤ U.value x * ‖f‖ := by
  rw [physical_representation, abs_mul, abs_of_pos (U.positive x)]
  exact mul_le_mul_of_nonneg_left ((coordinates U f).norm_coe_le_norm x) (U.positive x).le

/-- The norm is precisely the spatially weighted supremum, with no lower bound
on `U` hidden in the statement. -/
theorem norm_le_iff {U : Background α} (f : Space U) {M : ℝ} (hM : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ x, |value f x| ≤ U.value x * M := by
  constructor
  · intro h x
    exact (pointwise_bound f x).trans (mul_le_mul_of_nonneg_left h (U.positive x).le)
  · intro h
    change ‖coordinates U f‖ ≤ M
    apply (BoundedContinuousFunction.norm_le hM).2
    intro x
    have hx := h x
    rw [physical_representation, abs_mul, abs_of_pos (U.positive x)] at hx
    exact (mul_le_mul_iff_right₀ (U.positive x)).mp (by simpa [mul_comm] using hx)

/-- Every weighted field inherits zero boundary limits from its background,
although its quotient need not have any boundary limit. -/
theorem vanishes_with_background {U : Background α} (f : Space U) {l : Filter α}
    (hU : Tendsto U.value l (𝓝 0)) : Tendsto (value f) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x => U.value x * ‖f‖)
  · intro x
    simpa only [Real.norm_eq_abs] using pointwise_bound f x
  · simpa using hU.mul_const ‖f‖

/-- A power of the background is the appropriate residual weight. -/
def power (U : Background α) (q : ℝ) : Background α where
  value x := (U.value x)^q
  positive x := Real.rpow_pos_of_pos (U.positive x) q
  continuous := U.continuous.rpow_const (fun x => Or.inl (U.positive x).ne')

/-- The physical Taylor remainder as a field in the powered spatial weight. -/
def remainderField {U : Background α} {q : ℝ} (hq : 0 < q)
    (f : Space U) (hf : ‖f‖ ≤ 1/2) : Space (power U q) :=
  ofCoordinates (power U q) (generalMap hq (coordinates U f) hf)

theorem remainderField_physical {U : Background α} {q : ℝ} (hq : 0 < q)
    (f : Space U) (hf : ‖f‖ ≤ 1/2) (x : α) :
    value (remainderField hq f hf) x =
      physicalRemainder q (U.value x) (value f x) := by
  rw [physical_representation f]
  rw [physical_normalization hq (U.positive x).le
    (((coordinates U f).norm_coe_le_norm x).trans hf)]
  rfl

theorem remainderField_bound {U : Background α} {q : ℝ} (hq : 0 < q)
    (f : Space U) (hf : ‖f‖ ≤ 1/2) :
    ‖remainderField hq f hf‖ ≤ powerConstant q * ‖f‖^2 := by
  simpa [remainderField] using generalMap_bound hq (coordinates U f) hf

theorem remainderField_difference {U : Background α} {q θ : ℝ} (hq : 0 < q)
    (hθ : 0 ≤ θ) (hhalf : θ ≤ 1/2) (f g : Space U) (hf : ‖f‖ ≤ θ) (hg : ‖g‖ ≤ θ) :
    ‖remainderField hq f (hf.trans hhalf) - remainderField hq g (hg.trans hhalf)‖ ≤
      powerConstant q * θ * ‖f-g‖ := by
  change ‖coordinates (power U q) (_ - _)‖ ≤ _
  rw [map_sub]
  simp only [remainderField, coordinates_ofCoordinates]
  simpa only [← map_sub, norm_coordinates] using
    generalMap_difference hq hθ hhalf (coordinates U f) (coordinates U g) hf hg

/-- Relative perturbations cannot change the sign of a positive background on
the half-unit ball. This remains uniform as the background tends to zero. -/
theorem perturbed_lower_bound {U : Background α} (f : Space U) (hf : ‖f‖ ≤ 1/2) (x : α) :
    U.value x / 2 ≤ U.value x + value f x := by
  have h := (pointwise_bound f x).trans (mul_le_mul_of_nonneg_left hf (U.positive x).le)
  linarith [(abs_le.mp h).1]

/-- The nonlinear residual for the off-diagonal system `(-Δu,-Δv)=(v^p,u^q)`.
The target weights are `V^p` and `U^q`, in this order. -/
def systemRemainder {U V : Background α} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : Space U × Space V) (hf : ‖f‖ ≤ 1/2) :
    Space (power V p) × Space (power U q) :=
  (remainderField hp f.2 ((norm_snd_le f).trans hf),
   remainderField hq f.1 ((norm_fst_le f).trans hf))

theorem systemRemainder_physical {U V : Background α} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (f : Space U × Space V) (hf : ‖f‖ ≤ 1/2) (x : α) :
    value (systemRemainder hp hq f hf).1 x = physicalRemainder p (V.value x) (value f.2 x) ∧
    value (systemRemainder hp hq f hf).2 x = physicalRemainder q (U.value x) (value f.1 x) := by
  exact ⟨remainderField_physical hp _ _ x, remainderField_physical hq _ _ x⟩

theorem systemRemainder_bound {U V : Background α} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (f : Space U × Space V) (hf : ‖f‖ ≤ 1/2) :
    ‖systemRemainder hp hq f hf‖ ≤ max (powerConstant p) (powerConstant q) * ‖f‖^2 := by
  rw [Prod.norm_def]
  apply max_le
  · calc
      _ ≤ powerConstant p * ‖f.2‖^2 := remainderField_bound hp _ _
      _ ≤ powerConstant p * ‖f‖^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le f)) (powerConstant_nonneg p)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · calc
      _ ≤ powerConstant q * ‖f.1‖^2 := remainderField_bound hq _ _
      _ ≤ powerConstant q * ‖f‖^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le f)) (powerConstant_nonneg q)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem systemRemainder_difference {U V : Background α} {p q θ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hθ : 0 ≤ θ) (hhalf : θ ≤ 1/2)
    (f g : Space U × Space V) (hf : ‖f‖ ≤ θ) (hg : ‖g‖ ≤ θ) :
    ‖systemRemainder hp hq f (hf.trans hhalf) - systemRemainder hp hq g (hg.trans hhalf)‖ ≤
      max (powerConstant p) (powerConstant q) * θ * ‖f-g‖ := by
  rw [Prod.norm_def]
  apply max_le
  · calc
      _ ≤ powerConstant p * θ * ‖f.2-g.2‖ := remainderField_difference hp hθ hhalf _ _
        ((norm_snd_le f).trans hf) ((norm_snd_le g).trans hg)
      _ ≤ powerConstant p * θ * ‖f-g‖ := mul_le_mul_of_nonneg_left (norm_snd_le (f-g))
        (mul_nonneg (powerConstant_nonneg p) hθ)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ) (norm_nonneg _)
  · calc
      _ ≤ powerConstant q * θ * ‖f.1-g.1‖ := remainderField_difference hq hθ hhalf _ _
        ((norm_fst_le f).trans hf) ((norm_fst_le g).trans hg)
      _ ≤ powerConstant q * θ * ‖f-g‖ := mul_le_mul_of_nonneg_left (norm_fst_le (f-g))
        (mul_nonneg (powerConstant_nonneg q) hθ)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hθ) (norm_nonneg _)

/-- The true off-diagonal power linearization, as a bounded map between the
spatially weighted spaces. This is the zeroth-order part, not the PDE inverse. -/
def systemLinearization (U V : Background α) (p q : ℝ) :
    (Space U × Space V) →L[ℝ] (Space (power V p) × Space (power U q)) :=
  ((coordinateIsometry (power V p)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (p • (coordinateIsometry V).toContinuousLinearEquiv.toContinuousLinearMap)).comp
      (ContinuousLinearMap.snd ℝ (Space U) (Space V)) |>.prod
  (((coordinateIsometry (power U q)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (q • (coordinateIsometry U).toContinuousLinearEquiv.toContinuousLinearMap)).comp
      (ContinuousLinearMap.fst ℝ (Space U) (Space V)))

theorem systemLinearization_physical (U V : Background α) (p q : ℝ)
    (f : Space U × Space V) (x : α) :
    value (systemLinearization U V p q f).1 x = p * (V.value x)^(p-1) * value f.2 x ∧
    value (systemLinearization U V p q f).2 x = q * (U.value x)^(q-1) * value f.1 x := by
  have H (W : Background α) (a : ℝ) (g : Space W) :
      (W.value x)^a * (a * coordinates W g x) = a * (W.value x)^(a-1) * value g x := by
    rw [physical_representation g]
    have P : (W.value x)^(a-1) * W.value x = (W.value x)^a := by
      have A := Real.rpow_add (W.positive x) (a-1) 1
      simpa using A.symm
    calc
      _ = a * ((W.value x)^(a-1) * W.value x) * coordinates W g x := by rw [P]; ring
      _ = _ := by ring
  exact ⟨H V p f.2, H U q f.1⟩

/-- Exact linearization plus remainder in the physical variables of both
components. The coefficients may diverge near the boundary for `p<1`. -/
theorem system_exact_expansion {U V : Background α} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (f : Space U × Space V) (hf : ‖f‖ ≤ 1/2) (x : α) :
    (V.value x + value f.2 x)^p - (V.value x)^p =
      value (systemLinearization U V p q f).1 x + value (systemRemainder hp hq f hf).1 x ∧
    (U.value x + value f.1 x)^q - (U.value x)^q =
      value (systemLinearization U V p q f).2 x + value (systemRemainder hp hq f hf).2 x := by
  rw [(systemLinearization_physical U V p q f x).1,
    (systemLinearization_physical U V p q f x).2,
    (systemRemainder_physical hp hq f hf x).1,
    (systemRemainder_physical hp hq f hf x).2]
  constructor <;> unfold physicalRemainder <;> ring

/-- Bound for the actual singular-coefficient multiplication operator between
its correct source and target weights. -/
theorem systemLinearization_bound (U V : Background α) (p q : ℝ)
    (f : Space U × Space V) :
    ‖systemLinearization U V p q f‖ ≤ max |p| |q| * ‖f‖ := by
  change max ‖ofCoordinates (power V p) (p • coordinates V f.2)‖
    ‖ofCoordinates (power U q) (q • coordinates U f.1)‖ ≤ _
  simp only [norm_ofCoordinates, norm_smul, Real.norm_eq_abs, norm_coordinates]
  apply max_le
  · exact (mul_le_mul_of_nonneg_left (norm_snd_le f) (abs_nonneg p)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (mul_le_mul_of_nonneg_left (norm_fst_le f) (abs_nonneg q)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

namespace DegenerateExample

/-- A bounded interval, excluding its two boundary points. -/
abbrev Interval := Set.Ioo (0 : ℝ) 1

def U : Background Interval where
  value x := x.val * (1-x.val)
  positive x := mul_pos x.property.1 (sub_pos.mpr x.property.2)
  continuous := continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)

def V : Background Interval := power U 2

/-- These weights have no uniform positive lower bound. -/
theorem no_positive_lower_bound (c : ℝ) (hc : 0 < c) :
    ∃ x : Interval, U.value x < c := by
  let t := min (c/2) (1/2 : ℝ)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨⟨t, ht, ht1⟩, ?_⟩
  change t * (1-t) < c
  have htc : t < c := (min_le_left _ _).trans_lt (by linarith)
  nlinarith [sq_nonneg t]

/-- A bounded relative field may oscillate indefinitely as the physical weight
vanishes; continuity of the quotient is only required in the open interval. -/
def oscillation : Functions Interval :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.sin (x.val⁻¹) / 4)
    ((Real.continuous_sin.comp (continuous_subtype_val.inv₀
      (fun x => x.property.1.ne'))).div_const 4)
    (1/4) (fun x => by
      rw [Real.norm_eq_abs, abs_div]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<4)).2
        (Real.abs_sin_le_one _))

def perturbation : Space U × Space V :=
  (ofCoordinates U oscillation,
   ofCoordinates V (BoundedContinuousFunction.const Interval (1/8)))

theorem perturbation_small : ‖perturbation‖ ≤ 1/2 := by
  rw [Prod.norm_def]
  apply max_le
  · rw [show perturbation.1 = ofCoordinates U oscillation from rfl, norm_ofCoordinates]
    apply (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ)≤1/2)).2
    intro x
    change |Real.sin (x.val⁻¹)/4| ≤ 1/2
    rw [abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<4)]
    have H := Real.abs_sin_le_one (x.val⁻¹)
    linarith
  · rw [show perturbation.2 = ofCoordinates V (BoundedContinuousFunction.const Interval (1/8)) from rfl,
      norm_ofCoordinates]
    exact (BoundedContinuousFunction.norm_const_le _).trans (by norm_num)

/-- The fractional Lane--Emden pair has `pq>1`; its spatial remainder belongs to
`V^(3/4) × U^(3/2)` even though both backgrounds degenerate. -/
theorem fractional_pair_expansion (x : Interval) :
    (V.value x + value perturbation.2 x)^(3/4:ℝ) - (V.value x)^(3/4:ℝ) =
      value (systemLinearization U V (3/4) (3/2) perturbation).1 x +
      value (systemRemainder (by norm_num : (0:ℝ)<3/4) (by norm_num : (0:ℝ)<3/2)
        perturbation perturbation_small).1 x ∧
    (U.value x + value perturbation.1 x)^(3/2:ℝ) - (U.value x)^(3/2:ℝ) =
      value (systemLinearization U V (3/4) (3/2) perturbation).2 x +
      value (systemRemainder (by norm_num : (0:ℝ)<3/4) (by norm_num : (0:ℝ)<3/2)
        perturbation perturbation_small).2 x :=
  system_exact_expansion (by norm_num) (by norm_num) perturbation perturbation_small x

/-- Nonzero physical second component at the middle of the interval. -/
theorem nonzero_component :
    value perturbation.2 ⟨1/2, by norm_num, by norm_num⟩ = 1/128 := by
  change ((1/2:ℝ)*(1-1/2))^(2:ℝ) * (1/8) = 1/128
  rw [Real.rpow_two]
  norm_num

end DegenerateExample

end PDELibNextR8.Coupled.SpatialWeight
