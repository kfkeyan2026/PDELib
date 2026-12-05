import PDELibNextR6.Nonlinear.WeightedMap
import PDELibNextR7.Coupled.BlockBounds

/-! Original private PDELib R7 proofs. The first exponent is any `0<p<1`;
the second is 2, so this includes unequal Lane–Emden exponent pairs with `p*q>1`.
The scalar sublinear estimates are reused from the verified R6 source, credited
there to mathlib's real-power and mean-value APIs. Component scales are positive;
the physical backgrounds may vanish. These are nonlinear estimates, not a claim
that a concentrating PDE inverse preserves the required relative weights. -/
noncomputable section
open Real Set
namespace PDELibNextR7.Coupled
open PDELibNextR6.Nonlinear.Sublinear
variable {α : Type*} [TopologicalSpace α]

abbrev Functions (α : Type*) [TopologicalSpace α] := BoundedContinuousFunction α ℝ
abbrev Pair (α : Type*) [TopologicalSpace α] := Functions α × Functions α

/-- The exact remainder for the exponent 2. -/
def squareMap (v : Functions α) : Functions α := v*v

@[simp] theorem squareMap_apply (v : Functions α) (x : α) : squareMap v x=(v x)^2 := by
  simp [squareMap,pow_two]

theorem squareMap_bound (v : Functions α) : ‖squareMap v‖≤‖v‖^2 := by
  simpa [squareMap,pow_two] using norm_mul_le v v

theorem squareMap_difference {θ : ℝ} (v w : Functions α)
    (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖squareMap v-squareMap w‖≤2*θ*‖v-w‖ := by
  have H : squareMap v-squareMap w=(v-w)*v+w*(v-w) := by unfold squareMap;ring
  rw [H]
  calc
    _ ≤ ‖(v-w)*v‖+‖w*(v-w)‖ := norm_add_le _ _
    _ ≤ ‖v-w‖*‖v‖+‖w‖*‖v-w‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := by nlinarith [norm_nonneg (v-w)]

/-- Rescaled scalar sublinear remainder; the correction is `a*v`. -/
def scaledPower {p a θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hhalf : a*θ≤1/2) (v : Functions α) (hv : ‖v‖≤θ) : Functions α :=
  a⁻¹ • relativeMap hp hp1 (a • v) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hv ha.le).trans hhalf)

@[simp] theorem scaledPower_apply {p a θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hhalf : a*θ≤1/2) (v : Functions α) (hv : ‖v‖≤θ) (x : α) :
    scaledPower hp hp1 ha hhalf v hv x = a⁻¹*remainder p (a*v x) := rfl

theorem scaledPower_bound {p a θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hhalf : a*θ≤1/2) (v : Functions α) (hv : ‖v‖≤θ) :
    ‖scaledPower hp hp1 ha hhalf v hv‖≤a*‖v‖^2 := by
  unfold scaledPower
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  calc
    _ ≤ a⁻¹*‖a • v‖^2 := mul_le_mul_of_nonneg_left (relativeMap_quadratic hp hp1 _ _) (inv_nonneg.mpr ha.le)
    _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha];field_simp

theorem scaledPower_difference {p a θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hθ : 0≤θ) (hhalf : a*θ≤1/2) (v w : Functions α) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖scaledPower hp hp1 ha hhalf v hv-scaledPower hp hp1 ha hhalf w hw‖≤a*θ*‖v-w‖ := by
  have Av : ‖a • v‖≤a*θ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha];gcongr
  have Aw : ‖a • w‖≤a*θ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha];gcongr
  have H := relativeMap_difference hp hp1 (mul_nonneg ha.le hθ) hhalf (a • v) (a • w) Av Aw
  unfold scaledPower
  rw [←smul_sub (a⁻¹) (relativeMap hp hp1 (a • v) (Av.trans hhalf)) (relativeMap hp hp1 (a • w) (Aw.trans hhalf)),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  calc
    _ ≤ a⁻¹*(a*θ*‖a • v-a • w‖) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ha.le)
    _ = _ := by rw [←smul_sub a v w,norm_smul,Real.norm_eq_abs,abs_of_pos ha];field_simp

/-- Nonlinear remainder in the weighted coordinates `(a*x₁,b*x₂)`. -/
def mixedMap {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hhalf : a*θ≤1/2) (v : Pair α) (hv : ‖v‖≤θ) : Pair α :=
  (scaledPower hp hp1 ha hhalf v.1 ((norm_fst_le v).trans hv),b • squareMap v.2)

theorem mixedMap_bound {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a) (hb : 0<b)
    (hhalf : a*θ≤1/2) (v : Pair α) (hv : ‖v‖≤θ) :
    ‖mixedMap (b:=b) hp hp1 ha hhalf v hv‖≤max a b*‖v‖^2 := by
  change max ‖scaledPower hp hp1 ha hhalf v.1 ((norm_fst_le v).trans hv)‖
    ‖b • squareMap v.2‖ ≤ max a b*‖v‖^2
  apply max_le
  · calc
      _ ≤ a*‖v.1‖^2 := scaledPower_bound hp hp1 ha hhalf v.1 ((norm_fst_le v).trans hv)
      _ ≤ a*‖v‖^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le v)) ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    calc
      _ ≤ b*‖v.2‖^2 := mul_le_mul_of_nonneg_left (squareMap_bound _) hb.le
      _ ≤ b*‖v‖^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le v)) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem mixedMap_difference {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a) (hb : 0<b)
    (hθ : 0≤θ) (hhalf : a*θ≤1/2) (v w : Pair α) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖mixedMap (b:=b) hp hp1 ha hhalf v hv-mixedMap (b:=b) hp hp1 ha hhalf w hw‖≤
      2*max a b*θ*‖v-w‖ := by
  change max ‖scaledPower hp hp1 ha hhalf v.1 ((norm_fst_le v).trans hv)-
      scaledPower hp hp1 ha hhalf w.1 ((norm_fst_le w).trans hw)‖
    ‖b • squareMap v.2-b • squareMap w.2‖ ≤ 2*max a b*θ*‖v-w‖
  apply max_le
  · have H := scaledPower_difference hp hp1 ha hθ hhalf v.1 w.1
      ((norm_fst_le v).trans hv) ((norm_fst_le w).trans hw)
    have E : ‖v.1-w.1‖≤‖v-w‖ := norm_fst_le (v-w)
    have M : 0≤max a b := ha.le.trans (le_max_left _ _)
    calc
      _ ≤ a*θ*‖v.1-w.1‖ := H
      _ ≤ a*θ*‖v-w‖ := mul_le_mul_of_nonneg_left E (mul_nonneg ha.le hθ)
      _ ≤ _ := by nlinarith [mul_nonneg hθ (norm_nonneg (v-w)),le_max_left a b]
  · rw [←smul_sub b (squareMap v.2) (squareMap w.2),norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    have H := squareMap_difference v.2 w.2 ((norm_snd_le v).trans hv) ((norm_snd_le w).trans hw)
    have E : ‖v.2-w.2‖≤‖v-w‖ := norm_snd_le (v-w)
    calc
      _ ≤ b*(2*θ*‖v.2-w.2‖) := mul_le_mul_of_nonneg_left H hb.le
      _ ≤ b*(2*θ*‖v-w‖) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hθ (norm_nonneg (v-w)),le_max_right a b]

/-- Unscaling gives exactly the two nonlinear remainders of the original
relative variables; the second exponent is the real value 2. -/
theorem mixedMap_physical {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hhalf : a*θ≤1/2) (U V : α → ℝ) (hU : ∀ x,0≤U x)
    (v : Pair α) (hv : ‖v‖≤θ) (x : α) :
    physicalRemainder p (U x) (U x*(a*v.1 x)) =
      (U x)^p*a*(mixedMap (b:=b) hp hp1 ha hhalf v hv).1 x ∧
    (V x+V x*(b*v.2 x))^2-(V x)^2-2*V x*(V x*(b*v.2 x)) =
      (V x)^2*b*(mixedMap (b:=b) hp hp1 ha hhalf v hv).2 x := by
  constructor
  · have Av : |a*v.1 x|≤1/2 := by
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (((v.1).norm_coe_le_norm x).trans ((norm_fst_le v).trans hv)) ha.le).trans hhalf
    rw [physical_normalization hp (hU x) Av]
    change _ = (U x)^p*a*(a⁻¹*remainder p (a*v.1 x))
    field_simp
  · simp only [mixedMap,smul_apply,smul_eq_mul,squareMap_apply]
    ring

/-- Returns to the original two relative perturbations. -/
def rescale (a b : ℝ) (v : Pair α) : Pair α := (a • v.1,b • v.2)

theorem rescale_add (a b : ℝ) (v w : Pair α) :
    rescale a b (v+w)=rescale a b v+rescale a b w := by
  simp only [rescale,Prod.fst_add,Prod.snd_add,smul_add,Prod.mk_add_mk]

theorem rescale_inverse {a b : ℝ} (ha : a≠0) (hb : b≠0) (r : Pair α) :
    rescale a b (a⁻¹ • r.1,b⁻¹ • r.2)=r := by
  simp [rescale,smul_smul,mul_inv_cancel₀ ha,mul_inv_cancel₀ hb]

theorem rescale_mixedMap {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (hhalf : a*θ≤1/2) (v : Pair α) (hv : ‖v‖≤θ) :
    rescale a b (mixedMap (b:=b) hp hp1 ha hhalf v hv) =
      (relativeMap hp hp1 (a • v.1) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        exact (mul_le_mul_of_nonneg_left ((norm_fst_le v).trans hv) ha.le).trans hhalf),
      squareMap (b • v.2)) := by
  apply Prod.ext
  · simp only [rescale,mixedMap,scaledPower,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  · ext x
    simp only [rescale,mixedMap,smul_apply,smul_eq_mul,squareMap_apply]
    ring

end PDELibNextR7.Coupled
