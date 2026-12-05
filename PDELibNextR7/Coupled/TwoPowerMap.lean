import PDELibNextR7.Coupled.GeneralPowerRemainder

/-! Original private PDELib R7 proofs. Two arbitrary distinct positive powers are
allowed with `0<p<1`; in particular the second exponent may be any real `q>1`.
The sublinear constant 1 is reused from R6, while the other component uses the
explicit second-derivative constant. Both physical backgrounds may vanish. -/
noncomputable section
open Real Set
namespace PDELibNextR7.Coupled
open PDELibNextR6.Nonlinear.Sublinear
variable {α : Type*} [TopologicalSpace α]

def twoPowerConstant (q a b : ℝ) : ℝ := max a (b*powerConstant q)

theorem twoPowerConstant_nonneg (q : ℝ) {a b : ℝ} (ha : 0<a) :
    0≤twoPowerConstant q a b := ha.le.trans (le_max_left _ _)

/-- The pair of Taylor remainders after component scaling. -/
def twoPowerMap {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (v : Pair α) (hv : ‖v‖≤θ) : Pair α :=
  (scaledPower hp hp1 ha hhalfA v.1 ((norm_fst_le v).trans hv),
   scaledGeneral hq hb hhalfB v.2 ((norm_snd_le v).trans hv))

theorem twoPowerMap_bound {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (v : Pair α) (hv : ‖v‖≤θ) :
    ‖twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv‖≤twoPowerConstant q a b*‖v‖^2 := by
  change max ‖scaledPower hp hp1 ha hhalfA v.1 ((norm_fst_le v).trans hv)‖
    ‖scaledGeneral hq hb hhalfB v.2 ((norm_snd_le v).trans hv)‖ ≤ _
  apply max_le
  · calc
      _ ≤ a*‖v.1‖^2 := scaledPower_bound hp hp1 ha hhalfA v.1 ((norm_fst_le v).trans hv)
      _ ≤ a*‖v‖^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le v)) ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · calc
      _ ≤ b*powerConstant q*‖v.2‖^2 := scaledGeneral_bound hq hb hhalfB v.2 ((norm_snd_le v).trans hv)
      _ ≤ b*powerConstant q*‖v‖^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le v))
        (mul_nonneg hb.le (powerConstant_nonneg q))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem twoPowerMap_difference {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hθ : 0≤θ) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (v w : Pair α) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv-
      twoPowerMap hp hp1 hq ha hb hhalfA hhalfB w hw‖≤
      twoPowerConstant q a b*θ*‖v-w‖ := by
  change max ‖scaledPower hp hp1 ha hhalfA v.1 ((norm_fst_le v).trans hv)-
      scaledPower hp hp1 ha hhalfA w.1 ((norm_fst_le w).trans hw)‖
    ‖scaledGeneral hq hb hhalfB v.2 ((norm_snd_le v).trans hv)-
      scaledGeneral hq hb hhalfB w.2 ((norm_snd_le w).trans hw)‖ ≤ _
  apply max_le
  · calc
      _ ≤ a*θ*‖v.1-w.1‖ := scaledPower_difference hp hp1 ha hθ hhalfA v.1 w.1
        ((norm_fst_le v).trans hv) ((norm_fst_le w).trans hw)
      _ ≤ a*θ*‖v-w‖ := mul_le_mul_of_nonneg_left (norm_fst_le (v-w)) (mul_nonneg ha.le hθ)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hθ
  · calc
      _ ≤ b*powerConstant q*θ*‖v.2-w.2‖ := scaledGeneral_difference hq hb hθ hhalfB v.2 w.2
        ((norm_snd_le v).trans hv) ((norm_snd_le w).trans hw)
      _ ≤ b*powerConstant q*θ*‖v-w‖ := mul_le_mul_of_nonneg_left (norm_snd_le (v-w))
        (mul_nonneg (mul_nonneg hb.le (powerConstant_nonneg q)) hθ)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hθ

/-- Both components have their actual physical real-power residuals, including
background zeros. This is not an assertion of ordinary differentiability at zero. -/
theorem twoPowerMap_physical {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (U V : α → ℝ) (hU : ∀ x,0≤U x) (hV : ∀ x,0≤V x)
    (v : Pair α) (hv : ‖v‖≤θ) (x : α) :
    physicalRemainder p (U x) (U x*(a*v.1 x)) =
      (U x)^p*a*(twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv).1 x ∧
    physicalRemainder q (V x) (V x*(b*v.2 x)) =
      (V x)^q*b*(twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv).2 x := by
  constructor
  · have Av : |a*v.1 x|≤1/2 := by
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (((v.1).norm_coe_le_norm x).trans
        ((norm_fst_le v).trans hv)) ha.le).trans hhalfA
    rw [physical_normalization hp (hU x) Av]
    change _ = (U x)^p*a*(a⁻¹*remainder p (a*v.1 x))
    field_simp
  · have Av : |b*v.2 x|≤1/2 := by
      rw [abs_mul,abs_of_pos hb]
      exact (mul_le_mul_of_nonneg_left (((v.2).norm_coe_le_norm x).trans
        ((norm_snd_le v).trans hv)) hb.le).trans hhalfB
    rw [physical_normalization hq (hV x) Av]
    change _ = (V x)^q*b*(b⁻¹*remainder q (b*v.2 x))
    field_simp

/-- Exact return to the original relative variables in both components. -/
theorem rescale_twoPowerMap {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (v : Pair α) (hv : ‖v‖≤θ) :
    rescale a b (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv) =
      (relativeMap hp hp1 (a • v.1) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        exact (mul_le_mul_of_nonneg_left ((norm_fst_le v).trans hv) ha.le).trans hhalfA),
      generalMap hq (b • v.2) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
        exact (mul_le_mul_of_nonneg_left ((norm_snd_le v).trans hv) hb.le).trans hhalfB)) := by
  apply Prod.ext
  · simp only [rescale,twoPowerMap,scaledPower,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  · simp only [rescale,twoPowerMap,scaledGeneral,smul_smul,mul_inv_cancel₀ hb.ne',one_smul]

end PDELibNextR7.Coupled
