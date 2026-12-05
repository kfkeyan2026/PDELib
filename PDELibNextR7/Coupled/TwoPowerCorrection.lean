import PDELibNextR7.Coupled.TwoPowerMap

/-! Original private PDELib R7 continuation. The second exponent is any real
`q>0`, in particular any `q>1`; no polynomial restriction remains. Nonlinear
bounds are derived from the actual power function and the same component-scaled
operator. The four bounded inverse blocks and their physical PDE interpretation
are explicit inputs, not conclusions of this nonlinear construction. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PDELibNextR7.Coupled
open PDELibNextR6.Nonlinear.Sublinear
variable {α : Type*} [TopologicalSpace α]

/-- Banach correction in weighted coordinates; `L` must be the inverse in these
same coordinates in any application to a PDE. -/
theorem exists_unique_two_power {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hθ : 0≤θ) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (L : Pair α →L[ℝ] Pair α) (r : Pair α)
    (hL : ‖L‖*twoPowerConstant q a b*θ≤1/2) (hr : ‖r‖≤θ/2) :
    ∃ v : Pair α, ∃ hv : ‖v‖≤θ,
      v=r+L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv) ∧
      ∀ w : Pair α, ∀ hw : ‖w‖≤θ,
        w=r+L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB w hw) → w=v := by
  have hM : 0≤twoPowerConstant q a b := twoPowerConstant_nonneg q ha
  let S := {v : Pair α | ‖v‖≤θ}
  have closed : IsClosed S := isClosed_le continuous_norm continuous_const
  let : CompleteSpace S := closed.completeSpace_coe
  let : Nonempty S := ⟨⟨0,by simpa [S] using hθ⟩⟩
  let F : S → S := fun v => ⟨r+L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v.val v.property),by
    have A := twoPowerMap_bound hp hp1 hq ha hb hhalfA hhalfB v.val v.property
    have B := L.le_opNorm (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v.val v.property)
    have C : ‖v.val‖^2≤θ^2 := (sq_le_sq₀ (norm_nonneg _) hθ).2 v.property
    have D := norm_add_le r (L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v.val v.property))
    change ‖r+L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v.val v.property)‖≤θ
    have Q := mul_le_mul_of_nonneg_left (A.trans (mul_le_mul_of_nonneg_left C hM)) (norm_nonneg L)
    nlinarith [mul_le_mul_of_nonneg_right hL hθ]⟩
  have CF : ContractingWith (1/2:ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (r+L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v.val v.property))
      (r+L (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB w.val w.property)) ≤
      ↑(1/2:ℝ≥0)*dist v.val w.val
    simp only [dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [add_sub_add_left_eq_sub,←map_sub]
    have A := twoPowerMap_difference hp hp1 hq ha hb hθ hhalfA hhalfB v.val w.val v.property w.property
    refine (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left A (norm_nonneg L)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hL (norm_nonneg (v.val-w.val))]
  let v := CF.fixedPoint F
  have E := CF.fixedPoint_isFixedPt
  refine ⟨v.val,v.property,?_,?_⟩
  · exact (congrArg Subtype.val E).symm
  · intro w hw H
    have W : Function.IsFixedPt F ⟨w,hw⟩ := Subtype.ext H.symm
    exact congrArg Subtype.val (CF.fixedPoint_unique W)

/-- Explicit four-block criterion for the correction, with independent positive
weights. The residual is the already-inverted free term in original relative
coordinates; its two bounds are scaled separately. -/
theorem exists_unique_two_power_blocks {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hθ : 0≤θ) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (A B C D : Functions α →L[ℝ] Functions α) (r : Pair α)
    (hrow : max (‖A‖+(b/a)*‖B‖) ((a/b)*‖C‖+‖D‖)*twoPowerConstant q a b*θ≤1/2)
    (hr1 : ‖r.1‖≤a*θ/2) (hr2 : ‖r.2‖≤b*θ/2) :
    ∃ v : Pair α, ∃ hv : ‖v‖≤θ,
      v=(a⁻¹ • r.1,b⁻¹ • r.2)+weightedBlocks A B C D a b
        (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv) ∧
      ∀ w : Pair α, ∀ hw : ‖w‖≤θ,
        w=(a⁻¹ • r.1,b⁻¹ • r.2)+weightedBlocks A B C D a b
          (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB w hw) → w=v := by
  apply exists_unique_two_power hp hp1 hq ha hb hθ hhalfA hhalfB
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (weightedBlocks_bound A B C D ha hb)
        (twoPowerConstant_nonneg q ha)) hθ).trans hrow
  · rw [Prod.norm_def]
    apply max_le
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      calc
        _ ≤ a⁻¹*(a*θ/2) := mul_le_mul_of_nonneg_left hr1 (inv_nonneg.mpr ha.le)
        _ = _ := by field_simp
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
      calc
        _ ≤ b⁻¹*(b*θ/2) := mul_le_mul_of_nonneg_left hr2 (inv_nonneg.mpr hb.le)
        _ = _ := by field_simp

/-- The fixed-point equation gives the original four-block nonlinear correction
equation after unscaling. Thus the component weights are a genuine change of norm,
not a change of the mathematical equation. -/
theorem two_power_correction_unscaled {p q a b θ : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hhalfA : a*θ≤1/2) (hhalfB : b*θ≤1/2)
    (A B C D : Functions α →L[ℝ] Functions α) (r v : Pair α) (hv : ‖v‖≤θ)
    (H : v=(a⁻¹ • r.1,b⁻¹ • r.2)+weightedBlocks A B C D a b
      (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv)) :
    rescale a b v = r+blocks A B C D
      (relativeMap hp hp1 (a • v.1) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        exact (mul_le_mul_of_nonneg_left ((norm_fst_le v).trans hv) ha.le).trans hhalfA),
       generalMap hq (b • v.2) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
        exact (mul_le_mul_of_nonneg_left ((norm_snd_le v).trans hv) hb.le).trans hhalfB)) := by
  have Q := congrArg (rescale a b) H
  rw [rescale_add,rescale_inverse ha.ne' hb.ne'] at Q
  have E : rescale a b (weightedBlocks A B C D a b
      (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv)) =
    blocks A B C D (rescale a b (twoPowerMap hp hp1 hq ha hb hhalfA hhalfB v hv)) :=
    weightedBlocks_conjugacy A B C D ha.ne' hb.ne' _
  rw [E,rescale_twoPowerMap] at Q
  exact Q

end PDELibNextR7.Coupled
