import PDELibNextR7.Coupled.MixedRemainder

/-! Original private PDELib R7 proofs. A complete nonlinear correction theorem for
a mixed sublinear/quadratic pair, with four supplied bounded inverse blocks and
explicit component weights. Nonlinear invariance and contractivity are derived,
not premises. Establishing these blocks for the actual concentrating differential
operator remains a separate analytic obligation. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PDELibNextR7.Coupled
open PDELibNextR6.Nonlinear.Sublinear
variable {α : Type*} [TopologicalSpace α]

/-- Banach correction in weighted coordinates; `L` must be the inverse in these
same coordinates in any application to a PDE. -/
theorem exists_unique_mixed {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1)
    (ha : 0<a) (hb : 0<b) (hθ : 0≤θ) (hhalf : a*θ≤1/2)
    (L : Pair α →L[ℝ] Pair α) (r : Pair α)
    (hL : ‖L‖*max a b*θ≤1/4) (hr : ‖r‖≤θ/2) :
    ∃ v : Pair α, ∃ hv : ‖v‖≤θ,
      v=r+L (mixedMap (b:=b) hp hp1 ha hhalf v hv) ∧
      ∀ w : Pair α, ∀ hw : ‖w‖≤θ,
        w=r+L (mixedMap (b:=b) hp hp1 ha hhalf w hw) → w=v := by
  have hM : 0≤max a b := ha.le.trans (le_max_left _ _)
  let S := {v : Pair α | ‖v‖≤θ}
  have closed : IsClosed S := isClosed_le continuous_norm continuous_const
  let : CompleteSpace S := closed.completeSpace_coe
  let : Nonempty S := ⟨⟨0,by simpa [S] using hθ⟩⟩
  let F : S → S := fun v => ⟨r+L (mixedMap (b:=b) hp hp1 ha hhalf v.val v.property),by
    have A := mixedMap_bound (b:=b) hp hp1 ha hb hhalf v.val v.property
    have B := L.le_opNorm (mixedMap (b:=b) hp hp1 ha hhalf v.val v.property)
    have C : ‖v.val‖^2≤θ^2 := (sq_le_sq₀ (norm_nonneg _) hθ).2 v.property
    have D := norm_add_le r (L (mixedMap (b:=b) hp hp1 ha hhalf v.val v.property))
    change ‖r+L (mixedMap (b:=b) hp hp1 ha hhalf v.val v.property)‖≤θ
    have Q := mul_le_mul_of_nonneg_left (A.trans (mul_le_mul_of_nonneg_left C hM)) (norm_nonneg L)
    nlinarith [mul_le_mul_of_nonneg_right hL hθ]⟩
  have CF : ContractingWith (1/2:ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (r+L (mixedMap (b:=b) hp hp1 ha hhalf v.val v.property))
      (r+L (mixedMap (b:=b) hp hp1 ha hhalf w.val w.property)) ≤
      ↑(1/2:ℝ≥0)*dist v.val w.val
    simp only [dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [add_sub_add_left_eq_sub,←map_sub]
    have A := mixedMap_difference (b:=b) hp hp1 ha hb hθ hhalf v.val w.val v.property w.property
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
theorem exists_unique_four_blocks {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1)
    (ha : 0<a) (hb : 0<b) (hθ : 0≤θ) (hhalf : a*θ≤1/2)
    (A B C D : Functions α →L[ℝ] Functions α) (r : Pair α)
    (hrow : max (‖A‖+(b/a)*‖B‖) ((a/b)*‖C‖+‖D‖)*max a b*θ≤1/4)
    (hr1 : ‖r.1‖≤a*θ/2) (hr2 : ‖r.2‖≤b*θ/2) :
    ∃ v : Pair α, ∃ hv : ‖v‖≤θ,
      v=(a⁻¹ • r.1,b⁻¹ • r.2)+weightedBlocks A B C D a b
        (mixedMap (b:=b) hp hp1 ha hhalf v hv) ∧
      ∀ w : Pair α, ∀ hw : ‖w‖≤θ,
        w=(a⁻¹ • r.1,b⁻¹ • r.2)+weightedBlocks A B C D a b
          (mixedMap (b:=b) hp hp1 ha hhalf w hw) → w=v := by
  apply exists_unique_mixed hp hp1 ha hb hθ hhalf
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (weightedBlocks_bound A B C D ha hb)
        (ha.le.trans (le_max_left _ _))) hθ).trans hrow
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
theorem correction_unscaled {p a b θ : ℝ} (hp : 0<p) (hp1 : p<1)
    (ha : 0<a) (hb : 0<b) (hhalf : a*θ≤1/2)
    (A B C D : Functions α →L[ℝ] Functions α) (r v : Pair α) (hv : ‖v‖≤θ)
    (H : v=(a⁻¹ • r.1,b⁻¹ • r.2)+weightedBlocks A B C D a b
      (mixedMap (b:=b) hp hp1 ha hhalf v hv)) :
    rescale a b v = r+blocks A B C D
      (relativeMap hp hp1 (a • v.1) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        exact (mul_le_mul_of_nonneg_left ((norm_fst_le v).trans hv) ha.le).trans hhalf),
       squareMap (b • v.2)) := by
  have Q := congrArg (rescale a b) H
  rw [rescale_add,rescale_inverse ha.ne' hb.ne'] at Q
  have E : rescale a b (weightedBlocks A B C D a b
      (mixedMap (b:=b) hp hp1 ha hhalf v hv)) =
    blocks A B C D (rescale a b (mixedMap (b:=b) hp hp1 ha hhalf v hv)) :=
    weightedBlocks_conjugacy A B C D ha.ne' hb.ne' _
  rw [E,rescale_mixedMap] at Q
  exact Q

end PDELibNextR7.Coupled
