module
public import PDELibNextR2.Variational.MountainPassPaths
public import PDELibNextR2.Variational.GradientVariation

/-! # An almost critical point at an actual path maximum
If every maximizing point had large derivative, the same fixed-endpoint path
could be varied to contradict its Ekeland variational inequality. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace PDELib.Variational.MountainPassPaths
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem peak_small (J : H → ℝ) (hJ : ContDiff ℝ 1 J) {a b : H} (γ : Paths a b) {slope : ℝ}
    (hs : 0 < slope) (hgap : max (J a) (J b) < height J γ)
    (hvar : ∀ η : Paths a b, η ≠ γ → height J γ < height J η + slope * dist γ η) :
    ∃ t : unitInterval, J (γ.val t) = height J γ ∧ ‖fderiv ℝ J (γ.val t)‖ ≤ 2*slope := by
  by_contra hfalse
  push Not at hfalse
  obtain ⟨V,hV,hbnd,hend,hdown⟩ := PathDeformation.gradient_variation J hJ γ.val
    γ.val.continuous hgap (mul_pos (by norm_num : (0:ℝ)<2) hs)
    (le_height J hJ.continuous γ) hfalse
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hspos,hlow⟩ := (hpos.and hdown).exists
  change 0 < s at hspos
  have hv0 : V 0 = 0 := hend 0 (by rw [γ.property.1]; exact le_max_left _ _)
  have hv1 : V 1 = 0 := hend 1 (by rw [γ.property.2]; exact le_max_right _ _)
  let η : Paths a b := ⟨⟨fun t => γ.val t + s • V t,γ.val.continuous.add (hV.const_smul s)⟩,
    by simp [hv0,γ.property.1],by simp [hv1,γ.property.2]⟩
  have hdist : dist γ η ≤ s := by
    apply (dist_le_iff γ η).mpr
    intro t
    change dist (γ.val t) (γ.val t+s • V t) ≤ s
    rw [dist_eq_norm]
    simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,abs_of_pos hspos]
    simpa using mul_le_mul_of_nonneg_left (hbnd t) hspos.le
  obtain ⟨t,ht⟩ := exists_height J hJ.continuous η
  have hheight : height J η + 2*slope*s ≤ height J γ := ht ▸ hlow t
  have hne : η ≠ γ := by
    intro he
    rw [he] at hheight
    linarith [mul_pos hs hspos]
  linarith [hvar η hne,mul_le_mul_of_nonneg_left hdist hs.le,mul_pos hs hspos]

end PDELib.Variational.MountainPassPaths
