module
public import PDELibNextR2.Variational.PathDeformation

/-! # Descent of a Hilbert-space energy along a compact family
The variation is computed from the actual Fréchet derivative. It vanishes
below the given endpoint level and has pointwise norm at most one. -/
@[expose] public noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PDELib.Variational.PathDeformation
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem gradient_variation (J : H → ℝ) (hJ : ContDiff ℝ 1 J) (γ : X → H)
    (hγ : Continuous γ) {M A c : ℝ} (hAM : A < M) (hc : 0 < c)
    (hmax : ∀ t, J (γ t) ≤ M) (hpeak : ∀ t, J (γ t) = M → c < ‖fderiv ℝ J (γ t)‖) :
    ∃ V : X → H, Continuous V ∧ (∀ t, ‖V t‖ ≤ 1) ∧
      (∀ t, J (γ t) ≤ A → V t = 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, J (γ t + s • V t) + c*s ≤ M := by
  let g (t : X) := gradient J (γ t)
  have hg : Continuous g := (toDual ℝ H).symm.continuous.comp ((hJ.continuous_fderiv one_ne_zero).comp hγ)
  have hnorm (t : X) : ‖g t‖ = ‖fderiv ℝ J (γ t)‖ := (toDual ℝ H).symm.norm_map _
  let a (t : X) := max 0 (J (γ t)-A) / (M-A)
  have hma : 0 < M-A := sub_pos.mpr hAM
  have ha : Continuous a := (continuous_const.max ((hJ.continuous.comp hγ).sub continuous_const)).div_const _
  have hapos (t : X) : 0 ≤ a t := div_nonneg (le_max_left ..) hma.le
  have hau (t : X) : a t ≤ 1 := (div_le_one hma).mpr (max_le hma.le (sub_le_sub_right (hmax t) A))
  let b (t : X) := max c ‖g t‖
  have hb : Continuous b := continuous_const.max hg.norm
  have hbpos (t : X) : 0 < b t := hc.trans_le (le_max_left ..)
  let V (t : X) := (-(a t / b t)) • g t
  have hV : Continuous V := (ha.div hb (fun t => (hbpos t).ne')).neg.smul hg
  have hVn (t : X) : ‖V t‖ ≤ 1 := by
    change ‖(-(a t / b t)) • g t‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg (hapos t) (hbpos t).le)]
    calc
      _ ≤ (a t / b t) * b t := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (hapos t) (hbpos t).le)
      _ = a t := div_mul_cancel₀ _ (hbpos t).ne'
      _ ≤ 1 := hau t
  refine ⟨V,hV,hVn,?_,uniform_descent J hJ hγ hV hmax ?_⟩
  · intro t ht
    simp [V,a,max_eq_left (sub_nonpos.mpr ht)]
  · intro t ht
    have hp : c < ‖g t‖ := hnorm t ▸ hpeak t ht
    have hgt : ‖g t‖ ≠ 0 := (hc.trans hp).ne'
    have hat : a t = 1 := by simp [a,ht,max_eq_right hma.le,hma.ne']
    have hbt : b t = ‖g t‖ := max_eq_right hp.le
    rw [← inner_gradient_left]
    change inner ℝ (g t) ((-(a t / b t)) • g t) < -c
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hat,hbt]
    have ha' : -(1/‖g t‖)*‖g t‖^2 = -‖g t‖ := by field_simp
    rw [ha']
    linarith

end PDELib.Variational.PathDeformation
