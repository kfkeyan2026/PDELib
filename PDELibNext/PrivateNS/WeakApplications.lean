module

public import PDELibNext.PrivateNS.IntervalRepresentative
public import PDELibNext.PrivateNS.ZeroGradientSix
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! # Weak derivatives at the endpoints
Absolute-continuous representatives on an interval and uniqueness of the
velocity field determined by all three weak spatial derivatives on ℝ³.
Personal research integration of the two original arguments cited in the imports. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff
namespace PDELib.PrivateNS.WeakProfile

/-- Standard positive weak-derivative convention. Integrability at the left
endpoint permits a primitive based at that endpoint even though the interval is open. -/
theorem intervalRepresentative {a b : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (ha : IntegrableOn a (Ioo l r)) (hb : IntegrableOn b (Ioo l r))
    (hab : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo l r →
      ∫ t, deriv θ t * a t = -(∫ t, θ t * b t)) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo l r)), a t = c + ∫ τ in l..t, b τ := by
  obtain ⟨c, hc⟩ := constOfWeakDeriv_holds a (fun t => -b t) l r hlr ha hb.neg
    (fun θ hθ hθc hθs => by simpa only [mul_neg, integral_neg] using hab θ hθ hθc hθs)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with t ht
  simpa only [intervalIntegral.integral_neg, sub_neg_eq_add] using ht

/-- The weak solution has an absolutely continuous representative on the *closed*
interval, with endpoint increment equal to the integral of its derivative. -/
theorem exists_ac_trace {a b : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (ha : IntegrableOn a (Ioo l r)) (hb : IntegrableOn b (Ioo l r))
    (hab : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo l r →
      ∫ t, deriv θ t * a t = -(∫ t, θ t * b t)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F l r ∧
      a =ᵐ[volume.restrict (Ioo l r)] F ∧ F r - F l = ∫ t in l..r, b t := by
  obtain ⟨c,hc⟩ := intervalRepresentative hlr ha hb hab
  have hi : IntervalIntegrable b volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hb)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) l r :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨fun t => c + ∫ s in l..t, b s, hconst.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc), hc, ?_⟩
  simp

/-- Two L⁶ vector fields on the full Euclidean space agree almost everywhere
if every derivative pairs equally with every smooth compact scalar test. -/
theorem eq_of_eq_weak_partials {f g : Space → Space}
    (hf : MemLp f 6 volume) (hg : MemLp g 6 volume)
    (h : ∀ φ : Space → ℝ, IsTestFunction φ → ∀ j : Fin 3,
      (∫ y, fderiv ℝ φ y (unitVector j) • f y) =
      ∫ y, fderiv ℝ φ y (unitVector j) • g y) :
    f =ᵐ[volume] g := by
  have hi (v : Space → Space) (hv : MemLp v 6 volume) (φ : Space → ℝ)
      (hφ : IsTestFunction φ) (j : Fin 3) :
      Integrable (fun y => (fderiv ℝ φ y (unitVector j)) • v y) := by
    have hd : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hk : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      hφ.2.fderiv_apply ℝ _
    exact (hv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd hk
  have hz := zeroGradientSix_holds (fun y => f y - g y) (hf.sub hg) (by
    intro φ hφ j
    simp_rw [smul_sub]
    rw [integral_sub (hi f hf φ hφ j) (hi g hg φ hφ j), h φ hφ j, sub_self])
  filter_upwards [hz] with y hy
  exact sub_eq_zero.mp hy

end PDELib.PrivateNS.WeakProfile
