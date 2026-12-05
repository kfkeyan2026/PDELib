import PDELibNextR8.Bubble.TranslationHalfLine

/-!
# Characterization of the translation half-line inverse

Original private PDELib proof, 2026. Actual Wronskian limits select the regular
inner solution. This theorem identifies the constructed improper integral with
any classical channel solution satisfying those explicit endpoint conditions;
it does not replace the separate Cartesian centre regularity obligation.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
namespace PDELibNextR8.TranslationHalfLine
open PDELibBubble.Jacobi (p)
open PDELibNextR7.TranslationGreen

def wMoment (v v' : ℝ → ℝ) (t : ℝ) := w t*v' t-dw t*v t
def hMoment (v v' : ℝ → ℝ) (t : ℝ) := h t*v' t-dh t*v t

theorem wMoment_deriv {v v' g : ℝ → ℝ} {t : ℝ}
    (D : HasDerivAt v (v' t) t)
    (DD : HasDerivAt v' ((1-2*p t)*v t+g t) t) :
    HasDerivAt (wMoment v v') (w t*g t) t := by
  convert ((w_deriv t).mul DD).sub ((dw_deriv t).mul D) using 1
  · rfl
  · ring

theorem hMoment_deriv {v v' g : ℝ → ℝ} {t : ℝ}
    (D : HasDerivAt v (v' t) t)
    (DD : HasDerivAt v' ((1-2*p t)*v t+g t) t) :
    HasDerivAt (hMoment v v') (h t*g t) t := by
  convert ((h_deriv t).mul DD).sub ((dh_deriv t).mul D) using 1
  · rfl
  · ring

theorem recover_from_moments (v v' : ℝ → ℝ) (t : ℝ) :
    h t*wMoment v v' t-w t*hMoment v v' t=v t := by
  unfold wMoment hMoment
  linear_combination v t*wronskian t

/-- Regular endpoint data identify the genuinely convergent improper Green
solution. The constant `b` is the allowed regular homogeneous coefficient. -/
theorem center_eq_of_wronskian_limits {T t b : ℝ} (ht : t≤T)
    {v v' g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T))
    (D : ∀ s≤T, HasDerivAt v (v' s) s)
    (DD : ∀ s≤T, HasDerivAt v' ((1-2*p s)*v s+g s) s)
    (W : Tendsto (wMoment v v') atBot (𝓝 0))
    (H : Tendsto (hMoment v v') atBot (𝓝 b)) :
    center T g t=v t+b*w t := by
  obtain ⟨iw,ih⟩ := moment_integrable hg hi
  have A : total t (w*g)=wMoment v v' t := by
    simpa [total] using integral_Iic_of_hasDerivAt_of_tendsto'
      (fun s hs => wMoment_deriv (D s (hs.trans ht)) (DD s (hs.trans ht)))
      (iw.mono_set (Iic_subset_Iic.mpr ht)) W
  have B : total t (h*g)=hMoment v v' t-b := by
    exact integral_Iic_of_hasDerivAt_of_tendsto'
      (fun s hs => hMoment_deriv (D s (hs.trans ht)) (DD s (hs.trans ht)))
      (ih.mono_set (Iic_subset_Iic.mpr ht)) H
  rw [center_eq_improper ht hg hi,A,B]
  linear_combination recover_from_moments v v' t

/-- Exact uniqueness/identification after imposing the outer Dirichlet value.
Neither the inverse nor its existence is an input. -/
theorem inverse_eq_of_wronskian_limits {T t b : ℝ} (ht : t≤T)
    {v v' g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T))
    (D : ∀ s≤T, HasDerivAt v (v' s) s)
    (DD : ∀ s≤T, HasDerivAt v' ((1-2*p s)*v s+g s) s)
    (W : Tendsto (wMoment v v') atBot (𝓝 0))
    (H : Tendsto (hMoment v v') atBot (𝓝 b))
    (boundary : v T=0) : inverse T g t=v t := by
  have E := center_eq_of_wronskian_limits ht hg hi D DD W H
  have B := center_eq_of_wronskian_limits (t:=T) le_rfl hg hi D DD W H
  rw [boundary,zero_add] at B
  unfold inverse
  rw [E,B]
  field_simp [(w_pos T).ne']
  ring

end PDELibNextR8.TranslationHalfLine
