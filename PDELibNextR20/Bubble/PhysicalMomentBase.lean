import PDELibNextR13.Bubble.PolarArea
import PDELibNextR19.Bubble.ClassicalFourierCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Actual area moments of arbitrary continuous physical functions

Original private PDELib R20 proofs by OpenAI Codex, 2026. Reuses the recorded
R13 logarithmic polar change of variables and Mathlib Fubini and periodic
integration theorems. Physical integrability is proved before the area formula.
No separated-variable representation of the physical function is assumed.
All inherited authorship and notices remain in force. Personal research use;
no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR20.PhysicalMomentBase
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourierCalculus
open PDELibBubble.Jacobi (prim)

theorem point_periodic (δ : ℝ) (ξ : ℂ) (t : ℝ) :
    Function.Periodic (point δ ξ t) (2*Real.pi) := by
  intro θ
  simp [point,ray,Real.cos_add_two_pi,Real.sin_add_two_pi]

/-- A compact physical multiplier makes the actual area product integrable. -/
theorem product_integrable {ψ u : ℂ → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) (hu : Continuous u) : Integrable (fun x => ψ x*u x) :=
  (hψ.mul hu).integrable_of_hasCompactSupport hs.mul_right

private theorem integral_supported {f : ℝ → ℝ}
    (hz : ∀t, 1≤|t| → f t=0) : (∫t, f t)=∫t in (-1:ℝ)..1, f t := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  by_contra H
  have Q : 1≤|t| := by
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at H
    rcases H with H|H
    · exact (by linarith : 1≤-t).trans (neg_le_abs t)
    · exact (by linarith : 1≤t).trans (le_abs_self t)
  exact ht (hz t Q)

/-- Transport through the actual polar Jacobian, compact radial support, Fubini,
and one full period. The displayed multiplier identity is instantiated by the
existing physical correction sources in the following module. -/
theorem transport {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {ψ u : ℂ → ℝ} {q k : ℝ → ℝ}
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) (hu : Continuous u)
    (hq : Continuous q) (hk : Continuous k) (hper : Function.Periodic k (2*Real.pi))
    (hqz : ∀t, 1≤|t| → q t=0)
    (hpull : ∀t θ, (δ*Real.exp t)^2*ψ (point δ ξ t θ)=q t*k θ) :
    (∫x : ℂ, ψ x*u x)=Real.pi*prim (-1)
      (fun t => q t*average (pullback δ ξ u) k t) 1 := by
  let f : ℝ×ℝ → ℝ := fun z => q z.1*(u (point δ ξ z.1 z.2)*k z.2)
  have hf : Continuous f :=
    (hq.comp continuous_fst).mul ((hu.comp (point_contDiff δ ξ (n:=0)).continuous).mul
      (hk.comp continuous_snd))
  have hi : IntegrableOn f (Ioc (-1:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hi' : Integrable (fun z : ℝ×ℝ => f z)
      ((volume.restrict (uIoc (-1:ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    simpa only [uIoc_of_le (by norm_num : (-1:ℝ)≤1),Measure.prod_restrict,
      ←Measure.volume_eq_prod,IntegrableOn] using hi
  have angle (t : ℝ) :
      (∫θ in Ioo (-Real.pi) Real.pi, f (t,θ))=
        q t*(∫θ in (0:ℝ)..2*Real.pi, u (point δ ξ t θ)*k θ) := by
    dsimp [f]
    rw [integral_const_mul,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    congr 1
    have hp : Function.Periodic (fun θ => u (point δ ξ t θ)*k θ) (2*Real.pi) := by
      intro θ
      dsimp only
      rw [point_periodic δ ξ t θ,hper θ]
    simpa only [show -Real.pi+2*Real.pi=Real.pi by ring,zero_add] using
      hp.intervalIntegral_add_eq (-Real.pi) 0
  calc
    (∫x : ℂ, ψ x*u x) = ∫θ in Ioo (-Real.pi) Real.pi,
        ∫t : ℝ, (δ*Real.exp t)^2*(ψ (point δ ξ t θ)*u (point δ ξ t θ)) :=
      PDELibNextR13.PolarArea.log_polar_area hδ ξ (hψ.mul hu) hs.mul_right
    _ = ∫θ in Ioo (-Real.pi) Real.pi, ∫t : ℝ, f (t,θ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => integral_congr_ae (Eventually.of_forall fun t => by
        dsimp [f]
        rw [←mul_assoc,hpull]
        ring)
    _ = ∫θ in Ioo (-Real.pi) Real.pi, ∫t in (-1:ℝ)..1, f (t,θ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => integral_supported (fun t ht => by simp [f,hqz t ht])
    _ = ∫t in (-1:ℝ)..1, ∫θ in Ioo (-Real.pi) Real.pi, f (t,θ) :=
      (intervalIntegral_integral_swap hi').symm
    _ = Real.pi*prim (-1) (fun t => q t*average (pullback δ ξ u) k t) 1 := by
      simp_rw [angle]
      unfold prim
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      unfold PDELibNextR19.ClassicalFourierCalculus.average pullback
      field_simp

end PDELibNextR20.PhysicalMomentBase
