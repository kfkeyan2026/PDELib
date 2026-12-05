import PDELibNextR20.Bubble.PhysicalMomentBase

/-!
# Compact radial test transport for genuine physical Fourier pairings

Original private PDELib R21 proofs by OpenAI Codex, 2026. Extends the actual R20
polar-area/Fubini proof from one fixed radial band to every compact radial
weight. The physical density, Jacobian and angular integral are actual
functions. No weak modal equation or separation of the physical field is
assumed. Inherited Mathlib and PDELib authorship remains in force. Personal
research use only; no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR21.WeakFourierTransport
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR20.PhysicalMomentBase

private theorem integral_supported {f : ℝ → ℝ} {R : ℝ} (_hR : 0<R)
    (hz : ∀t, R≤|t| → f t=0) : (∫t, f t)=∫t in -R..R, f t := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  by_contra H
  have Q : R≤|t| := by
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at H
    rcases H with H|H
    · exact (by linarith : R≤-t).trans (neg_le_abs t)
    · exact (by linarith : R≤t).trans (le_abs_self t)
  exact ht (hz t Q)

/-- Exact area-to-mode pairing for every compact radial multiplier. -/
theorem transport {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {ψ u : ℂ → ℝ} {q k : ℝ → ℝ}
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) (hu : Continuous u)
    (hq : Continuous q) (hcq : HasCompactSupport q)
    (hk : Continuous k) (hper : Function.Periodic k (2*Real.pi))
    (hpull : ∀t θ, (δ*Real.exp t)^2*ψ (point δ ξ t θ)=q t*k θ) :
    (∫x : ℂ, ψ x*u x)=Real.pi*(∫t : ℝ,
      q t*average (pullback δ ξ u) k t) := by
  obtain ⟨R,hR,hsub⟩ := hcq.isBounded.subset_closedBall_lt 0 (0:ℝ)
  let S := R+1
  have hS : 0<S := by dsimp [S];linarith
  have hqz (t : ℝ) (ht : S≤|t|) : q t=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have H := hsub hm
    simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
    dsimp [S] at ht
    linarith
  let f : ℝ×ℝ → ℝ := fun z => q z.1*(u (point δ ξ z.1 z.2)*k z.2)
  have hf : Continuous f :=
    (hq.comp continuous_fst).mul ((hu.comp (point_contDiff δ ξ (n:=0)).continuous).mul
      (hk.comp continuous_snd))
  have hi : IntegrableOn f (Ioc (-S) S ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hi' : Integrable (fun z : ℝ×ℝ => f z)
      ((volume.restrict (uIoc (-S) S)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    simpa only [uIoc_of_le (by linarith : -S≤S),Measure.prod_restrict,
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
    _ = ∫θ in Ioo (-Real.pi) Real.pi, ∫t in -S..S, f (t,θ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => integral_supported hS (fun t ht => by simp [f,hqz t ht])
    _ = ∫t in -S..S, ∫θ in Ioo (-Real.pi) Real.pi, f (t,θ) :=
      (intervalIntegral_integral_swap hi').symm
    _ = Real.pi*(∫t in -S..S, q t*average (pullback δ ξ u) k t) := by
      simp_rw [angle]
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      unfold PDELibNextR19.ClassicalFourierCalculus.average pullback
      field_simp
    _ = _ := by
      congr 1
      exact (integral_supported hS (fun t ht => by simp [hqz t ht])).symm

end PDELibNextR21.WeakFourierTransport
