module

public import PDELibNextR2.Examples.SpatialDirichlet
public import PDELibNextR2.FunctionSpaces.CaratheodorySlope

/-! # The second signed coefficient in the nonlinear weak Dirichlet equation

If the scalar reaction has derivative a(x) in the state at zero, the second
coefficient in the energy space is P(a · V P(f(·,0))). The conclusion is an
actual two-sided Peano limit. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
open PDELib.FunctionSpaces PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
open PDELib.Examples.SmallParameterDomain
namespace PDELib.Examples.SpatialDirichlet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A directional derivative on the first-order ray suffices for the second
fixed-point coefficient. Lipschitz continuity controls the deviation from
that ray. -/
theorem picard_second (R : X → X) {K : ℝ≥0} (hR : LipschitzWith K R) (u : ℝ → X)
    (h0 : u 0 = 0) (hv : HasDerivAt u (R 0) 0)
    (hfix : ∀ᶠ t : ℝ in 𝓝 0, u t = t • R (u t)) (w : X)
    (hw : HasDerivAt (fun t : ℝ => R (t • R 0)) w 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (u t - t • R 0)) (𝓝[≠] 0) (𝓝 w) := by
  let v := R 0
  have hlin : Tendsto (fun t : ℝ => t⁻¹ • u t - v) (𝓝[≠] 0) (𝓝 0) := by
    simpa [h0,v] using hv.tendsto_slope_zero.sub_const (R 0)
  have herr : Tendsto (fun t : ℝ => t⁻¹ • (R (u t) - R (t • v))) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t : ℝ => K * ‖t⁻¹ • u t - v‖)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hn : t ≠ 0 := ht
      have h := hR.dist_le_mul (u t) (t • v)
      simp only [dist_eq_norm] at h
      have hx : t⁻¹ • (u t - t • v) = t⁻¹ • u t - v := by rw [smul_sub,inv_smul_smul₀ hn]
      rw [← hx, norm_smul, norm_smul]
      calc ‖t⁻¹‖ * ‖R (u t) - R (t • v)‖ ≤ ‖t⁻¹‖ * (K * ‖u t - t • v‖) :=
             mul_le_mul_of_nonneg_left h (norm_nonneg _)
           _ = _ := by ring
    · simpa using hlin.norm.const_mul (K : ℝ)
  have hRay : Tendsto (fun t : ℝ => t⁻¹ • (R (t • v) - R 0)) (𝓝[≠] 0) (𝓝 w) := by
    simpa [v] using hw.tendsto_slope_zero
  have hsum := herr.add hRay
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin,hfix.filter_mono nhdsWithin_le_nhds] with t ht he
  have hn : t ≠ 0 := ht
  change t⁻¹ • (R (u t) - R (t • v)) + t⁻¹ • (R (t • v) - R 0) =
    (t ^ 2)⁻¹ • (u t - t • R 0)
  rw [← smul_add, sub_add_sub_cancel]
  conv_rhs => rw [he, ← smul_sub, smul_smul]
  rw [show (t^2)⁻¹ * t = t⁻¹ by field_simp]

private theorem compose_coefficient (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : Y →L[ℝ] X) (V : X →L[ℝ] Y)
    (N : Y → Y) {L : ℝ≥0} (hN : LipschitzWith L N) (u : ℝ → X) (h0 : u 0 = 0)
    (hv : HasDerivAt u (P (N 0)) 0) (hfix : ∀ᶠ t : ℝ in 𝓝 0, u t = t • P (N (V (u t))))
    (w : Y) (hw : HasDerivAt (fun t : ℝ => N (t • V (P (N 0)))) w 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (u t - t • P (N 0))) (𝓝[≠] 0) (𝓝 (P w)) := by
  let R (x : X) := P (N (V x))
  have hR : LipschitzWith (‖P‖₊ * (L * ‖V‖₊)) R := P.lipschitzWith.comp (hN.comp V.lipschitzWith)
  have hv' : HasDerivAt u (R 0) 0 := by simpa [R] using hv
  have hw' : HasDerivAt (fun t : ℝ => R (t • R 0)) (P w) 0 := by
    simpa [R,Function.comp_def] using P.hasFDerivAt.comp_hasDerivAt 0 hw
  simpa [R] using picard_second R hR u h0 hv' hfix (P w) hw'

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- For almost-everywhere scalar differentiability at zero with bounded
measurable slope a(x), the two-sided parameter limit identifies the second
coefficient of the original spatial PDE. -/
theorem exists_second_coefficient (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (L : ℝ≥0) (F : Caratheodory (volume.restrict Ω) L)
        (a : EuclideanSpace ℝ (Fin d) → ℝ) (ha : Measurable a)
        (hb' : ∀ᵐ x ∂volume.restrict Ω, |a x| ≤ L),
        (∀ᵐ x ∂volume.restrict Ω, HasDerivAt (F.reaction x) (a x) 0) →
      let v := P (F.atZero.toLp _)
      let w := P (Caratheodory.weighted a ha hb' (H10.toL2 h v))
      let K := operatorBound (DomainL2 Ω) (H10 h) P * (L * operatorBound (H10 h) (DomainL2 Ω) (H10.toL2 h))
      ∃ u : ℝ → H10 h, u 0 = 0 ∧ HasDerivAt u v 0 ∧
        Tendsto (fun t : ℝ => (t^2)⁻¹ • (u t - t • v)) (𝓝[≠] 0) (𝓝 w) ∧
        ∀ ε : ℝ, ‖ε‖₊ * K < 1 → Solves h (u ε) (ε • F.onL2 (H10.toL2 h (u ε))) ∧
          (∀ z, Solves h z (ε • F.onL2 (H10.toL2 h z)) → z = u ε) := by
  obtain ⟨P,hP,hbranch⟩ := exists_unique_expansion h hb hd
  refine ⟨P,hP,fun L F a ha hb' hdiff => ?_⟩
  intro v w K
  obtain ⟨u,h0,hv,hs⟩ := hbranch L F
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊ * K < 1 :=
    (continuous_nnNorm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  have hf : ∀ᶠ t : ℝ in 𝓝 0, u t = t • P (F.onL2 (H10.toL2 h (u t))) := by
    filter_upwards [hsmall] with t ht
    simpa only [map_smul] using (hP _ _).mp (hs t ht).1
  refine ⟨u,h0,hv,?_,fun t ht => ⟨(hs t ht).1,(hs t ht).2.1⟩⟩
  have hray := F.derivative_on_ray a ha hb' hdiff (H10.toL2 h v)
  have hc := @compose_coefficient (H10 h) (DomainL2 Ω) inferInstance inferInstance inferInstance inferInstance
    P (H10.toL2 h) F.onL2 L F.lipschitz_onL2 u h0 (by simpa only [F.onL2_zero] using hv) hf
    (Caratheodory.weighted a ha hb' (H10.toL2 h v)) (by simpa only [F.onL2_zero] using hray)
  simpa only [F.onL2_zero] using hc

end PDELib.Examples.SpatialDirichlet
