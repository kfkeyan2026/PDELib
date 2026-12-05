module

public import PDELibNextR2.Examples.SpatialSecondCoefficient
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # The weak equation −Δu + εF(x,u) = 0

The first coefficient is −P(F(·,0)). With pointwise scalar slope a(x), the
second coefficient is +P(a · V P(F(·,0))). Both statements use literal
Lebesgue integrals with the plus sign and all zero-trace energy tests. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
open PDELib.FunctionSpaces PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
open PDELib.Examples.SmallParameterDomain
namespace PDELib.Examples.SpatialDirichlet

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0}

/-- Weak formulation with the sign of −Δu + εF(x,u) = 0. -/
def WeakPlus (h : IsOpen Ω) (F : Caratheodory (volume.restrict Ω) L) (ε : ℝ) (u : H10 h) : Prop :=
  ∀ φ : H10 h, (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i φ.val x) +
    ε * (∫ x in Ω, F.reaction x (H10.toL2 h u x) * H10.toL2 h φ x) = 0

theorem weakPlus_iff (h : IsOpen Ω) (F : Caratheodory (volume.restrict Ω) L) (ε : ℝ) (u : H10 h) :
    WeakPlus h F ε u ↔ Solves h u ((-ε) • F.onL2 (H10.toL2 h u)) := by
  rw [WeakPlus, solves_iff_integrals]
  apply forall_congr'
  intro φ
  have he : (∫ x in Ω, ((-ε) • F.onL2 (H10.toL2 h u) : DomainL2 Ω) x * H10.toL2 h φ x) =
      (-ε) * ∫ x in Ω, F.reaction x (H10.toL2 h u x) * H10.toL2 h φ x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (-ε) (F.onL2 (H10.toL2 h u)), F.coe_onL2 (H10.toL2 h u)] with x hs hx
    simp only [hs,hx,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he, neg_mul]
  exact add_eq_zero_iff_eq_neg

private theorem reflect_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → X} {v : X} (hv : HasDerivAt u v 0) : HasDerivAt (fun ε : ℝ => u (-ε)) (-v) 0 := by
  simpa [Function.comp_def] using hv.scomp_of_eq 0 (hasDerivAt_neg' (0 : ℝ)) (by simp)

private theorem reflect_second {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : ℝ → X) (v w : X)
    (hw : Tendsto (fun t : ℝ => (t^2)⁻¹ • (u t - t • v)) (𝓝[≠] 0) (𝓝 w)) :
    Tendsto (fun ε : ℝ => (ε^2)⁻¹ • (u (-ε) - ε • (-v))) (𝓝[≠] 0) (𝓝 w) := by
  have ht : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using (hasDerivAt_neg' (0 : ℝ)).tendsto_nhdsNE (by norm_num)
  simpa only [Function.comp_def,neg_sq,neg_smul,smul_neg] using hw.comp ht

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Under the spatial Lipschitz assumptions alone the signed weak solution has
derivative −P(F(·,0)) and all Picard energy errors are explicitly bounded. -/
theorem plus_first (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (L : ℝ≥0) (F : Caratheodory (volume.restrict Ω) L),
      let K := operatorBound (DomainL2 Ω) (H10 h) P * (L * operatorBound (H10 h) (DomainL2 Ω) (H10.toL2 h))
      let v := P (F.atZero.toLp _)
      ∃ u : ℝ → H10 h, u 0 = 0 ∧ HasDerivAt u (-v) 0 ∧
        ∀ ε : ℝ, ‖ε‖₊ * K < 1 → WeakPlus h F ε (u ε) ∧
          (∀ z, WeakPlus h F ε z → z = u ε) ∧ ∀ n : ℕ,
          dist ((fun z => (-ε) • P (F.onL2 (H10.toL2 h z)))^[n] 0) (u ε) ≤
            (|ε| * (K : ℝ)) ^ n * (|ε| * ‖v‖) / (1 - |ε| * (K : ℝ)) := by
  obtain ⟨P,hP,hs⟩ := exists_unique_expansion h hb hd
  refine ⟨P,hP,fun L F => ?_⟩
  intro K v
  obtain ⟨u,h0,hv,he⟩ := hs L F
  refine ⟨fun ε => u (-ε),by simpa only [neg_zero] using h0,@reflect_derivative (H10 h) inferInstance inferInstance u v hv,fun ε hε => ?_⟩
  obtain ⟨hsol,huniq,hbnd⟩ := he (-ε) (by simpa only [nnNorm_neg] using hε)
  refine ⟨(@weakPlus_iff d Ω L h F ε (u (-ε))).mpr hsol,fun z hz => huniq z ((@weakPlus_iff d Ω L h F ε z).mp hz),?_⟩
  simpa only [abs_neg] using hbnd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The signed first and second coefficients for the original plus-sign PDE,
with strong convergence in the zero-trace energy space. -/
theorem plus_second (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (L : ℝ≥0) (F : Caratheodory (volume.restrict Ω) L)
        (a : EuclideanSpace ℝ (Fin d) → ℝ) (ha : Measurable a)
        (haL : ∀ᵐ x ∂volume.restrict Ω, |a x| ≤ L),
        (∀ᵐ x ∂volume.restrict Ω, HasDerivAt (F.reaction x) (a x) 0) →
      let v := P (F.atZero.toLp _)
      let w := P (Caratheodory.weighted a ha haL (H10.toL2 h v))
      let K := operatorBound (DomainL2 Ω) (H10 h) P * (L * operatorBound (H10 h) (DomainL2 Ω) (H10.toL2 h))
      ∃ u : ℝ → H10 h, u 0 = 0 ∧ HasDerivAt u (-v) 0 ∧
        Tendsto (fun ε : ℝ => (ε^2)⁻¹ • (u ε - ε • (-v))) (𝓝[≠] 0) (𝓝 w) ∧
        ∀ ε : ℝ, ‖ε‖₊ * K < 1 → WeakPlus h F ε (u ε) ∧ (∀ z, WeakPlus h F ε z → z = u ε) := by
  obtain ⟨P,hP,hs⟩ := exists_second_coefficient h hb hd
  refine ⟨P,hP,fun L F a ha haL hdiff => ?_⟩
  intro v w K
  obtain ⟨u,h0,hv,hw,he⟩ := hs L F a ha haL hdiff
  refine ⟨fun ε => u (-ε),by simpa only [neg_zero] using h0,@reflect_derivative (H10 h) inferInstance inferInstance u v hv,@reflect_second (H10 h) inferInstance inferInstance u v w hw,fun ε hε => ?_⟩
  obtain ⟨hsol,huniq⟩ := he (-ε) (by simpa only [nnNorm_neg] using hε)
  exact ⟨(@weakPlus_iff d Ω L h F ε (u (-ε))).mpr hsol,fun z hz => huniq z ((@weakPlus_iff d Ω L h F ε z).mp hz)⟩

end PDELib.Examples.SpatialDirichlet
