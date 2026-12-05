module

public import PDELibNextR2.Examples.SpatialSecondCoefficient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Variable-coefficient sine reaction in a bounded domain -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
open PDELib.FunctionSpaces PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.SemilinearBarriers
open PDELib.Examples.SmallParameterDomain
namespace PDELib.Examples.SpatialDirichlet

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- For −Δu = ε(g(x)+a(x) sin u), the first two signed coefficients are
Pg and P(a · V(Pg)). Both the measurable weight and the L² forcing can vary
across the domain. -/
theorem sine_expansion (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 h, (∀ f u, Solves h u f ↔ u = P f) ∧
      ∀ (a g : EuclideanSpace ℝ (Fin d) → ℝ) (ha : Measurable a) (hg : Measurable g)
        (L : ℝ≥0) (hb' : ∀ᵐ x ∂volume.restrict Ω, |a x| ≤ L) (hg2 : MemLp g 2 (volume.restrict Ω)),
        let F := Caratheodory.sine a g ha hg hb' hg2
        let v := P (hg2.toLp g)
        let w := P (Caratheodory.weighted a ha hb' (H10.toL2 h v))
        let K := operatorBound (DomainL2 Ω) (H10 h) P * (L * operatorBound (H10 h) (DomainL2 Ω) (H10.toL2 h))
        ∃ u : ℝ → H10 h, u 0 = 0 ∧ HasDerivAt u v 0 ∧
          Tendsto (fun t : ℝ => (t^2)⁻¹ • (u t - t • v)) (𝓝[≠] 0) (𝓝 w) ∧
          (∀ ε : ℝ, ‖ε‖₊ * K < 1 → Solves h (u ε) (ε • F.onL2 (H10.toL2 h (u ε))) ∧
            (∀ z, Solves h z (ε • F.onL2 (H10.toL2 h z)) → z = u ε)) ∧
          ∀ ε : ℝ, ⇑(ε • F.onL2 (H10.toL2 h (u ε))) =ᵐ[volume.restrict Ω]
            fun x => ε * (g x + a x * Real.sin (H10.toL2 h (u ε) x)) := by
  obtain ⟨P,hP,hbranch⟩ := exists_second_coefficient h hb hd
  refine ⟨P,hP,fun a g ha hg L hb' hg2 => ?_⟩
  intro F v w K
  have hdiff : ∀ᵐ x ∂volume.restrict Ω, HasDerivAt (F.reaction x) (a x) 0 := by
    apply Eventually.of_forall
    intro x
    change HasDerivAt (fun s => g x + a x * Real.sin s) (a x) 0
    simpa using ((Real.hasDerivAt_sin 0).const_mul (a x)).const_add (g x)
  have hbase : F.atZero.toLp _ = hg2.toLp g := by
    apply Lp.ext
    filter_upwards [F.atZero.coeFn_toLp,hg2.coeFn_toLp] with x hx hy
    rw [hx,hy]
    change g x + a x * Real.sin 0 = g x
    simp
  obtain ⟨u,hu,hdv,hlim,hsol⟩ := hbranch L F a ha hb' hdiff
  refine ⟨u,hu,by simpa only [hbase] using hdv,by simpa only [hbase] using hlim,hsol,fun ε => ?_⟩
  filter_upwards [Lp.coeFn_smul ε (F.onL2 (H10.toL2 h (u ε))), F.coe_onL2 (H10.toL2 h (u ε))]
    with x hε hx
  change F.onL2 (H10.toL2 h (u ε)) x = g x + a x * Real.sin (H10.toL2 h (u ε) x) at hx
  simpa only [Pi.smul_apply,smul_eq_mul,hx] using hε

end PDELib.Examples.SpatialDirichlet
