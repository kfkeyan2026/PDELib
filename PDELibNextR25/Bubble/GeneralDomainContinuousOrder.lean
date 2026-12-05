import PDELibNextR24.Bubble.GeneralDomainContinuousBounds

/-!
# Physical order for the actual continuous-source whole-domain Poisson solver

Original private PDELib R25 proofs by OpenAI Codex /extension_r25.
We reuse the actual R24 logarithmic/Perron approximating solutions, their
proved quadratic barrier, and the actual R22 normalized mollifications.
Uniform approximation controls the source order defect even when arbitrary
ambient extensions have no order relation outside the domain. Passing the
one-sided classical estimate through the genuine Banach limit proves order
for the constructed weak solutions. We do not assume a weak maximum principle,
weak uniqueness or linearity of the solution map. Original Mathlib, PDELib
and fixed DifferentialGeometry authorship retained; personal research only.
-/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology BoundedContinuousFunction
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR25.GeneralDomainContinuousOrder
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakApproximation
open PDELibNextR24.GeneralDomainContinuousPoisson

/-- A one-sided bound using only the source difference inside the original
physical domain, obtained by actual classical approximants and their limit. -/
theorem upper_difference (D : Domain) {f q : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hqc : HasCompactSupport q) (hq : Continuous q) {R M : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hgeometry : ∀z∈closure D.region,‖z‖≤R)
    (hload : ∀z∈D.region,f z-q z≤M) :
    ∀x∈closure D.region,solution D hfc hf x-solution D hqc hq x≤M*R^2/4 := by
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε/(1+R^2)
  have hη : 0<η := div_pos hε (by positivity)
  have hidentity : η*(1+R^2)=ε := div_mul_cancel₀ ε (by positivity)
  have hfn := Metric.tendstoUniformly_iff.mp (smooth_uniform hf hfc) η hη
  have hqn := Metric.tendstoUniformly_iff.mp (smooth_uniform hq hqc) η hη
  apply le_of_tendsto (((solution_uniform D hfc hf).tendsto_at x).sub
    ((solution_uniform D hqc hq).tendsto_at x))
  filter_upwards [hfn,hqn] with n hn hm
  have hnload : ∀z∈D.region,smooth f n z-smooth q n z≤M+2*η := by
    intro z hz
    have hfnz : |smooth f n z-f z|<η := by
      simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hn z
    have hqnz : |q z-smooth q n z|<η := by
      simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hm z
    linarith [(abs_lt.mp hfnz).2,(abs_lt.mp hqnz).2,hload z hz]
  rw [approximant_on D hfc hf n hx,approximant_on D hqc hq n hx]
  have F := PDELibNextR24.GeneralDomainPoisson.solve D (g:=fun _=>0)
    (smooth_compact hfc n) ((smooth_contDiff hf n).of_le (by simp)) continuousOn_const
  have Q := PDELibNextR24.GeneralDomainPoisson.solve D (g:=fun _=>0)
    (smooth_compact hqc n) ((smooth_contDiff hq n).of_le (by simp)) continuousOn_const
  have hb := PDELibNextR24.GeneralDomainPoisson.upper_bound_of_classical D
    (u:=PDELibNextR24.GeneralDomainPoisson.solution D (smooth f n) (fun _=>0)-
      PDELibNextR24.GeneralDomainPoisson.solution D (smooth q n) (fun _=>0))
    (f:=smooth f n-smooth q n) (B:=0) hR (by positivity : 0≤M+2*η)
    hgeometry (F.1.sub Q.1)
    (fun z hz => ⟨(F.2.1 z hz).1.sub (Q.2.1 z hz).1,by
      rw [(F.2.1 z hz).1.laplacian_sub (Q.2.1 z hz).1,
        (F.2.1 z hz).2,(Q.2.1 z hz).2]
      simp only [Pi.sub_apply]
      ring⟩)
    hnload (fun z hz => by
      change PDELibNextR24.GeneralDomainPoisson.solution D (smooth f n) (fun _=>0) z-
        PDELibNextR24.GeneralDomainPoisson.solution D (smooth q n) (fun _=>0) z≤0
      rw [F.2.2.1 hz,Q.2.2.1 hz]
      norm_num) x hx
  simp only [Pi.sub_apply,zero_add] at hb
  nlinarith [sq_nonneg R]

/-- Physical source order gives order of the actual continuous-source weak
solutions on the whole plane, where both use their original zero extension. -/
theorem comparison (D : Domain) {f q : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hqc : HasCompactSupport q) (hq : Continuous q)
    (hload : ∀z∈D.region,f z≤q z) :
    ∀x,solution D hfc hf x≤solution D hqc hq x := by
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  intro x
  by_cases hx : x∈closure D.region
  · have h := upper_difference D hfc hf hqc hq hR.le (le_refl 0) hgeometry
      (fun z hz => sub_nonpos.mpr (hload z hz)) x hx
    simpa only [zero_mul,zero_div,sub_nonpos] using h
  · rw [off D hfc hf hx,off D hqc hq hx]

/-- A zero physical source gives the actual zero solution, directly from the
proved norm bound rather than a presumed weak uniqueness statement. -/
theorem solution_zero (D : Domain) :
    solution D (f:=fun _=>0) HasCompactSupport.zero continuous_const=0 := by
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  simpa only [zero_mul,zero_div] using
    PDELibNextR24.GeneralDomainContinuousPoisson.norm_le D
      (f:=fun _=>0) HasCompactSupport.zero continuous_const hR.le (le_refl 0) hgeometry
      (fun _ _ => by norm_num : ∀z∈D.region,|(0:ℝ)|≤0)

/-- Nonnegative physical sources produce nonnegative constructed solutions;
no sign condition is imposed on the chosen source outside D. -/
theorem nonneg (D : Domain) {f : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hload : ∀z∈D.region,0≤f z) :
    ∀x,0≤solution D hfc hf x := by
  intro x
  have H := comparison D (f:=fun _=>0) HasCompactSupport.zero continuous_const hfc hf hload x
  rw [solution_zero] at H
  exact H

/-- Nonpositive physical sources produce nonpositive constructed solutions. -/
theorem nonpos (D : Domain) {f : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hload : ∀z∈D.region,f z≤0) :
    ∀x,solution D hfc hf x≤0 := by
  intro x
  have H := comparison D hfc hf (q:=fun _=>0) HasCompactSupport.zero continuous_const hload x
  rw [solution_zero] at H
  exact H

end PDELibNextR25.GeneralDomainContinuousOrder
