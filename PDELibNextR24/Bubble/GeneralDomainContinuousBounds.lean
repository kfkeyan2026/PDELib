import PDELibNextR24.Bubble.GeneralDomainContinuousPoisson

/-!
# Physical stability of the constructed continuous-source Dirichlet solver

Original private PDELib R24 proofs by OpenAI Codex /general_domain_r24.
The inherited authors of the actual convolution, logarithmic potential,
Perron envelope, and Mathlib uniform-limit tools remain acknowledged.
Bounds refer to the original source on the original regular domain. They
follow by passing proved classical estimates through actual mollifications.
Source locality and agreement with the classical construction are proved;
no uniqueness among arbitrary distributional solutions is presumed.
Personal research use only; preserve all inherited notices.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace PDELibNextR24.GeneralDomainContinuousPoisson
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakApproximation

/-- Original-source stability, with an explicit enclosing-disk constant. -/
theorem stability (D : Domain) {f q : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hqc : HasCompactSupport q) (hq : Continuous q) {R M : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hgeometry : ∀z∈closure D.region,‖z‖≤R)
    (hload : ∀z∈D.region,|f z-q z|≤M) :
    ∀x∈closure D.region,|solution D hfc hf x-solution D hqc hq x|≤M*R^2/4 := by
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε/(1+R^2)
  have hη : 0<η := div_pos hε (by positivity)
  have hidentity : η*(1+R^2)=ε := div_mul_cancel₀ ε (by positivity)
  have hfn := Metric.tendstoUniformly_iff.mp (smooth_uniform hf hfc) η hη
  have hqn := Metric.tendstoUniformly_iff.mp (smooth_uniform hq hqc) η hη
  apply le_of_tendsto (((solution_uniform D hfc hf).tendsto_at x).sub
    ((solution_uniform D hqc hq).tendsto_at x)).abs
  filter_upwards [hfn,hqn] with n hn hm
  have hnload : ∀z∈D.region,|smooth f n z-smooth q n z|≤M+2*η := by
    intro z hz
    have hfnz : |smooth f n z-f z|<η := by
      simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hn z
    have hqnz : |q z-smooth q n z|<η := by
      simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hm z
    have ha := abs_sub_le (smooth f n z) (f z) (smooth q n z)
    have hb := abs_sub_le (f z) (q z) (smooth q n z)
    linarith [hload z hz]
  rw [approximant_on D hfc hf n hx,approximant_on D hqc hq n hx]
  have hb := GeneralDomainPoisson.stability D
    (smooth_compact hfc n) ((smooth_contDiff hf n).of_le (by simp))
    (smooth_compact hqc n) ((smooth_contDiff hq n).of_le (by simp))
    (g:=fun _=>0) (h:=fun _=>0) continuousOn_const continuousOn_const
    hR (by positivity : 0≤M+2*η) hgeometry hnload
    (fun _ _ => by simp : ∀z∈frontier D.region,|(0:ℝ)-0|≤0) x hx
  simp only [zero_add] at hb
  nlinarith [sq_nonneg R]

/-- The constructed solution depends only on the physical source inside D,
not on the chosen compact continuous extension to the plane. -/
theorem source_locality (D : Domain) {f q : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hqc : HasCompactSupport q) (hq : Continuous q)
    (he : EqOn f q D.region) :
    solution D hfc hf=solution D hqc hq := by
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  apply BoundedContinuousFunction.ext
  intro x
  by_cases hx : x∈closure D.region
  · have hb := stability D hfc hf hqc hq hR.le (le_refl 0) hgeometry
      (fun z hz => by simp [he hz] : ∀z∈D.region,|f z-q z|≤0) x hx
    simpa only [zero_mul,zero_div,abs_nonpos_iff,sub_eq_zero] using hb
  · rw [off D hfc hf hx,off D hqc hq hx]

/-- The physical source controls the full constructed solution, including its
zero extension, in the genuine bounded-continuous-function norm. -/
theorem norm_le (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) {R M : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hgeometry : ∀z∈closure D.region,‖z‖≤R)
    (hload : ∀z∈D.region,|f z|≤M) : ‖solution D hc hf‖≤M*R^2/4 := by
  apply (BoundedContinuousFunction.norm_le (by positivity : 0≤M*R^2/4)).mpr
  intro x
  by_cases hx : x∈closure D.region
  · rw [Real.norm_eq_abs]
    apply le_of_forall_pos_le_add
    intro ε hε
    let η := ε/(1+R^2)
    have hη : 0<η := div_pos hε (by positivity)
    have hidentity : η*(1+R^2)=ε := div_mul_cancel₀ ε (by positivity)
    apply le_of_tendsto ((solution_uniform D hc hf).tendsto_at x).abs
    filter_upwards [Metric.tendstoUniformly_iff.mp (smooth_uniform hf hc) η hη] with n hn
    rw [approximant_on D hc hf n hx]
    have hnload : ∀z∈D.region,|smooth f n z|≤M+η := by
      intro z hz
      have he : |smooth f n z-f z|<η := by
        simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hn z
      have ht := abs_add_le (smooth f n z-f z) (f z)
      rw [sub_add_cancel] at ht
      linarith [hload z hz]
    have hb := GeneralDomainPoisson.absolute_bound D
      (smooth_compact hc n) ((smooth_contDiff hf n).of_le (by simp))
      (g:=fun _=>0) continuousOn_const hR (by positivity : 0≤M+η)
      hgeometry hnload (fun _ _ => by simp : ∀z∈frontier D.region,|(0:ℝ)|≤0) x hx
    simp only [zero_add] at hb
    nlinarith [sq_nonneg R]
  · rw [off D hc hf hx,norm_zero]
    positivity

/-- On compact C² sources, the Banach-limit solver is the same actual
logarithmic-potential-plus-Perron solution. -/
theorem eq_classical (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    EqOn (solution D hc hf.continuous)
      (GeneralDomainPoisson.solution D f (fun _=>0)) (closure D.region) := by
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  intro x hx
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε/(1+R^2)
  have hη : 0<η := div_pos hε (by positivity)
  have hidentity : η*(1+R^2)=ε := div_mul_cancel₀ ε (by positivity)
  apply le_of_tendsto (((solution_uniform D hc hf.continuous).tendsto_at x).sub
    tendsto_const_nhds).abs
  filter_upwards [Metric.tendstoUniformly_iff.mp (smooth_uniform hf.continuous hc) η hη]
    with n hn
  rw [approximant_on D hc hf.continuous n hx]
  have hb := GeneralDomainPoisson.stability D
    (smooth_compact hc n) ((smooth_contDiff hf.continuous n).of_le (by simp))
    hc hf (g:=fun _=>0) (h:=fun _=>0) continuousOn_const continuousOn_const
    hR.le hη.le hgeometry (fun z _ => (by
      simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using (hn z).le))
    (fun _ _ => by simp : ∀z∈frontier D.region,|(0:ℝ)-0|≤0) x hx
  simp only [zero_add] at hb ⊢
  nlinarith [sq_nonneg R]

end PDELibNextR24.GeneralDomainContinuousPoisson
