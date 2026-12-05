import PDELibNextR24.Bubble.GeneralDomainPoissonBounds
import PDELibNextR8.Bubble.HarmonicLift
import Mathlib.Topology.Algebra.Indicator

/-!
# Genuine full-domain weak Poisson solutions for compact continuous sources

Original private PDELib R24 proofs by OpenAI Codex /general_domain_r24.
Actual normalized smooth convolutions (the credited R22 implementation and
DifferentialGeometry/Mathlib dependencies) feed the actual logarithmic-Perron
classical solver. The proved physical source stability gives a Cauchy sequence
in the genuine bounded-continuous-function Banach space. Its uniform limit
has the actual zero boundary trace and full-domain weak Poisson equation.
Zero extension occurs only across the original domain boundary, for taking
the Banach limit; test supports remain inside the original domain. No weak
equation on the entire plane, classical C² regularity for continuous sources,
or uniform projected-Jacobi inverse is asserted. Personal research use only;
preserve all inherited authorship and source acknowledgments.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace PDELibNextR24.GeneralDomainContinuousPoisson
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakApproximation

/-- Zero extension of the actual zero-Dirichlet smooth-source solution across
the original domain boundary, not across an artificial internal interface. -/
def field (D : Domain) (f : ℂ → ℝ) (n : ℕ) : ℂ → ℝ :=
  (closure D.region).indicator
    (GeneralDomainPoisson.solution D (smooth f n) (fun _ => 0))

theorem field_continuous (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (n : ℕ) :
    Continuous (field D f n) := by
  have H := GeneralDomainPoisson.solve D (g := fun _ => 0) (smooth_compact hc n)
    ((smooth_contDiff hf n).of_le (by simp)) continuousOn_const
  apply continuous_indicator
  · intro x hx
    exact H.2.2.1 (frontier_closure_subset hx)
  · simpa only [closure_closure] using H.1

theorem field_tsupport (D : Domain) (f : ℂ → ℝ) (n : ℕ) :
    tsupport (field D f n) ⊆ closure D.region :=
  closure_minimal Set.support_indicator_subset isClosed_closure

theorem field_compact (D : Domain) (f : ℂ → ℝ) (n : ℕ) :
    HasCompactSupport (field D f n) :=
  D.compact.of_isClosed_subset (isClosed_tsupport _) (field_tsupport D f n)

def approximant (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (n : ℕ) : ℂ →ᵇ ℝ := by
  let u : C(closure D.region,ℝ) :=
    ⟨fun x => GeneralDomainPoisson.solution D (smooth f n) (fun _ => 0) x,
      continuousOn_iff_continuous_domRestrict.mp
        (GeneralDomainPoisson.solve D (smooth_compact hc n)
          ((smooth_contDiff hf n).of_le (by simp)) continuousOn_const).1⟩
  refine BoundedContinuousFunction.ofNormedAddCommGroup (field D f n)
    (field_continuous D hc hf n) ‖u‖ ?_
  intro x
  by_cases hx : x∈closure D.region
  · rw [field,Set.indicator_of_mem hx]
    exact u.norm_coe_le_norm ⟨x,hx⟩
  · rw [field,Set.indicator_of_notMem hx,norm_zero]
    exact norm_nonneg _

theorem approximant_on (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (n : ℕ)
    {x : ℂ} (hx : x∈closure D.region) :
    approximant D hc hf n x=GeneralDomainPoisson.solution D (smooth f n) (fun _ => 0) x :=
  Set.indicator_of_mem hx _

theorem approximant_off (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (n : ℕ)
    {x : ℂ} (hx : x∉closure D.region) : approximant D hc hf n x=0 :=
  Set.indicator_of_notMem hx _

theorem approximant_boundary (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (n : ℕ)
    {x : ℂ} (hx : x∈frontier D.region) : approximant D hc hf n x=0 := by
  rw [approximant_on D hc hf n (frontier_subset_closure hx)]
  exact (GeneralDomainPoisson.solve D (smooth_compact hc n)
    ((smooth_contDiff hf n).of_le (by simp)) continuousOn_const).2.2.1 hx

theorem approximant_dist (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) {R M : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hgeometry : ∀x∈closure D.region,‖x‖≤R)
    (n m : ℕ) (hload : ∀x∈D.region,|smooth f n x-smooth f m x|≤M) :
    dist (approximant D hc hf n) (approximant D hc hf m)≤M*R^2/4 := by
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity : 0≤M*R^2/4)).mpr
  intro x
  change ‖approximant D hc hf n x-approximant D hc hf m x‖≤M*R^2/4
  by_cases hx : x∈closure D.region
  · rw [approximant_on D hc hf n hx,approximant_on D hc hf m hx,Real.norm_eq_abs]
    simpa only [zero_add] using GeneralDomainPoisson.stability D
      (smooth_compact hc n) ((smooth_contDiff hf n).of_le (by simp))
      (smooth_compact hc m) ((smooth_contDiff hf m).of_le (by simp))
      continuousOn_const continuousOn_const hR hM hgeometry hload
      (fun _ _ => by simp : ∀x∈frontier D.region,|(0:ℝ)-0|≤0) x hx
  · rw [approximant_off D hc hf n hx,approximant_off D hc hf m hx,sub_self,norm_zero]
    positivity

/-- Cauchy convergence follows from the actual source mollifications and the
proved domain-scale stability, not from a supplied solution estimate. -/
theorem approximants_cauchy (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    CauchySeq (approximant D hc hf) := by
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let η := ε/(1+R^2)
  have hη : 0<η := div_pos hε (by positivity)
  have hidentity : η*(1+R^2)=ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (smooth_uniform hf hc) η hη)
  refine ⟨N,fun n hn m hm => ?_⟩
  have hs : ∀x∈D.region,|smooth f n x-smooth f m x|≤2*η := by
    intro x _
    have hn' : |smooth f n x-f x|<η := by simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hN n hn x
    have hm' : |f x-smooth f m x|<η := by simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hN m hm x
    exact (abs_sub_le (smooth f n x) (f x) (smooth f m x)).trans (by linarith)
  exact (approximant_dist D hc hf hR.le (by positivity) hgeometry n m hs).trans_lt
    (by nlinarith [sq_nonneg R])

/-- Canonical Banach-limit construction, with no assumed PDE solvability. -/
def solution (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) : ℂ →ᵇ ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (approximants_cauchy D hc hf))

theorem solution_tendsto (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    Tendsto (approximant D hc hf) atTop (𝓝 (solution D hc hf)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (approximants_cauchy D hc hf))

theorem solution_uniform (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    TendstoUniformly (fun n => (approximant D hc hf n : ℂ → ℝ))
      (solution D hc hf) atTop :=
  BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (solution_tendsto D hc hf)

theorem boundary (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    {x : ℂ} (hx : x∈frontier D.region) : solution D hc hf x=0 := by
  have h := (solution_uniform D hc hf).tendsto_at x
  have he : (fun n => approximant D hc hf n x) = (fun _ : ℕ => (0:ℝ)) :=
    funext fun n => approximant_boundary D hc hf n hx
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem off (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    {x : ℂ} (hx : x∉closure D.region) : solution D hc hf x=0 := by
  have h := (solution_uniform D hc hf).tendsto_at x
  have he : (fun n => approximant D hc hf n x) = (fun _ : ℕ => (0:ℝ)) :=
    funext fun n => approximant_off D hc hf n hx
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem solution_tsupport (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    tsupport (solution D hc hf : ℂ → ℝ) ⊆ closure D.region := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra H
  exact hx (off D hc hf H)

/-- Full-domain weak Poisson equation for a merely continuous compact source,
proved by limits of the actual smooth-source equations. -/
theorem weak_pairing (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hs : tsupport φ⊆D.region) :
    (∫x : ℂ,solution D hc hf x*Laplacian.laplacian φ x)=
      ∫x : ℂ,(-f x)*φ x := by
  have hΔ : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun _ => hφ.contDiffAt.continuousAt_laplacian)
  have hleft := pairing_tendsto D.compact hΔ.continuousOn
    (solution D hc hf).continuous (fun n => (approximant D hc hf n).continuous)
    (solution_tsupport D hc hf) (Eventually.of_forall (field_tsupport D f))
    (solution_uniform D hc hf)
  obtain ⟨K,hK,_,hsK,hsn⟩ := eventually_support hc isOpen_univ (subset_univ _)
  have hright := pairing_tendsto hK hφ.continuous.continuousOn hf
    (fun n => (smooth_contDiff hf n).continuous) hsK hsn (smooth_uniform hf hc)
  have he (n : ℕ) :
      (∫x : ℂ,Laplacian.laplacian φ x*approximant D hc hf n x) =
        -(∫x : ℂ,φ x*smooth f n x) := by
    have hp := GeneralDomainPoisson.weak_pairing D (g := fun _ => 0) (smooth_compact hc n)
      ((smooth_contDiff hf n).of_le (by simp)) continuousOn_const hφ hφc hs
    calc
      _ = ∫x : ℂ,GeneralDomainPoisson.solution D (smooth f n) (fun _ => 0) x*
          Laplacian.laplacian φ x := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x∈closure D.region
        · rw [approximant_on D hc hf n hx,mul_comm]
        · have hz : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
            (fun H => hx (subset_closure (hs
              (PDELib.External.DifferentialGeometry.Analysis.tsupport_laplacian_subset φ H))))
          simp [hz]
      _ = ∫x : ℂ,(-smooth f n x)*φ x := hp
      _ = _ := by simp only [mul_comm, mul_neg,integral_neg]
  have E := tendsto_nhds_unique hleft ((hright.neg).congr' (Eventually.of_forall fun n => (he n).symm))
  simpa only [neg_mul,mul_comm, mul_neg,integral_neg] using E

theorem smooth_weak (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    PDELibNextR22.SmoothWeakEquation.SmoothWeakOn D.region
      (solution D hc hf) (fun _ => 0) (fun x => -f x) := by
  intro φ hφ hφc hs
  simpa only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero] using
    weak_pairing D hc hf (hφ.of_le (by simp)) hφc hs

/-- A genuinely nonzero original-source pairing forces a nonzero actual
interior solution, directly from the proved distribution equation. -/
theorem nonzero_of_pairing (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hs : tsupport φ⊆D.region) (hpair : (∫x : ℂ,f x*φ x)≠0) :
    ∃x∈D.region,solution D hc hf x≠0 := by
  by_contra H
  push Not at H
  have he : (fun x : ℂ => solution D hc hf x*Laplacian.laplacian φ x)=0 := by
    funext x
    by_cases hx : x∈D.region
    · simp [H x hx]
    · have hzero : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hs
          (PDELib.External.DifferentialGeometry.Analysis.tsupport_laplacian_subset φ ht)))
      simp [hzero]
  have hp := weak_pairing D hc hf hφ hφc hs
  rw [he] at hp
  change (∫x : ℂ,(0:ℝ)) = _ at hp
  rw [integral_zero] at hp
  have hi : (∫x : ℂ,f x*φ x)=0 := by
    simpa only [neg_mul,integral_neg,eq_neg_iff_add_eq_zero,zero_add] using hp
  exact hpair hi

end PDELibNextR24.GeneralDomainContinuousPoisson
