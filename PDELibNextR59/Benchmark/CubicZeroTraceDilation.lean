module

public import PDELibNextR59.Benchmark.CubicDilation
public import PDELibNextR59.Benchmark.CubicEnergyTests

/-!
# Dilation on the actual closed Dirichlet Sobolev space

PDELib original extension. The images of the defining compact smooth
approximations converge in the function and in every weak-gradient component.
The construction uses PDELib's Sobolev graph and its DirichletDilation tests
together with mathlib's Haar measure and Lebesgue seminorm transformation.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Pointwise
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.DirichletDilation
open PDELibNextR59.CubicDilation

namespace PDELibNextR59.CubicZeroTraceDilation

set_option maxHeartbeats 1800000

private def jacobian (r c : ℝ) : ℝ≥0∞ :=
  ‖c‖ₑ * (ENNReal.ofReal (r^3)) ^ ((1/(2:ℝ≥0∞)).toReal)

private theorem jacobian_ne_top (r c : ℝ) : jacobian r c ≠ ⊤ :=
  ENNReal.mul_ne_top (by finiteness)
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)

private theorem map_inverse {Ω : Set Space} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r) :
    (volume.restrict (r • Ω)).map (fun x : Space => r⁻¹ • x) =
      ENNReal.ofReal (r^3) • volume.restrict Ω := by
  let T : Space → Space := fun x => r⁻¹ • x
  have pre : T ⁻¹' Ω = r • Ω := by
    ext x
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' Ω x).symm
  have map_eq := Measure.restrict_map (μ:=volume) (measurable_const_smul (r⁻¹ : ℝ) :
      Measurable T) hΩ.measurableSet
  rw [pre,Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),Measure.restrict_smul,
    finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos hr _)] at map_eq
  exact map_eq.symm

private theorem norm_scale {Ω : Set Space} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r)
    (c : ℝ) (f : Space → ℝ) :
    eLpNorm (rescale r c f) 2 (volume.restrict (r • Ω)) =
      jacobian r c * eLpNorm f 2 (volume.restrict Ω) := by
  let T : Space → Space := fun x => r⁻¹ • x
  change eLpNorm (c • (f ∘ T)) _ _ = _
  rw [eLpNorm_const_smul, ← (measurableEmbedding_const_smul₀ (inv_ne_zero hr.ne') :
    MeasurableEmbedding T).eLpNorm_map_measure, map_inverse hΩ hr,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  simp only [jacobian,smul_eq_mul,mul_assoc]

/-- Scaling one component preserves convergence to its transformed representative. -/
private theorem component_tendsto {Ω : Set Space} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r)
    (c : ℝ) {s : ℕ → DomainL2 Ω} {u : DomainL2 Ω} {f : ℕ → Space → ℝ}
    {t : ℕ → DomainL2 (r • Ω)} {v : DomainL2 (r • Ω)}
    (hs : ∀ n, s n =ᵐ[volume.restrict Ω] f n)
    (ht : ∀ n, t n =ᵐ[volume.restrict (r • Ω)] rescale r c (f n))
    (hv : v =ᵐ[volume.restrict (r • Ω)] rescale r c u)
    (hu : Tendsto s atTop (𝓝 u)) : Tendsto t atTop (𝓝 v) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu ⊢
  have H := ((ENNReal.continuousAt_const_mul (a:=jacobian r c) (b:=0)
    (Or.inl (jacobian_ne_top r c))).tendsto.comp hu)
  rw [mul_zero] at H
  apply (Filter.tendsto_congr (fun n => ?_)).mpr H
  calc
    eLpNorm (⇑(t n) - ⇑v) 2 _ = eLpNorm (rescale r c (f n - ⇑u)) 2 _ := by
      apply eLpNorm_congr_ae
      filter_upwards [ht n,hv] with x hx hy
      change t n x - v x = _
      rw [hx,hy]
      exact (mul_sub _ _ _).symm
    _ = _ := (norm_scale hΩ hr c _).trans (congrArg (jacobian r c * ·)
      (eLpNorm_congr_ae ((hs n).symm.sub EventuallyEq.rfl)))

/-- Spatial dilation with arbitrary amplitude sends H¹₀ to H¹₀.
It also identifies the function and each distributional derivative as physical
a.e. representatives on the new domain. -/
theorem exists_zeroTrace_rescale {Ω : Set Space} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r)
    (c : ℝ) (u : H10 hΩ) :
    ∃ v : H10 (hΩ.smul₀ hr.ne'),
      H10.toL2 (hΩ.smul₀ hr.ne') v =ᵐ[volume.restrict (r • Ω)]
        rescale r c (H10.toL2 hΩ u) ∧
      ∀ i : Fin 3, H1.partialL2 i v.val =ᵐ[volume.restrict (r • Ω)]
        rescale r (c*r⁻¹) (H1.partialL2 i u.val) := by
  let hR := hΩ.smul₀ hr.ne'
  obtain ⟨φ,hlim⟩ := H10.exists_smooth_approx hΩ u
  have limits := (H1.tendsto_iff _ _).mp hlim
  let ψ (n : ℕ) := (test (φ n) hr).smul c
  let f := rescale r c (H10.toL2 hΩ u)
  let g (i : Fin 3) := rescale r (c*r⁻¹) (H1.partialL2 i u.val)
  have hf := memLp_rescale hΩ.measurableSet (Lp.memLp (H10.toL2 hΩ u)) hr c
  have hg (i : Fin 3) := memLp_rescale hΩ.measurableSet (Lp.memLp (H1.partialL2 i u.val)) hr (c*r⁻¹)
  let z : H1Ambient (r • Ω) := (hf.toLp f,fun i => (hg i).toLp (g i))
  have vlim : Tendsto (fun n => ((ψ n).toH1 hR).val) atTop (𝓝 z) := by
    rw [Prod.tendsto_iff]
    constructor
    · exact component_tendsto hΩ hr c (fun n => (φ n).toH1_toL2_ae hΩ)
        (fun n => (ψ n).toH1_toL2_ae hR) hf.coeFn_toLp limits.1
    · rw [tendsto_pi_nhds]
      intro i
      apply component_tendsto hΩ hr (c*r⁻¹) (fun n => (φ n).toH1_partialL2_ae hΩ i)
        _ (hg i).coeFn_toLp (limits.2 i)
      intro n
      apply ((ψ n).toH1_partialL2_ae hR i).trans
      apply Eventually.of_forall
      intro x
      change fderiv ℝ (c • (test (φ n) hr).toFun) x _ = _
      rw [fderiv_const_smul (by exact (test (φ n) hr).smooth.differentiable (by simp) x)]
      simp only [smul_apply,smul_eq_mul,derivative_test,rescale,mul_assoc]
  have hz : z ∈ h1Graph (r • Ω) := (isClosed_h1Graph _).mem_of_tendsto
    vlim (.of_forall fun n => ((ψ n).toH1 hR).property)
  let w : H1 (r • Ω) := ⟨z,hz⟩
  have wlim : Tendsto (fun n => (ψ n).toH1 hR) atTop (𝓝 w) := tendsto_subtype_rng.mpr vlim
  have hw : w ∈ (smoothH1Submodule hR).topologicalClosure :=
    mem_closure_of_tendsto wlim (.of_forall fun n => ⟨ψ n,rfl⟩)
  exact ⟨⟨w,hw⟩,hf.coeFn_toLp,fun i => (hg i).coeFn_toLp⟩

/-- The compact-test weak equation depends only on its Sobolev classes. -/
theorem weak_congr_ae {Ω : Set Space} {f F : Space → ℝ} {g G : Fin 3 → Space → ℝ}
    (h : Weak Ω f g) (hf : f =ᵐ[volume.restrict Ω] F)
    (hg : ∀ i, g i =ᵐ[volume.restrict Ω] G i) : Weak Ω F G := by
  have pair (p q t : Space → ℝ) (he : p =ᵐ[volume.restrict Ω] q) :
      (∫ x in Ω, p x*t x) = ∫ x in Ω, q x*t x :=
    integral_congr_ae (he.mul EventuallyEq.rfl)
  constructor
  · intro φ i
    rw [← pair _ _ _ hf, ← pair _ _ _ (hg i)]
    exact h.1 φ i
  · intro φ
    have eq (i : Fin 3) := pair _ _ (coordinateDerivative φ.toFun i) (hg i)
    simp_rw [← eq]
    exact (h.2 φ).trans (pair (fun x => (f x)^3) (fun x => (F x)^3) φ.toFun (hf.fun_comp (·^3)))

/-- Each member of the cubic family lies in the true zero-trace closure on the
dilated domain. It is nonnegative, solves the PDE against every zero-trace energy test, and
has exactly the positive mass of the source divided by the spatial scale. -/
theorem exists_dilated_zeroTrace_solution {Ω : Set Space} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ u : H10 hΩ, 0 < mass Ω (H10.toL2 hΩ u) ∧
      ∀ (r : ℝ) (hr : 0 < r), ∃ v : H10 (hΩ.smul₀ hr.ne'),
        let f := H10.toL2 (hΩ.smul₀ hr.ne') v
        (f : Space → ℝ) =ᵐ[volume.restrict (r • Ω)] rescale r r⁻¹ (H10.toL2 hΩ u) ∧
        (∀ i : Fin 3, H1.partialL2 i v.val =ᵐ[volume.restrict (r • Ω)]
          rescale r (r⁻¹^2) (H1.partialL2 i u.val)) ∧
        (∀ᵐ x ∂volume.restrict (r • Ω), 0 ≤ f x) ∧
        Weak (r • Ω) f (fun i => H1.partialL2 i v.val) ∧
        (∀ w : H10 (hΩ.smul₀ hr.ne'),
          (∑ i : Fin 3, ∫ x in r • Ω, H1.partialL2 i v.val x * H1.partialL2 i w.val x) =
            ∫ x in r • Ω, (f x)^3 * H10.toL2 (hΩ.smul₀ hr.ne') w x) ∧
        mass (r • Ω) f = r⁻¹ * mass Ω (H10.toL2 hΩ u) := by
  obtain ⟨u,hnonneg,hmass,_,hu⟩ := exists_dilated_solution hΩ hb hne
  refine ⟨u,hmass,?_⟩
  intro r hr
  obtain ⟨v,hf,hg⟩ := exists_zeroTrace_rescale hΩ hr r⁻¹ u
  simp only [← sq] at hg
  obtain ⟨_,hw,_,hm⟩ := hu r hr
  have hweak := weak_congr_ae hw hf.symm (fun i => (hg i).symm)
  refine ⟨v,hf,hg,?_,hweak,PDELibNextR59.CubicEnergyTests.all_tests _ v hweak,?_⟩
  · have hmap : ∀ᵐ x ∂(volume.restrict (r • Ω)).map (fun y : Space => r⁻¹ • y),
        0 ≤ H10.toL2 hΩ u x := by
      rw [map_inverse hΩ hr]
      exact Measure.ae_smul_measure hnonneg _
    filter_upwards [hf,ae_of_ae_map (measurable_const_smul (r⁻¹:ℝ)).aemeasurable hmap] with x hx hh
    rw [hx]
    exact mul_nonneg (inv_nonneg.mpr hr.le) hh
  · exact (integral_congr_ae (hf.fun_comp (·^4))).trans hm

end PDELibNextR59.CubicZeroTraceDilation
