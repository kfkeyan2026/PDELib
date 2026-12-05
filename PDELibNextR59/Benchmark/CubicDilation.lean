module

public import PDELib.Examples.NonnegativeDirichlet
public import PDELibNext.Elliptic.DirichletDilation

/-!
# Dilation of actual three-dimensional subcritical cubic solutions

The starting function is a nonzero nonnegative Dirichlet mountain-pass solution.
On the scaled domain we verify the distributional gradient and the nonlinear
weak equation against every smooth compact test, together with the exact positive
mass and Dirichlet energy. No minimax identification on the new domain is assumed.
PDELib original research extension, using the project's Sobolev, mountain-pass
and dilation modules and mathlib's Lebesgue change-of-variables theorem.
-/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped Pointwise ENNReal
open PDELib.FunctionSpaces.Sobolev PDELib.Examples

namespace PDELibNextR59.CubicDilation

abbrev Space := EuclideanSpace ℝ (Fin 3)

def coordinateDerivative (φ : Space → ℝ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

def mass (Ω : Set Space) (u : Space → ℝ) : ℝ := ∫ x in Ω, (u x)^4

def gradEnergy (Ω : Set Space) (g : Fin 3 → Space → ℝ) : ℝ :=
  ∑ i : Fin 3, ∫ x in Ω, (g i x)^2

/-- Both the distributional meaning of the listed gradients and the nonlinear equation. -/
def Weak (Ω : Set Space) (u : Space → ℝ) (g : Fin 3 → Space → ℝ) : Prop :=
  (∀ (φ : H1Test Ω) (i : Fin 3), (∫ x in Ω, u x*coordinateDerivative φ.toFun i x) =
    -(∫ x in Ω, g i x*φ.toFun x)) ∧
  ∀ φ : H1Test Ω, (∑ i : Fin 3, ∫ x in Ω, g i x*coordinateDerivative φ.toFun i x) =
    ∫ x in Ω, (u x)^3*φ.toFun x

/-- Cubic scaling applied to any representative on the original physical domain. -/
def rescale (r c : ℝ) (f : Space → ℝ) (x : Space) : ℝ := c*f (r⁻¹ • x)

private def pullTest {Ω : Set Space} {r : ℝ} (hr : 0 < r) (φ : H1Test (r • Ω)) : H1Test Ω where
  toFun x := φ.toFun (r • x)
  smooth := φ.smooth.comp (contDiff_id.const_smul r)
  compact := φ.compact.comp_smul (c := r) hr.ne'
  support_subset := by
    intro x hx
    have hh : r • x ∈ r • Ω := φ.support_subset
      (tsupport_comp_subset_preimage (f := fun y : Space => r • y) φ.toFun (continuous_const_smul _) hx)
    simpa only [inv_smul_smul₀ hr.ne'] using (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' Ω _).1 hh

private theorem partial_pull {Ω : Set Space} {r : ℝ} (hr : 0 < r) (φ : H1Test (r • Ω))
    (i : Fin 3) (y : Space) :
    coordinateDerivative (pullTest hr φ).toFun i y = r*coordinateDerivative φ.toFun i (r • y) := by
  let T : Space →L[ℝ] Space := r • ContinuousLinearMap.id ℝ Space
  have hd := (φ.smooth.differentiable (by simp) (T y)).hasFDerivAt.comp y T.hasFDerivAt
  change fderiv ℝ (φ.toFun ∘ T) y _ = _
  rw [hd.fderiv]
  simp [T,coordinateDerivative]

private theorem change_volume {Ω : Set Space} {r : ℝ} (hr : 0 < r) (f : Space → ℝ) :
    (∫ x in r • Ω, f (r⁻¹ • x)) = r^3 * ∫ x in Ω, f x := by
  have H := Measure.setIntegral_comp_smul volume f (r • Ω) (inv_ne_zero hr.ne')
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,abs_of_pos (pow_pos hr _),
    ← mul_smul, inv_mul_cancel₀ hr.ne',one_smul,smul_eq_mul] at H
  exact H

private theorem pairing {Ω : Set Space} {r : ℝ} (hr : 0 < r) (c : ℝ)
    (f v : Space → ℝ) :
    (∫ x in r • Ω, rescale r c f x*v x) = c*(r^3*(∫ y in Ω, f y*v (r • y))) := by
  simp only [rescale,mul_assoc,integral_const_mul]
  congr 1
  simpa only [smul_inv_smul₀ hr.ne'] using
    (change_volume (Ω:=Ω) hr (fun y => f y*v (r • y)))

private theorem pull_pair {Ω : Set Space} {r : ℝ} (hr : 0 < r) (φ : H1Test (r • Ω))
    (f : Space → ℝ) (i : Fin 3) :
    (∫ y in Ω, f y*coordinateDerivative (pullTest hr φ).toFun i y) =
      r*(∫ y in Ω, f y*coordinateDerivative φ.toFun i (r • y)) := by
  simp_rw [partial_pull, mul_left_comm (f _) r, integral_const_mul]

/-- Dilation takes a cubic distributional solution to a cubic distributional
solution, including identification of its rescaled weak gradients. -/
theorem weak_rescale {Ω : Set Space} {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hf : Weak Ω f g) {r : ℝ} (hr : 0 < r) :
    Weak (r • Ω) (rescale r r⁻¹ f) (fun i => rescale r (r⁻¹^2) (g i)) := by
  constructor
  · intro φ i
    have h := hf.1 (pullTest hr φ) i
    rw [pull_pair] at h
    change r*(∫ x in Ω, f x*coordinateDerivative φ.toFun i (r • x)) =
      -(∫ x in Ω, g i x*φ.toFun (r • x)) at h
    rw [pairing hr,pairing hr]
    field_simp [hr.ne'] at *
    linear_combination h
  · intro φ
    have h := hf.2 (pullTest hr φ)
    simp_rw [pull_pair, ← Finset.mul_sum] at h
    change r*(∑ i : Fin 3, ∫ x in Ω, g i x*coordinateDerivative φ.toFun i (r • x)) =
      ∫ x in Ω, (f x)^3*φ.toFun (r • x) at h
    have hv (x : Space) : (rescale r r⁻¹ f x)^3 = rescale r (r⁻¹^3) (fun y => (f y)^3) x :=
      mul_pow _ _ _
    simp_rw [hv,pairing hr, ← Finset.mul_sum]
    field_simp [hr.ne'] at *
    linarith

/-- Spatial scaling preserves finite Lebesgue norms on the actual scaled domain. -/
theorem memLp_rescale {Ω : Set Space} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} {f : Space → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    MemLp (rescale r c f) p (volume.restrict (r • Ω)) := by
  have pre : (fun x : Space => r⁻¹ • x) ⁻¹' Ω = r • Ω := by
    ext x
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' Ω x).symm
  have hmap := Measure.restrict_map (μ:=volume) (measurable_const_smul (r⁻¹ : ℝ) :
    Measurable (fun x : Space => r⁻¹ • x)) hΩ
  rw [pre,Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),Measure.restrict_smul] at hmap
  have hh : MemLp f p ((volume.restrict (r • Ω)).map (fun x : Space => r⁻¹ • x)) := by
    rw [← hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (hh.comp_of_map (measurable_const_smul _).aemeasurable).const_mul c

/-- Exact physical fourth-power mass and exact Dirichlet energy of the scaled fields. -/
theorem integrals_rescale (Ω : Set Space) (f : Space → ℝ) (g : Fin 3 → Space → ℝ)
    {r : ℝ} (hr : 0 < r) :
    mass (r • Ω) (rescale r r⁻¹ f) = r⁻¹ * mass Ω f ∧
    gradEnergy (r • Ω) (fun i => rescale r (r⁻¹^2) (g i)) = r⁻¹ * gradEnergy Ω g := by
  have norm (k : ℝ) (s : ℕ) (z : Space → ℝ) :
      (∫ x in r • Ω, (rescale r k z x)^s) = (k^s*r^3)*(∫ y in Ω, (z y)^s) := by
    simp only [rescale,mul_pow,integral_const_mul]
    rw [change_volume (Ω:=Ω) hr (fun y => (z y)^s), mul_assoc]
  constructor
  · unfold mass
    rw [norm]
    field_simp [hr.ne']
  · unfold gradEnergy
    simp_rw [norm, ← Finset.mul_sum]
    field_simp [hr.ne']

private theorem cubic_power (t : ℝ) : |t|^((4:ℝ)-2)*t = t^3 := by
  rw [show (4:ℝ)-2=2 by norm_num, Real.rpow_two,sq_abs]
  ring

/-- Transport the actual bounded-domain mountain-pass witness. Its positive
nonlinear mass is inherited for every scale and equals the Dirichlet energy.
The source retains zero trace and its variational characterization. -/
theorem exists_dilated_solution {Ω : Set Space} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ u : H10 hΩ, let f : Space → ℝ := H10.toL2 hΩ u
      let g : Fin 3 → Space → ℝ := fun i => H1.partialL2 i u.val
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x) ∧ 0 < mass Ω f ∧
      IsLeast (PDELib.Variational.MountainPass.pathPeaks (dirichletPowerEnergy hΩ 4))
        (dirichletPowerEnergy hΩ 4 u) ∧
      ∀ r : ℝ, 0 < r →
        MemH1 (rescale r r⁻¹ f) (r • Ω) ∧
        Weak (r • Ω) (rescale r r⁻¹ f) (fun i => rescale r (r⁻¹^2) (g i)) ∧
        gradEnergy (r • Ω) (fun i => rescale r (r⁻¹^2) (g i)) =
          mass (r • Ω) (rescale r r⁻¹ f) ∧
        mass (r • Ω) (rescale r r⁻¹ f) = r⁻¹*mass Ω f := by
  obtain ⟨u,_,hu,_,Hw,Hpos,Hleast⟩ := exists_nonnegative_dirichlet_mountainPass
    hΩ hb hne (by norm_num) (q:=4) (by norm_num) (by norm_num)
  let f : Space → ℝ := H10.toL2 hΩ u
  let g : Fin 3 → Space → ℝ := fun i => H1.partialL2 i u.val
  have balance : gradEnergy Ω g = mass Ω f := by
    have h := Hw u
    simp_rw [cubic_power, ← pow_succ] at h
    simpa only [gradEnergy,mass,g,f,sq] using h
  have positive : 0 < mass Ω f := by
    have h4 (t : ℝ) : |t|^(4:ℝ) = t^4 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact (Even.pow_abs (by decide : Even 4) t)
    change 0 < gradEnergy Ω g/2 - (∫ x in Ω, |f x|^(4:ℝ))/4 at Hpos
    simp_rw [h4] at Hpos
    change 0 < gradEnergy Ω g/2 - mass Ω f/4 at Hpos
    rw [balance] at Hpos
    linarith
  have weak : Weak Ω f g := by
    constructor
    · exact fun φ i => H1.weakPartialIdentity u.val i φ.toFun φ.smooth φ.compact φ.support_subset
    · intro φ
      let v : H10 hΩ := ⟨φ.toH1 hΩ, (smoothH1Submodule hΩ).le_topologicalClosure ⟨φ,rfl⟩⟩
      have ht := Hw v
      simp_rw [cubic_power] at ht
      have h1 (i : Fin 3) :
          (∫ x in Ω, g i x*(H1.partialL2 i v.val x)) = ∫ x in Ω, g i x*coordinateDerivative φ.toFun i x := by
        apply integral_congr_ae
        filter_upwards [φ.toH1_partialL2_ae hΩ i] with x hx using congrArg (g i x * ·) hx
      have h2 : (∫ x in Ω, (f x)^3*H10.toL2 hΩ v x) = ∫ x in Ω, (f x)^3*φ.toFun x := by
        apply integral_congr_ae
        filter_upwards [φ.toH1_toL2_ae hΩ] with x hx using congrArg ((f x)^3 * ·) hx
      change (∑ i : Fin 3, ∫ x in Ω, g i x*H1.partialL2 i v.val x) = _ at ht
      simpa only [h1,← h2] using ht
  refine ⟨u,hu,positive,Hleast,?_⟩
  intro r hr
  have hw := weak_rescale weak hr
  refine ⟨memW1p_iff_components.mpr ⟨by norm_num, ?_, ?_⟩,hw,?_,?_⟩
  · exact memLp_rescale hΩ.measurableSet (Lp.memLp (H10.toL2 hΩ u)) hr _
  · intro i
    refine ⟨rescale r (r⁻¹^2) (g i), memLp_rescale hΩ.measurableSet (Lp.memLp (H1.partialL2 i u.val)) hr (r⁻¹^2), ?_⟩
    exact fun φ hs hc hsub => hw.1 ⟨φ,hs,hc,hsub⟩ i
  · exact (integrals_rescale Ω f g hr).2.trans ((congrArg (r⁻¹ * ·) balance).trans (integrals_rescale Ω f g hr).1.symm)
  · exact (integrals_rescale Ω f g hr).1

end PDELibNextR59.CubicDilation
