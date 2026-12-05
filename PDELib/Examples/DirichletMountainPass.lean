module

public import PDELib.Examples.SubcriticalPowerDomain
public import PDELib.Variational.PowerMountainPass

/-! # Least path-maximum for a subcritical Dirichlet equation
On every bounded nonempty open domain in dimension greater than two, the
power-law weak equation has a solution exactly at the mountain-pass level
of the physical integral energy on the zero-trace Sobolev space. 
用次临界紧嵌入构造任意非空有界欧氏开集上的幂次 Dirichlet 山路解。
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
open PDELib.FunctionSpaces.Sobolev PDELib.Variational PDELib.Variational.MountainPass

namespace PDELib.Examples
set_option maxHeartbeats 1000000

def dirichletPowerEnergy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (q : ℝ) (u : H10 hΩ) : ℝ :=
  (∑ i : Fin d, ∫ x in Ω, (H1.partialL2 i u.val x)^2) / 2 -
    (∫ x in Ω, |H10.toL2 hΩ u x| ^ q) / q

/-- A nonzero weak solution realizes the least of the actual path maxima. -/
def HasDirichletMountainPass {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (q : ℝ) : Prop :=
  ∃ u : H10 hΩ, H10.toL2 hΩ u ≠ 0 ∧ MemLp (H10.toL2 hΩ u) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    (∀ v : H10 hΩ, (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, |H10.toL2 hΩ u x|^(q-2) * H10.toL2 hΩ u x * H10.toL2 hΩ v x) ∧
    0 < dirichletPowerEnergy hΩ q u ∧
    IsLeast (pathPeaks (dirichletPowerEnergy hΩ q)) (dirichletPowerEnergy hΩ q u)

private theorem mountainPass_of_gradient_equiv {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hd : 2 < (d : ℝ)) {q : ℝ} (hq : 2 < q) (hcritical : q < (d : ℝ) * 2 / (d - 2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H10 hΩ ≃L[ℝ] H) (hform : ∀ u v : H10 hΩ, inner ℝ (e u) (e v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) :
    HasDirichletMountainPass hΩ q := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hq' : ENNReal.ofReal q < ENNReal.ofReal ((d : ℝ) * 2 / (d - 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcritical
  let I := H10.subcriticalInclusion hΩ hb hd hq'
  let j := I.comp e.symm.toContinuousLinearMap
  have hcompact : IsCompactOperator j := (H10.isCompactOperator_subcriticalInclusion hΩ hb hd hq').comp_clm _
  have hinj : Function.Injective I := H10.subcriticalInclusion_injective hΩ hb hd hq'
  have hJn : j ≠ 0 := by
    obtain ⟨v, hv⟩ := H10.exists_toL2_ne_zero hΩ hne
    intro he
    have hz : j (e v) = 0 := by rw [he]; rfl
    have hv' : I v = I 0 := by simpa [j] using hz
    exact hv (by rw [hinj hv', map_zero])
  obtain ⟨w, hw, _, heq, hpos, _, hpass⟩ := exists_critical_at_pass hq j hcompact hJn
  let u := e.symm w
  have huv : I u ≠ 0 := hw
  have hae (v : H10 hΩ) : I v =ᵐ[volume.restrict Ω] H10.toL2 hΩ v := H10.subcriticalInclusion_ae hΩ hb hd hq' v
  have hu2 : H10.toL2 hΩ u ≠ 0 := by
    intro hz
    apply huv
    apply Lp.ext
    have h := hae u
    rw [hz] at h
    exact h.trans ((Lp.coeFn_zero ℝ 2 _).trans (Lp.coeFn_zero ℝ (ENNReal.ofReal q) _).symm)
  have hweak (v : H10 hΩ) :
      (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
        ∫ x in Ω, |H10.toL2 hΩ u x| ^ (q - 2) * H10.toL2 hΩ u x * H10.toL2 hΩ v x := by
    rw [← hform]
    change inner ℝ (e (e.symm w)) (e v) = _
    rw [e.apply_symm_apply, heq]
    change (∫ x in Ω, |I u x| ^ (q - 2) * I u x * I (e.symm (e v)) x) = _
    rw [e.symm_apply_apply]
    apply integral_congr_ae
    filter_upwards [hae u, hae v] with x hx hy
    rw [hx, hy]
  have henergy : dirichletPowerEnergy hΩ q = energy j ∘ e := by
    funext z
    have hval : ‖I z‖^q = ∫ x in Ω, |H10.toL2 hΩ z x|^q :=
      (norm_power_eq_integral hq _).trans (integral_congr_ae (by
        filter_upwards [hae z] with x hx
        rw [hx]))
    have hgrad : (∑ i : Fin d, ∫ x in Ω, (H1.partialL2 i z.val x)^2) = ‖e z‖^2 := by
      simpa only [sq, real_inner_self_eq_norm_mul_norm] using (hform z z).symm
    change _ = ‖e z‖^2 / 2 - ‖I (e.symm (e z))‖^q / q
    rw [e.symm_apply_apply, dirichletPowerEnergy, hgrad, hval]
  have huE : dirichletPowerEnergy hΩ q u = energy j w := by
    rw [henergy]
    exact congrArg (energy j) (e.apply_symm_apply w)
  refine ⟨u, hu2, (Lp.memLp (I u)).ae_eq (hae u), hweak, huE ▸ hpos, ?_⟩
  have heqPaths := @pathPeaks_comp_equiv (H10 hΩ) H inferInstance inferInstance
    inferInstance inferInstance e (energy j)
  have hpaths : pathPeaks (dirichletPowerEnergy hΩ q) = pathPeaks (energy j) :=
    (congrArg (pathPeaks (H := H10 hΩ)) henergy).trans heqPaths
  exact (congrArg₂ (fun S c => IsLeast S c) hpaths huE).mpr hpass

/-- The full superquadratic Sobolev-subcritical range, for the Dirichlet
Laplacian and its actual integral energy on any bounded nonempty open set. -/
theorem exists_subcritical_dirichlet_mountainPass {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hd : 2 < (d : ℝ)) {q : ℝ} (hq : 2 < q) (hcritical : q < (d : ℝ)*2/(d-2)) :
    HasDirichletMountainPass hΩ q := by
  let : NeZero d := ⟨by intro h; subst d; norm_num at hd⟩
  let : CompleteSpace (DirichletGradient.Energy hΩ) := DirichletGradient.complete hΩ hb hd
  exact mountainPass_of_gradient_equiv hΩ hb hne hd hq hcritical
    (DirichletGradient.equiv hΩ hb hd) (DirichletGradient.dirichlet_form hΩ hb hd)

end PDELib.Examples
