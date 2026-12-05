module

public import PDELib.Examples.DirichletMountainPass
public import PDELib.FunctionSpaces.Sobolev.DirichletMarkov
public import PDELib.Variational.NonnegativeMountainPass

/-! # Nonnegative subcritical Dirichlet solutions / 非负次临界解
The absolute-value contraction in H¹₀ selects a nonnegative Sobolev extremizer
and preserves both its weak equation and the least path level. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open PDELib.FunctionSpaces.Sobolev PDELib.Variational PDELib.Variational.MountainPass

namespace PDELib.Examples
set_option maxHeartbeats 1000000

/-- A nontrivial almost-everywhere nonnegative weak solution realizes the least of the path maxima. -/
def HasNonnegativeDirichletMountainPass {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (q : ℝ) : Prop :=
  ∃ u : H10 hΩ, H10.toL2 hΩ u ≠ 0 ∧ (∀ᵐ x ∂volume.restrict Ω, 0 ≤ H10.toL2 hΩ u x) ∧
    MemLp (H10.toL2 hΩ u) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    (∀ v : H10 hΩ, (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, |H10.toL2 hΩ u x|^(q-2) * H10.toL2 hΩ u x * H10.toL2 hΩ v x) ∧
    0 < dirichletPowerEnergy hΩ q u ∧
    IsLeast (pathPeaks (dirichletPowerEnergy hΩ q)) (dirichletPowerEnergy hΩ q u)

/-- Transfer a Markov value map, compact power embedding and gradient-energy isomorphism
to a nonnegative solution of the physical equation at the least path peak. -/
theorem nonnegative_mountainPass_of_inclusion {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H10 hΩ ≃L[ℝ] H) (hform : ∀ u v : H10 hΩ, inner ℝ (e u) (e v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x)
    (I : H10 hΩ →L[ℝ] DomainLp (ENNReal.ofReal q) Ω) (hc : IsCompactOperator I)
    (hinj : Function.Injective I)
    (hae : ∀ v : H10 hΩ, I v =ᵐ[volume.restrict Ω] H10.toL2 hΩ v)
    (habs : ∀ w : H10 hΩ, ∃ z : H10 hΩ, H10.toL2 hΩ z = |H10.toL2 hΩ w| ∧ ‖e z‖ ≤ ‖e w‖) :
    HasNonnegativeDirichletMountainPass hΩ q := by
  let j := I.comp e.symm.toContinuousLinearMap
  have hcompact : IsCompactOperator j := hc.comp_clm _
  have hJn : j ≠ 0 := by
    obtain ⟨v, hv⟩ := H10.exists_toL2_ne_zero hΩ hne
    intro he
    have hz : j (e v) = 0 := by rw [he]; rfl
    have hv' : I v = I 0 := by simpa [j] using hz
    exact hv (by rw [hinj hv', map_zero])
  have hmarkov (a : H) : ∃ z : H, j z = |j a| ∧ ‖z‖ ≤ ‖a‖ := by
    obtain ⟨z, hz, hle⟩ := habs (e.symm a)
    refine ⟨e z, ?_, (e.apply_symm_apply a) ▸ hle⟩
    change I (e.symm (e z)) = |I (e.symm a)|
    rw [e.symm_apply_apply]
    apply Lp.ext
    have hv := hae z
    rw [hz] at hv
    filter_upwards [hv, hae (e.symm a), Lp.coeFn_abs (H10.toL2 hΩ (e.symm a)),
      Lp.coeFn_abs (I (e.symm a))] with x hvx hax hh hk
    rw [hvx, hh, hk, hax]
  obtain ⟨w, hw, hnonneg, heq, hpos, hpass⟩ :=
    exists_nonnegative_critical_at_pass hq j hcompact hJn hmarkov
  let u := e.symm w
  have huv : I u ≠ 0 := hw
  have hu_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ H10.toL2 hΩ u x := by
    change (∀ᵐ x ∂volume.restrict Ω, 0 ≤ I u x) at hnonneg
    filter_upwards [hnonneg, hae u] with x hx hy
    rwa [← hy]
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
  refine ⟨u, hu2, hu_nn, (Lp.memLp (I u)).ae_eq (hae u), hweak, huE ▸ hpos, ?_⟩
  have heqPaths := @pathPeaks_comp_equiv (H10 hΩ) H inferInstance inferInstance
    inferInstance inferInstance e (energy j)
  have hpaths : pathPeaks (dirichletPowerEnergy hΩ q) = pathPeaks (energy j) :=
    (congrArg (pathPeaks (H := H10 hΩ)) henergy).trans heqPaths
  exact (congrArg₂ (fun S c => IsLeast S c) hpaths huE).mpr hpass

theorem nonnegative_mountainPass_of_gradient_equiv {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hd : 2 < (d : ℝ)) {q : ℝ} (hq : 2 < q) (hcritical : q < (d : ℝ) * 2 / (d - 2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H10 hΩ ≃L[ℝ] H) (hform : ∀ u v : H10 hΩ, inner ℝ (e u) (e v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x)
    (habs : ∀ w : H10 hΩ, ∃ z : H10 hΩ, H10.toL2 hΩ z = |H10.toL2 hΩ w| ∧ ‖e z‖ ≤ ‖e w‖) :
    HasNonnegativeDirichletMountainPass hΩ q := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hq' : ENNReal.ofReal q < ENNReal.ofReal ((d : ℝ) * 2 / (d - 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcritical
  exact nonnegative_mountainPass_of_inclusion hΩ hne hq e hform
    (H10.subcriticalInclusion hΩ hb hd hq')
    (H10.isCompactOperator_subcriticalInclusion hΩ hb hd hq')
    (H10.subcriticalInclusion_injective hΩ hb hd hq')
    (H10.subcriticalInclusion_ae hΩ hb hd hq') habs

/-- Every nonempty bounded open domain in dimension at least three has a nonzero
nonnegative weak solution at the least path peak for every subcritical power. -/
theorem exists_nonnegative_dirichlet_mountainPass {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hd : 2 < (d : ℝ)) {q : ℝ} (hq : 2 < q) (hcritical : q < (d : ℝ)*2/(d-2)) :
    HasNonnegativeDirichletMountainPass hΩ q := by
  let : NeZero d := ⟨by intro h; subst d; norm_num at hd⟩
  let : CompleteSpace (DirichletGradient.Energy hΩ) := DirichletGradient.complete hΩ hb hd
  exact nonnegative_mountainPass_of_gradient_equiv hΩ hb hne hd hq hcritical
    (DirichletGradient.equiv hΩ hb hd) (DirichletGradient.dirichlet_form hΩ hb hd)
    (DirichletMarkov.exists_abs hΩ hb hd)

end PDELib.Examples
