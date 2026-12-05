module

public import PDELib.Elliptic.WeakComparison
public import PDELib.Variational.CompactMonotoneIteration
public import PDELib.FunctionSpaces.Sobolev.CompactOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The subsolution/supersolution method on an actual Euclidean Dirichlet
domain. The scalar nonlinearity may have any global Lipschitz constant.
An ordered pair of weak barriers yields the least weak solution between them
by a norm-convergent monotone iteration in L². 
在有界开集的零迹上下解之间，用单调 Poisson 迭代取得最小弱解，并在能量范数下收敛。
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
namespace PDELib.Elliptic.SemilinearBarriers
open PDELib.FunctionSpaces.Sobolev DirichletGradient WeakComparison
open Set MeasureTheory Filter Metric
open scoped NNReal Topology InnerProductSpace

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The energy weak equation, including the Dirichlet boundary condition in the solution space. -/
def Solves (hΩ : IsOpen Ω) (u : H10 hΩ) (f : DomainL2 Ω) : Prop :=
  ∀ v : H10 hΩ, inner ℝ (gradient hΩ u) (gradient hΩ v) = inner ℝ f (H10.toL2 hΩ v)

/-- The abstract pairing is precisely the gradient/source integral identity. -/
theorem solves_iff_integrals (hΩ : IsOpen Ω)
    (u : H10 hΩ) (f : DomainL2 Ω) : Solves hΩ u f ↔ ∀ v : H10 hΩ,
    (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, f x * H10.toL2 hΩ v x := by
  unfold Solves
  apply forall_congr'
  intro v
  have hp : inner ℝ (gradient hΩ u) (gradient hΩ v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall (fun x => by
      change H1.partialL2 i v.val x * H1.partialL2 i u.val x = _
      exact mul_comm _ _))
  have hf : inner ℝ f (H10.toL2 hΩ v) = ∫ x in Ω, f x * H10.toL2 hΩ v x := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hp,hf]

/-- A solution functional for −Δu = f, constructed with the Dirichlet gradient Hilbert structure. -/
theorem exists_poisson_operator (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    ∃ P : DomainL2 Ω →L[ℝ] H10 hΩ, ∀ f, Solves hΩ (P f) f := by
  let : CompleteSpace (Energy hΩ) := DirichletGradient.complete hΩ hb hd
  let e := DirichletGradient.equiv hΩ hb hd
  let j := (H10.toL2 hΩ).comp e.symm.toContinuousLinearMap
  refine ⟨e.symm.toContinuousLinearMap.comp j.adjoint, fun f v => ?_⟩
  change inner ℝ (e (e.symm (j.adjoint f))) (e v) = _
  rw [e.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  change _ = inner ℝ f (H10.toL2 hΩ v)
  simp [j]

/-- For an increasing Lipschitz reaction N with N(0)=0 and g∈L², ordered
distributional barriers yield a least energy solution of −Δu = g + N(u) in
their order interval. Neither a small Lipschitz constant nor an assumed compact
order interval is required. The approximations solve genuine Poisson equations. -/
theorem exists_least_between (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    (g : DomainL2 Ω) {N : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L N) (h0 : N 0 = 0)
    (hm : Monotone N) (lower upper : H10 hΩ) (hab : H10.toL2 hΩ lower ≤ H10.toL2 hΩ upper)
    (hlo : IsSubsolution hΩ lower (g + hL.compLp h0 (H10.toL2 hΩ lower)))
    (hhi : IsSupersolution hΩ upper (g + hL.compLp h0 (H10.toL2 hΩ upper))) :
    ∃ u : H10 hΩ, H10.toL2 hΩ u ∈ Icc (H10.toL2 hΩ lower) (H10.toL2 hΩ upper) ∧
      Solves hΩ u (g + hL.compLp h0 (H10.toL2 hΩ u)) ∧
      (∀ v : H10 hΩ, H10.toL2 hΩ v ∈ Icc (H10.toL2 hΩ lower) (H10.toL2 hΩ upper) →
        Solves hΩ v (g + hL.compLp h0 (H10.toL2 hΩ v)) → H10.toL2 hΩ u ≤ H10.toL2 hΩ v) ∧
      ∃ w : ℕ → H10 hΩ, w 0 = lower ∧
        (∀ n, Solves hΩ (w (n+1)) (g + hL.compLp h0 (H10.toL2 hΩ (w n)))) ∧
        Monotone (fun n => H10.toL2 hΩ (w n)) ∧
        Tendsto (fun n => H10.toL2 hΩ (w n)) atTop (𝓝 (H10.toL2 hΩ u)) ∧
        Tendsto w atTop (𝓝 u) := by
  let : NeZero d := ⟨by intro he; subst d; norm_num at hd⟩
  obtain ⟨P,hP⟩ := exists_poisson_operator hΩ hb hd
  let V := H10.toL2 hΩ
  let a := V lower
  let b := V upper
  let rhs (z : DomainL2 Ω) := g + hL.compLp h0 z
  let T (z : DomainL2 Ω) := V (P (rhs z))
  have hPsub (f : DomainL2 Ω) : IsSubsolution hΩ (P f) f := fun φ _ => (hP f (test hΩ φ)).le
  have hPsup (f : DomainL2 Ω) : IsSupersolution hΩ (P f) f := fun φ _ => (hP f (test hΩ φ)).ge
  have hTmono : Monotone T := by
    intro x y hxy
    apply compare hΩ hb hd _ (hPsub _) (hPsup _)
    change g + hL.compLp h0 x ≤ g + hL.compLp h0 y
    apply add_le_add le_rfl
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [(Lp.coeFn_le x y).mpr hxy,hL.coeFn_compLp h0 x,hL.coeFn_compLp h0 y]
      with t ht hx hy
    rw [hx,hy]
    exact hm ht
  have hlow : a ≤ T a := compare hΩ hb hd le_rfl hlo (hPsup _)
  have hhigh : T b ≤ b := compare hΩ hb hd le_rfl (hPsub _) hhi
  have hcont : Continuous T :=
    V.continuous.comp (P.continuous.comp (continuous_const.add (hL.continuous_compLp h0)))
  let R := ‖b-a‖+‖a‖
  have hbound (z : DomainL2 Ω) (hz : z ∈ Icc a b) : ‖z‖ ≤ R := by
    have hdiff : ‖z-a‖ ≤ ‖b-a‖ := by
      apply norm_le_norm_of_abs_le_abs
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hab)]
      exact sub_le_sub_right hz.2 _
    calc ‖z‖ = ‖(z-a)+a‖ := by rw [sub_add_cancel]
         _ ≤ ‖z-a‖+‖a‖ := norm_add_le .. 
         _ ≤ R := add_le_add hdiff le_rfl
  have hcompact : IsCompactOperator (V.comp P) := (H10.isCompactOperator_toL2 hΩ hb).comp_clm P
  obtain ⟨K,hK,hKR⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (V.comp P).toLinearMap) hcompact (‖g‖+(L:ℝ)*R)
  have hcover : MapsTo T (Icc a b) K := by
    intro z hz
    apply hKR
    refine ⟨rhs z,?_,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (norm_add_le ..).trans (add_le_add le_rfl
      ((hL.norm_compLp_le h0 z).trans (mul_le_mul_of_nonneg_left (hbound z hz) L.coe_nonneg)))
  obtain ⟨z,hz,hfix,hinc,hlim,hmin⟩ := PDELib.Variational.CompactMonotoneIteration.least
    hab T (hTmono.monotoneOn _) hcont.continuousOn hlow hhigh hK hcover
  let u := P (rhs z)
  have huv : V u = z := hfix
  have hu : Solves hΩ u (rhs (V u)) := by rw [huv]; exact hP _
  refine ⟨u, by change V u ∈ Icc a b; rwa [huv], hu, ?_, ?_⟩
  · intro v hv hsol
    rw [show H10.toL2 hΩ u = z from huv]
    apply hmin _ hv
    apply le_antisymm
    · exact compare hΩ hb hd le_rfl (hPsub _) (fun φ _ => (hsol (test hΩ φ)).ge)
    · exact compare hΩ hb hd le_rfl (fun φ _ => (hsol (test hΩ φ)).le) (hPsup _)
  · let w : ℕ → H10 hΩ := fun n => Nat.rec lower (fun _ v => P (rhs (V v))) n
    have hw (n : ℕ) : V (w n) = T^[n] a := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',← ih]
    have hvalues : Tendsto (fun n => V (w n)) atTop (𝓝 z) := by
      simpa only [hw] using hlim
    refine ⟨w,rfl,fun n => hP _,?_,?_,?_⟩
    · change Monotone (fun n => V (w n))
      simpa only [hw] using hinc
    · change Tendsto (fun n => V (w n)) atTop (𝓝 (V u))
      simpa only [huv] using hvalues
    · apply (tendsto_add_atTop_iff_nat 1).mp
      exact (P.continuous.comp (continuous_const.add (hL.continuous_compLp h0))).continuousAt.tendsto.comp hvalues

end PDELib.Elliptic.SemilinearBarriers
