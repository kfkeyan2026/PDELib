module
public import PDELibNextR2.Variational.BrezisNirenbergCompactness
public import PDELibNextR2.Variational.CriticalDirichletDerivative

/-! The usual Fréchet formulation of the subthreshold Brezis–Nirenberg
Palais–Smale theorem, with the real H¹₀ derivative norm and a nonzero
weak limit whenever the level is positive. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational.CriticalDirichletThreshold
namespace PDELib.Variational.BrezisNirenberg
variable {Ω : Set Point}
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

private theorem functional_eq (h : IsOpen Ω) (lam : ℝ) (u : H10 h) :
    functional h lam u = action h u - (lam/2)*l2Pair h u u := by
  unfold functional quadratic action
  ring

theorem smooth_functional (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (functional h lam) := by
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun z : H10 h => H10.toL2 h z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := H10 h) (F := DomainL2 Ω) (H10.toL2 h)
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun z : H10 h => (lam/2)*l2Pair h z z) := contDiff_const.mul (hL.inner ℝ hL)
  have HE : (functional h lam) = (fun z => action h z - (lam/2)*l2Pair h z z) :=
    funext (functional_eq h lam)
  rw [HE]
  exact (smooth_action h hb).sub hP

private theorem inner_ray {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L : E →L[ℝ] V) (u z : E) :
    HasDerivAt (fun t : ℝ => inner ℝ (L (u+t • z)) (L (u+t • z))) (2*inner ℝ (L u) (L z)) 0 := by
  have ray : HasDerivAt (fun t : ℝ => u+t • z) z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add u
  have hl : HasDerivAt (fun t : ℝ => L (u+t • z)) (L z) 0 := L.hasFDerivAt.comp_hasDerivAt 0 ray
  have hh := hl.inner ℝ hl
  simpa only [zero_smul,add_zero,real_inner_comm (L z) (L u),two_mul] using hh

private theorem ray_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {u z : E} (hd : DifferentiableAt ℝ J u) {a : ℝ}
    (hv : HasDerivAt (fun t : ℝ => J (u+t • z)) a 0) : fderiv ℝ J u z = a := by
  have ray : HasDerivAt (fun t : ℝ => u+t • z) z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add u
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ray (by simp)).unique hv

theorem fderiv_functional_apply (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (lam : ℝ) (u z : H10 h) :
    fderiv ℝ (functional h lam) u z = quadratic h lam u z - nonlinear h u z := by
  apply ray_fderiv ((smooth_functional h hb lam).differentiable (by simp) u)
  have ha := variation h hb u z
  have hx : HasDerivAt (fun t : ℝ => l2Pair h (u+t • z) (u+t • z)) (2*l2Pair h u z) 0 :=
    inner_ray (E := H10 h) (V := DomainL2 Ω) (H10.toL2 h) u z
  have hv := ha.sub (hx.const_mul (lam/2))
  have val : form h u z - nonlinear h u z - (lam/2)*(2*l2Pair h u z) =
      quadratic h lam u z - nonlinear h u z := by unfold quadratic; ring
  rw [val] at hv
  have he : (fun t : ℝ => functional h lam (u+t • z)) =
      (fun t : ℝ => action h (u+t • z) - (lam/2)*l2Pair h (u+t • z) (u+t • z)) :=
    funext (fun t => functional_eq h lam _)
  rw [he]
  exact hv

/-- Palais–Smale compactness under the ordinary norm limit of the Fréchet
derivative, including the weak PDE and the nonzero field at positive energy. -/
theorem palais_smale_of_fderiv (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam) (hfirst : lam < first h hb hn) {u : ℕ → H10 h} {c : ℝ}
    (hc : Tendsto (fun n => functional h lam (u n)) atTop (𝓝 c))
    (hd : Tendsto (fun n => derivativeNorm (functional h lam) (u n)) atTop (𝓝 0))
    (hsmall : ‖inclusion h hb‖^3*(3*c) < 1) :
    ∃ v : H10 h, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      functional h lam v = c ∧ (0 < c → H10.toL2 h v ≠ 0) ∧
      ∀ z : H10 h, form h v z =
        lam * (∫ x in Ω, H10.toL2 h v x * H10.toL2 h z x) + nonlinear h v z := by
  obtain ⟨C,hC⟩ := DirichletGradient.graph_bound h hb (by norm_num)
  apply palais_smale h hb hn hl hfirst hc (δ := fun n => derivativeNorm (functional h lam) (u n)*C)
    (by simpa using hd.mul_const (C:ℝ)) (fun n => mul_nonneg (derivativeNorm_nonneg _ _) C.coe_nonneg) _ hsmall
  intro n z
  rw [← fderiv_functional_apply h hb lam (u n) z,← energy_norm_sq h hb z,Real.sqrt_sq (norm_nonneg _)]
  exact (fderiv_le_derivativeNorm (functional h lam) (u n) z).trans
    ((mul_le_mul_of_nonneg_left (hC z) (derivativeNorm_nonneg _ _)).trans_eq (mul_assoc _ _ _).symm)

end PDELib.Variational.BrezisNirenberg
