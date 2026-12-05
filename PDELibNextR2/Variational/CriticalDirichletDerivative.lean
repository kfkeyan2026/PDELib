module
public import PDELibNextR2.Variational.CriticalDirichletCompactness
public import PDELib.Variational.PowerVariation
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Fréchet differentiability of the three-dimensional critical action:
Hölder multiplication makes its L⁶ mass the squared L² norm of a cubic map.
The derivative is the actual weak Dirichlet residual on every H¹₀ test.
三维临界变分泛函的 Fréchet 导数与标准 Palais–Smale 条件。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Variational.CriticalDirichletThreshold
variable {Ω : Set Point}
local instance : Fact (1 ≤ (6:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

private theorem smooth_congr {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : A → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (he : ∀ x, f x = g x) : ContDiff ℝ (⊤ : ℕ∞) g :=
  (funext he) ▸ hf

/-- Smoothness of the sixth moment on L⁶ of any measure. A continuous
bilinear Hölder multiplication produces the cubic in L². -/
theorem smooth_sixth_moment {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ContDiff ℝ (⊤ : ℕ∞) (fun f : Lp ℝ 6 μ => ∫ x, |f x|^6 ∂μ) := by
  let m := ContinuousLinearMap.mul ℝ ℝ
  let : ENNReal.HolderTriple 6 6 3 := by
    simpa using (show Real.HolderTriple 6 6 3 from ⟨by norm_num,by norm_num,by norm_num⟩).ennrealOfReal
  let : ENNReal.HolderTriple 3 6 2 := by
    simpa using (show Real.HolderTriple 3 6 2 from ⟨by norm_num,by norm_num,by norm_num⟩).ennrealOfReal
  let S := m.holderL μ 6 6 3
  let P := m.holderL μ 3 6 2
  let sq (u : Lp ℝ 6 μ) := S u u
  let cu (u : Lp ℝ 6 μ) := P (sq u) u
  have hS : ContDiff ℝ (⊤ : ℕ∞) sq := S.contDiff.clm_apply contDiff_id
  have hP : ContDiff ℝ (⊤ : ℕ∞) cu := (P.contDiff.comp hS).clm_apply contDiff_id
  apply smooth_congr (hP.inner ℝ hP)
  intro u
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have a : sq u =ᵐ[μ] fun x => m (u x) (u x) := m.coeFn_holder (r := 3) u u
  have b : cu u =ᵐ[μ] fun x => m (sq u x) (u x) := m.coeFn_holder (r := 2) (sq u) u
  filter_upwards [a,b] with x ha hb
  change cu u x * cu u x = |u x|^6
  change cu u x = (sq u x)*(u x) at hb
  change sq u x = (u x)*(u x) at ha
  rw [hb,ha,Even.pow_abs (by decide : Even 6)]
  ring

/-- The critical action is C∞ including on nonsmooth zero-trace functions. -/
theorem smooth_action (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (action hΩ) := by
  let e := DirichletHilbert.equiv hΩ hb
  let I := H10.criticalInclusion hΩ (q := 6) (by norm_num) (by norm_num)
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun z : H10 hΩ => e z) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := H10 hΩ) (F := DirichletHilbert.Energy hΩ) e
  have hs := he.inner ℝ he
  have hm : ContDiff ℝ (⊤ : ℕ∞) (mass hΩ) := by
    apply smooth_congr ((smooth_sixth_moment (volume.restrict Ω)).comp I.contDiff)
    intro u
    apply integral_congr_ae
    filter_upwards [H10.criticalInclusion_ae hΩ (q := 6) (by norm_num) (by norm_num) u] with x hx
    exact congrArg (fun y : ℝ => |y|^6) hx
  apply smooth_congr ((hs.div_const 2).sub (hm.div_const 6))
  intro z
  change inner ℝ (e z) (e z)/2 - mass hΩ z/6 = form hΩ z z/2 - mass hΩ z/6
  rw [DirichletHilbert.dirichlet_form]; rfl

/-- The first variation of the action along an arbitrary zero-trace test. -/
theorem variation (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u z : H10 hΩ) :
    HasDerivAt (fun t : ℝ => action hΩ (u+t • z)) (form hΩ u z - nonlinear hΩ u z) 0 := by
  let e := DirichletHilbert.equiv hΩ hb
  have hform (a b : H10 hΩ) : inner ℝ (e a) (e b) = form hΩ a b :=
    DirichletHilbert.dirichlet_form hΩ hb a b
  have hk (t : ℝ) : form hΩ (u+t • z) (u+t • z) =
      form hΩ u u + t*(2*form hΩ u z) + t^2*form hΩ z z := by
    have hsym : form hΩ z u = form hΩ u z := (hform z u).symm.trans ((real_inner_comm _ _).trans (hform u z))
    rw [← hform,map_add,map_smul]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hform,hsym]
    ring
  have hkin : HasDerivAt (fun t : ℝ => form hΩ (u+t • z) (u+t • z)) (2*form hΩ u z) 0 := by
    simp_rw [hk]
    convert ((((hasDerivAt_id' 0).mul_const (2*form hΩ u z)).const_add (form hΩ u u)).add
      (((hasDerivAt_id' 0).pow 2).mul_const (form hΩ z z))) using 1; norm_num
  have ha (t : ℝ) : H10.toL2 hΩ (u+t • z) =ᵐ[volume.restrict Ω] fun x =>
      H10.toL2 hΩ u x + t*H10.toL2 hΩ z x := by
    rw [map_add,map_smul]
    filter_upwards [Lp.coeFn_add (H10.toL2 hΩ u) (t • H10.toL2 hΩ z),Lp.coeFn_smul t (H10.toL2 hΩ z)] with x h1 h2
    simp only [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul]
  have hm (t : ℝ) : mass hΩ (u+t • z) = ∫ x in Ω, |H10.toL2 hΩ u x +t*H10.toL2 hΩ z x|^(6:ℝ) := by
    apply integral_congr_ae
    filter_upwards [ha t] with x hx
    simp only [hx,Real.rpow_ofNat]
  have hmass : HasDerivAt (fun t : ℝ => mass hΩ (u+t • z)) (6*nonlinear hΩ u z) 0 := by
    simp_rw [hm]
    have h := PDELib.Variational.hasDerivAt_integral_abs_rpow_zero (q := 6) (by norm_num)
      (by simpa using H10.memLp_six hΩ u) (by simpa using H10.memLp_six hΩ z)
    norm_num [nonlinear] at h ⊢
    exact h
  convert (hkin.div_const 2).sub (hmass.div_const 6) using 1
  · funext t; dsimp only [action,Pi.sub_apply]
  · ring

/-- Evaluate the actual Fréchet derivative on the test function. -/
theorem fderiv_action_apply (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u z : H10 hΩ) :
    fderiv ℝ (action hΩ) u z = form hΩ u z - nonlinear hΩ u z := by
  have hl : HasDerivAt (fun t : ℝ => u+t • z) z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add u
  have h := ((smooth_action hΩ hb).differentiable (by simp) u).hasFDerivAt
  have hh := (h.comp_hasDerivAt_of_eq 0 hl (by simp))
  exact hh.unique (variation hΩ hb u z)

/-- Operator norm of the real Fréchet derivative in the ambient Banach norm. -/
def derivativeNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → ℝ) (u : E) : ℝ := ‖fderiv ℝ J u‖

theorem derivativeNorm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → ℝ) (u : E) : 0 ≤ derivativeNorm J u := norm_nonneg _

theorem fderiv_le_derivativeNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → ℝ) (u z : E) : |fderiv ℝ J u z| ≤ derivativeNorm J u * ‖z‖ :=
  (fderiv ℝ J u).le_opNorm z

/-- Standard critical Palais–Smale compactness with the Fréchet-derivative
norm in the ordinary H¹₀ graph norm. Only the level and derivative limits
are required, and the limit is critical at that very level. -/
theorem palais_smale_of_fderiv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → H10 hΩ}
    {c : ℝ} (hc : Tendsto (fun n => action hΩ (u n)) atTop (𝓝 c))
    (hd : Tendsto (fun n => derivativeNorm (action hΩ) (u n)) atTop (𝓝 0))
    (hsmall : ‖inclusion hΩ hb‖^3*(3*c) < 1) :
    ∃ v : H10 hΩ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      action hΩ v = c ∧ ∀ z : H10 hΩ, form hΩ v z = nonlinear hΩ v z := by
  obtain ⟨C,hC⟩ := DirichletGradient.graph_bound hΩ hb (by norm_num)
  apply palais_smale hΩ hb hc (δ := fun n => derivativeNorm (action hΩ) (u n)*C)
    (by simpa using hd.mul_const (C:ℝ)) (fun n => mul_nonneg (derivativeNorm_nonneg _ _) C.coe_nonneg) _ hsmall
  intro n z
  rw [← fderiv_action_apply hΩ hb (u n) z,← energy_norm_sq hΩ hb z,Real.sqrt_sq (norm_nonneg _)]
  have h := fderiv_le_derivativeNorm (action hΩ) (u n) z
  exact h.trans ((mul_le_mul_of_nonneg_left (hC z) (derivativeNorm_nonneg _ _)).trans_eq (mul_assoc _ _ _).symm)

end PDELib.Variational.CriticalDirichletThreshold
