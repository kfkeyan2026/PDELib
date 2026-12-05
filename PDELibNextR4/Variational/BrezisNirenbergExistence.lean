module
public import PDELibNextR3.Variational.BrezisNirenbergGeometry
public import PDELibNextR2.Variational.BrezisNirenbergDerivative
public import PDELibNextR2.Variational.MountainPassCritical

/-! Brezis–Nirenberg existence in dimension three for λ approaching λ₁
from the left. No sequence, critical point or candidate profile is assumed.
在任意非空有界开集上，无需额外的边界正则性。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational.CriticalDirichletThreshold
namespace PDELib.Variational.BrezisNirenberg
open PDELib.Variational.MountainPassPaths
variable {Ω : Set Point}
local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

private theorem fderiv_equiv_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) {G : A → ℝ} (X : B) (z : A)
    (hg : DifferentiableAt ℝ G (e.symm X)) :
    fderiv ℝ (G ∘ e.symm) X (e z) = fderiv ℝ G (e.symm X) z := by
  have hchain := hg.hasFDerivAt.comp X e.symm.toContinuousLinearMap.hasFDerivAt
  rw [hchain.fderiv]
  change (fderiv ℝ G (e.symm X)) (e.symm (e z)) = _
  rw [e.symm_apply_apply]

private theorem transfer_derivative {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) (G : A → ℝ)
    (hg : Differentiable ℝ G) (x : ℕ → B)
    (hd : Tendsto (fun n => derivativeNorm (G ∘ e.symm) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => derivativeNorm G (e.symm (x n))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => derivativeNorm_nonneg _ _) _
    (by simpa using hd.mul_const ‖e.toContinuousLinearMap‖)
  intro n
  have heq : fderiv ℝ G (e.symm (x n)) = (fderiv ℝ (G ∘ e.symm) (x n)).comp e.toContinuousLinearMap := by
    ext z
    exact (fderiv_equiv_apply e (x n) z (hg _)).symm
  change ‖fderiv ℝ G (e.symm (x n))‖ ≤ ‖fderiv ℝ (G ∘ e.symm) (x n)‖*‖e.toContinuousLinearMap‖
  rw [heq]; exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem graph_ps_sequence {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (e : A ≃L[ℝ] B) (G : A → ℝ) (hG : ContDiff ℝ 1 G) (y : B)
    (hg : max (G (e.symm 0)) (G (e.symm y)) < level (G ∘ e.symm) 0 y) :
    ∃ U : ℕ → A, Tendsto (fun n => G (U n)) atTop (𝓝 (level (G ∘ e.symm) 0 y)) ∧
      Tendsto (fun n => derivativeNorm G (U n)) atTop (𝓝 0) := by
  have hJ := hG.comp (e.symm.contDiff (n := 1))
  obtain ⟨x,hlev,hderiv⟩ := palaisSmale_sequence (G ∘ e.symm) hJ 0 y hg
  exact ⟨fun n => e.symm (x n),hlev,
    transfer_derivative e G (hG.differentiable (by norm_num)) x hderiv⟩

private theorem physical_ps_sequence (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (lam : ℝ) (w : H10 h)
    (hgap : max (gradientFunctional h hb lam 0) (gradientFunctional h hb lam ((DirichletHilbert.equiv h hb) w)) <
      level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w)) :
    ∃ U : ℕ → H10 h, Tendsto (fun n => functional h lam (U n)) atTop
      (𝓝 (level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w))) ∧
      Tendsto (fun n => derivativeNorm (functional h lam) (U n)) atTop (𝓝 0) := by
  let : CompleteSpace (DirichletHilbert.Energy h) := DirichletHilbert.complete h hb
  let e := DirichletHilbert.equiv h hb
  have heq : gradientFunctional h hb lam = (functional h lam ∘ e.symm) := rfl
  rw [heq] at hgap ⊢
  have hG : ContDiff ℝ 1 (functional h lam) := (smooth_functional h hb lam).of_le (by simp)
  exact graph_ps_sequence (A := H10 h) (B := DirichletHilbert.Energy h) e (functional h lam) hG (e w) hgap

private theorem solve_sequence (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam c : ℝ} (hl : 0 ≤ lam) (hr : lam < first h hb hn) (hc : 0 < c)
    (hsmall : ‖inclusion h hb‖^3*(3*c) < 1) (U : ℕ → H10 h)
    (he : Tendsto (fun n => functional h lam (U n)) atTop (𝓝 c))
    (hd : Tendsto (fun n => derivativeNorm (functional h lam) (U n)) atTop (𝓝 0)) :
    ∃ v : H10 h, H10.toL2 h v ≠ 0 ∧ 0 < functional h lam v ∧
        ‖inclusion h hb‖^3*(3*functional h lam v) < 1 ∧
        functional h lam v = c ∧
        ∀ z : H10 h, form h v z = lam*(∫ x in Ω,H10.toL2 h v x*H10.toL2 h z x)+nonlinear h v z := by
  obtain ⟨v,_,_,_,hv,hnz,heq⟩ := palais_smale_of_fderiv h hb hn
    (lam := lam) (u := U) (c := c) hl hr he hd hsmall
  have hu := congrArg (fun t : ℝ => ‖inclusion h hb‖^3*(3*t)) hv
  exact ⟨v,hnz hc,hc.trans_eq hv.symm,hu.trans_lt hsmall,hv,heq⟩

private theorem solve_at_pass (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam) (hr : lam < first h hb hn) (w : H10 h)
    (hgap : max (gradientFunctional h hb lam 0) (gradientFunctional h hb lam ((DirichletHilbert.equiv h hb) w)) <
       level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w))
    (hsmall : ‖inclusion h hb‖^3*(3*level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w)) < 1) :
    ∃ v : H10 h, H10.toL2 h v ≠ 0 ∧ 0 < functional h lam v ∧
        ‖inclusion h hb‖^3*(3*functional h lam v) < 1 ∧
        functional h lam v = level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w) ∧
        ∀ z : H10 h, form h v z = lam*(∫ x in Ω,H10.toL2 h v x*H10.toL2 h z x)+nonlinear h v z := by
  have hz := gradientFunctional_zero h hb lam
  have hc := hz.symm.trans_lt ((le_max_left _ _).trans_lt hgap)
  obtain ⟨U,he,hd⟩ := physical_ps_sequence h hb lam w hgap
  exact solve_sequence h hb hn hl hr hc hsmall U he hd

/-- There is a left neighborhood of the first eigenvalue on which the
three-dimensional critical Dirichlet equation has a nonzero solution of
strictly positive subthreshold energy, equal to the fixed-endpoint minimax
level. No PS sequence or trial function is an input. -/
theorem exists_near_first (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    ∃ w : H10 h, ∀ᶠ lam in 𝓝[<] (first h hb hn),
      ∃ v : H10 h, H10.toL2 h v ≠ 0 ∧ 0 < functional h lam v ∧
        ‖inclusion h hb‖^3*(3*functional h lam v) < 1 ∧
        functional h lam v = level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w) ∧
        ∀ z : H10 h, form h v z = lam*(∫ x in Ω,H10.toL2 h v x*H10.toL2 h z x)+nonlinear h v z := by
  obtain ⟨w,_,hw⟩ := eventually_geometry h hb hn
  refine ⟨w,?_⟩
  filter_upwards [hw] with lam hg
  obtain ⟨hl,hr,hgap,hsmall⟩ := hg
  exact solve_at_pass h hb hn hl.le hr w hgap hsmall

/-- A homeomorphism preserves every fixed-endpoint continuous path height
and therefore the minimax level. -/
theorem level_comp_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (J : B → ℝ) (a b : A) : level (J ∘ e) a b = level J (e a) (e b) := by
  unfold level
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨γ,rfl⟩
    let η : Paths (e a) (e b) := ⟨⟨fun t => e (γ.val t),e.continuous.comp γ.val.continuous⟩,
      congrArg e γ.property.1,congrArg e γ.property.2⟩
    exact ⟨η,rfl⟩
  · rintro ⟨γ,rfl⟩
    let η : Paths a b := ⟨⟨fun t => e.symm (γ.val t),e.symm.continuous.comp γ.val.continuous⟩,
      (congrArg e.symm γ.property.1).trans (e.symm_apply_apply a),
      (congrArg e.symm γ.property.2).trans (e.symm_apply_apply b)⟩
    refine ⟨η,?_⟩
    change sSup (range (fun t => J (e (e.symm (γ.val t))))) = sSup (range (fun t => J (γ.val t)))
    simp only [e.apply_symm_apply]

/-- The pure-gradient minimax equals the literal minimum-of-path-heights
level on the original graph-norm H¹₀ field space, with prescribed endpoints. -/
theorem physical_level (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ) (w : H10 h) :
    level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w) = level (functional h lam) 0 w := by
  let e := DirichletHilbert.equiv h hb
  have hh := level_comp_homeomorph e.symm.toHomeomorph (functional h lam) 0 (e w)
  change level (gradientFunctional h hb lam) 0 (e w) = level (functional h lam) (e.symm 0) (e.symm (e w)) at hh
  simpa only [e.symm.map_zero,e.symm_apply_apply] using hh

private theorem positive_opNorm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (hn : L ≠ 0) : 0 < ‖L‖ :=
  norm_pos_iff.mpr hn

/-- Nonemptiness of the domain makes the optimal critical embedding constant
strictly positive. -/
theorem critical_constant_pos (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    0 < ‖inclusion h hb‖ := by
  apply positive_opNorm (A := DirichletHilbert.Energy h) (B := DomainLp (ENNReal.ofReal 6) Ω) (inclusion h hb)
  obtain ⟨w,hw⟩ := H10.exists_toL2_ne_zero h hn
  intro hz
  apply hw
  apply Lp.ext
  have hh := (energy_inclusion_ae h hb w).symm
  rw [hz,zero_apply] at hh
  exact hh.trans ((Lp.coeFn_zero ℝ (ENNReal.ofReal 6) _).trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Explicit interval quantifiers for the near-first-eigenvalue theorem.
One number 0<λ₀<λ₁ and one trial endpoint work for every λ in (λ₀,λ₁).
The result constructs a nonzero weak solution with its precise path minimax energy. -/
theorem exists_on_interval_below_first (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ < first h hb hn ∧ ∃ w : H10 h,
      ∀ lam : ℝ, lam₀ < lam → lam < first h hb hn →
        ∃ v : H10 h, H10.toL2 h v ≠ 0 ∧ 0 < functional h lam v ∧
          functional h lam v < 1/(3*‖inclusion h hb‖^3) ∧
          functional h lam v = level (functional h lam) 0 w ∧
          ∀ z : H10 h, form h v z = lam*(∫ x in Ω,H10.toL2 h v x*H10.toL2 h z x)+nonlinear h v z := by
  obtain ⟨w,hw⟩ := exists_near_first h hb hn
  obtain ⟨b,hb₀,hi⟩ := (nhdsLT_basis (first h hb hn)).eventually_iff.mp hw
  have hp := first_pos h hb hn
  refine ⟨max (first h hb hn/2) b,(half_pos hp).trans_le (le_max_left _ _),
    max_lt ((half_lt_self hp)) hb₀,w,fun lam hl hr => ?_⟩
  obtain ⟨v,hv,hp,ht,hval,hweak⟩ := hi ⟨(le_max_right _ _).trans_lt hl,hr⟩
  have hC := critical_constant_pos h hb hn
  have hbound : functional h lam v < 1/(3*‖inclusion h hb‖^3) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [ht]
  exact ⟨v,hv,hp,hbound,hval.trans (physical_level h hb lam w),hweak⟩

end PDELib.Variational.BrezisNirenberg
