module

public import PDELibNext.Operators.SpectralPowers
public import PDELib.Elliptic.DirichletSpectrum
public import PDELib.FunctionSpaces.Sobolev.PlanarEnergy
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Spectral powers of the Dirichlet Laplacian on physical L²(Ω)

The Poisson inverse is the compact operator j j* on the actual scalar L² space of Ω.
Smooth compactly supported tests show that j* is injective, even on irregular bounded
open sets. The inverse is diagonalized as an orthogonal sum of whole eigenspaces.
谱幂使用 Dirichlet 算子的特征子空间。在不假设边界光滑的有界开集上，Poisson 逆在谱尺度
提高两个阶数。这里的 Hˢ 由谱权定义，与一般几何域上的分数阶 Slobodeckij 空间须分别研究。
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
open PDELib.FunctionSpaces.Sobolev PDELib.Operators.SpectralPowers
namespace PDELib.Elliptic.FractionalDirichlet

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d)

/-- The already verified physical gradient model in dimension two and above. -/
structure GradientModel where
  complete : CompleteSpace (DirichletGradient.Energy h)
  equiv : H10 h ≃L[ℝ] DirichletGradient.Energy h
  form : ∀ u v : H10 h, inner ℝ (equiv u) (equiv v) =
    ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x

def model : GradientModel h :=
  if htwo : d = 2 then by
    subst d
    exact ⟨DirichletGradient.planarComplete h hb, DirichletGradient.planarEquiv h hb,
      DirichletGradient.planar_form h hb⟩
  else by
    have hlarge : 2 < d := by omega
    have hdim : 2 < (d : ℝ) := by exact_mod_cast hlarge
    exact ⟨DirichletGradient.complete h hb hdim, DirichletGradient.equiv h hb hdim,
      DirichletGradient.dirichlet_form h hb hdim⟩

def value : DirichletGradient.Energy h →L[ℝ] DomainL2 Ω :=
  (H10.toL2 h).comp (model h hb hd).equiv.symm.toContinuousLinearMap

theorem value_adjoint_injective :
    letI : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
    Function.Injective (value h hb hd).adjoint := by
  let : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  let j := value h hb hd
  apply (injective_iff_map_eq_zero j.adjoint).mpr
  intro f hz
  have hf := (Lp.memLp f).locallyIntegrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hz' := h.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume.restrict Ω)
    (hf.locallyIntegrableOn Ω) (fun g hg hc hs => by
      let φ : H1Test Ω := ⟨g,hg,hc,hs⟩
      let v : H10 h := ⟨φ.toH1 h, (smoothH1Submodule h).le_topologicalClosure ⟨φ,rfl⟩⟩
      let w := (model h hb hd).equiv v
      have hjw : j w = H10.toL2 h v := by
        change H10.toL2 h (((model h hb hd).equiv).symm
          ((model h hb hd).equiv v)) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
      have he := j.adjoint_inner_left w f
      rw [hz,inner_zero_left,hjw,L2.inner_def] at he
      refine Eq.trans ?_ he.symm
      apply integral_congr_ae
      filter_upwards [φ.toH1_toL2_ae h] with x hx
      change g x * f x = (H10.toL2 h v x) * f x
      rw [show H10.toL2 h v x = g x from hx])
  apply Lp.ext
  filter_upwards [hz',ae_restrict_mem h.measurableSet,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)]
    with x h1 h2 h3
  exact (h1 h2).trans h3.symm

/-- Weak zero-trace Poisson solution for L² data, represented in H¹₀. -/
def solve (f : DomainL2 Ω) : H10 h :=
  letI : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  ((model h hb hd).equiv).symm ((value h hb hd).adjoint f)

theorem weak_solve (f : DomainL2 Ω) (v : H10 h) :
    (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i (solve h hb hd f).val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, f x * H10.toL2 h v x := by
  let : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  let e := (model h hb hd).equiv
  let j := value h hb hd
  rw [← (model h hb hd).form]
  change inner ℝ (e (e.symm (j.adjoint f))) (e v) = _
  rw [e.apply_symm_apply,j.adjoint_inner_left,L2.inner_def]
  have hv : j (e v) = H10.toL2 h v := by
    change H10.toL2 h (e.symm (e v)) = _
    rw [e.symm_apply_apply]
  rw [hv]
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    change H10.toL2 h v x * f x = f x * H10.toL2 h v x
    rw [mul_comm]))

/-- The strictly positive compact Dirichlet inverse on L²(Ω). -/
def poisson : PositiveInverse (DomainL2 Ω) := by
  letI : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  let j := value h hb hd
  have hinj : Function.Injective j.adjoint := value_adjoint_injective h hb hd
  refine ⟨j.comp j.adjoint, ((H10.isCompactOperator_toL2 h hb).comp_clm (model h hb hd).equiv.symm.toContinuousLinearMap).comp_clm _,?_,?_⟩
  · intro x y
    change inner ℝ (j (j.adjoint x)) y = inner ℝ x (j (j.adjoint y))
    exact (j.adjoint_inner_right (j.adjoint x) y).symm.trans
      (j.adjoint_inner_left (j.adjoint y) x)
  · intro x hx
    change 0 < inner ℝ (j (j.adjoint x)) x
    rw [← j.adjoint_inner_right (j.adjoint x) x]
    exact real_inner_self_pos.mpr (fun hz => hx (hinj (hz.trans (map_zero _).symm)))

/-- The operator used for the spectral scale returns the value of the weak solution. -/
theorem poisson_eq_value (f : DomainL2 Ω) :
    (poisson h hb hd).op f = H10.toL2 h (solve h hb hd f) := rfl

/-- Domain of the spectral power (−Δᴰ)^(s/2), within physical L²(Ω). -/
abbrev Hs (s : ℝ) (f : DomainL2 Ω) : Prop := (poisson h hb hd).InDomain s f

/-- Physical spectral Poisson regularity with no smoothness hypothesis on ∂Ω. -/
theorem solve_mem_iff (s : ℝ) (f : DomainL2 Ω) :
    Hs h hb hd (s+2) (H10.toL2 h (solve h hb hd f)) ↔ Hs h hb hd s f :=
  (poisson h hb hd).inDomain_inverse_iff s f

/-- Exact norm equality for the two-order shift. -/
theorem solve_norm (s : ℝ) (f : DomainL2 Ω) (hf : Hs h hb hd s f) :
    (poisson h hb hd).norm (s+2) (H10.toL2 h (solve h hb hd f))
      ((solve_mem_iff h hb hd s f).mpr hf) = (poisson h hb hd).norm s f hf :=
  (poisson h hb hd).norm_inverse s f hf


/-- A zero-trace energy function satisfying the Poisson identity is the constructed solution. -/
theorem eq_solve_of_weak (f : DomainL2 Ω) (u : H10 h)
    (hw : ∀ v : H10 h, (∑ i : Fin d, ∫ x in Ω,
      H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, f x * H10.toL2 h v x) : u = solve h hb hd f := by
  let e := (model h hb hd).equiv
  apply e.injective
  apply ext_inner_right ℝ
  intro w
  have he := (hw (e.symm w)).trans (weak_solve h hb hd f (e.symm w)).symm
  rw [← (model h hb hd).form, ← (model h hb hd).form] at he
  simpa only [show (model h hb hd).equiv = e from rfl,e.apply_symm_apply] using he

/-- Analytic operator domain: precisely the values of zero-trace weak solutions with an L² load. -/
theorem mem_Hs_two_iff_weak (u : DomainL2 Ω) :
    Hs h hb hd 2 u ↔ ∃ (v : H10 h) (f : DomainL2 Ω), H10.toL2 h v = u ∧
      ∀ w : H10 h, (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i v.val x * H1.partialL2 i w.val x) =
        ∫ x in Ω, f x * H10.toL2 h w x := by
  rw [Hs,(poisson h hb hd).inDomain_two_iff_mem_range]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨solve h hb hd f,f,rfl,weak_solve h hb hd f⟩
  · rintro ⟨v,f,hv,hw⟩
    exact ⟨f,by rw [poisson_eq_value,← eq_solve_of_weak h hb hd f v hw,hv]⟩

/-- A positive L² eigenblock recovers a genuine weak Dirichlet eigenfunction
with Dirichlet eigenvalue t⁻¹ and every zero-trace energy function as test. -/
theorem weak_mode (t : Index) (y : (poisson h hb hd).block t) :
    DirichletSpectrum.WeakMode h t.1⁻¹ (solve h hb hd (y : DomainL2 Ω)) := by
  have he : H10.toL2 h (solve h hb hd (y : DomainL2 Ω)) = t.1 • (y : DomainL2 Ω) :=
    Module.End.mem_eigenspace_iff.mp y.2
  intro v
  rw [weak_solve]
  have hp : (∫ x in Ω, H10.toL2 h (solve h hb hd (y : DomainL2 Ω)) x * H10.toL2 h v x) =
      t.1 * ∫ x in Ω, (y : DomainL2 Ω) x * H10.toL2 h v x := by
    rw [he,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul t.1 (y : DomainL2 Ω)] with x hx
    rw [hx]
    exact mul_assoc _ _ _
  rw [hp,←mul_assoc,inv_mul_cancel₀ t.2.ne',one_mul]

/-- The standard exponent of the fractional Dirichlet Laplacian is half the Sobolev order. -/
def fractionalLaplacian (a : ℝ) (f : DomainL2 Ω) (hf : Hs h hb hd (2*a) f) : DomainL2 Ω :=
  (poisson h hb hd).power (2*a) f hf

theorem fractionalLaplacian_mode (a : ℝ) (t : Index) (y : (poisson h hb hd).block t) :
    ∃ hy : Hs h hb hd (2*a) (y : DomainL2 Ω),
      fractionalLaplacian h hb hd a (y : DomainL2 Ω) hy = (t.1⁻¹ ^ a) • (y : DomainL2 Ω) := by
  obtain ⟨hy,hp⟩ := (poisson h hb hd).power_block (2*a) t y
  refine ⟨hy,?_⟩
  rw [fractionalLaplacian,hp,PositiveInverse.weight,show -(2*a)/2 = -a by ring]
  rw [Real.rpow_neg_eq_inv_rpow]

end PDELib.Elliptic.FractionalDirichlet
