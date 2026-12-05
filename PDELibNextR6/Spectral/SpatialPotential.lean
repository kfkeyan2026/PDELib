module
public import PDELibNextR6.Spectral.PotentialBranch
public import PDELib.Elliptic.DirichletSpectrum
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Coefficient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Spatial Schrödinger branches on the genuine Dirichlet space
Original PDELib proof, private research, 2026-11-23.
The bounded scalar multiplier is reused from OpenAI/math, commit
4eaee87548250b2682affda7d05d947c05554bae, Apache-2.0; authors acknowledged
in its retained source header and PDELib provenance. All branch construction
and the Dirichlet bridge in this file are original.

This file assumes a one-dimensional base eigenspace, represented by `e`.
It does not assert simplicity for every connected domain. The coefficient
is a spatial function and its analytic operator family is proved, not assumed.
-/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace MeasureTheory Set Filter
open scoped Topology
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.DirichletSpectrum
open PDELib.Operators.CompactEnergySpectrum
open PDELib.External.OpenAI.Analysis.PDE.Weak
namespace PDELibNextR6.Spectral.SpatialPotential
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

def WeakMode (h : IsOpen Ω) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (t lam : ℝ) (u : H10 h) : Prop := ∀ v : H10 h,
  (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) +
    t * (∫ x in Ω, V x * H10.toL2 h u x * H10.toL2 h v x) =
      lam * ∫ x in Ω, H10.toL2 h u x * H10.toL2 h v x

section Hilbert
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
/-- Riesz representative of a bounded spatial potential form. -/
def energyPotential (j : H →L[ℝ] L) (M : L →L[ℝ] L) : H →L[ℝ] H :=
  j.adjoint.comp (M.comp j)

theorem potential_pair (j : H →L[ℝ] L) (M : L →L[ℝ] L) (u v : H) :
    inner ℝ (energyPotential j M u) v = inner ℝ (M (j u)) (j v) :=
  j.adjoint_inner_left _ _

theorem potential_symmetric (j : H →L[ℝ] L) (M : L →L[ℝ] L)
    (hM : M.IsSymmetric) : (energyPotential j M).IsSymmetric := by
  intro u v
  change inner ℝ (energyPotential j M u) v=inner ℝ u (energyPotential j M v)
  calc
    _ = inner ℝ (M (j u)) (j v) := potential_pair j M u v
    _ = inner ℝ (j u) (M (j v)) := hM _ _
    _ = inner ℝ u (energyPotential j M v) := by
      calc
        _ = inner ℝ (M (j v)) (j u) := real_inner_comm _ _
        _ = inner ℝ (energyPotential j M v) u := (potential_pair j M v u).symm
        _ = _ := real_inner_comm _ _
end Hilbert

/-- Multiplication is the actual L² class of V(x)u(x). -/
theorem potential_integral (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V)
    {B : ℝ} (hB : ∀ x, |V x| ≤ B) (u v : DomainL2 Ω) :
    inner ℝ (cutoffL2 V hV hB u) v = ∫ x in Ω, V x * u x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae V hV hB u] with x hx
  rw [hx]
  change v x * (V x * u x) = _
  ring

theorem weakMode_of_energy (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d:ℝ)) (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V)
    {B : ℝ} (hB : ∀ x, |V x| ≤ B) (t lam : ℝ) (u : DirichletGradient.Energy h) :
    let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
    let j := value h hb hd
    let K := energyPotential j (cutoffL2 V hV hB)
    ((1:DirichletGradient.Energy h →L[ℝ] DirichletGradient.Energy h)+t • K) u =
      lam • gram j u → WeakMode h V t lam ((DirichletGradient.equiv h hb hd).symm u) := by
  intro completeEnergy
  let : CompleteSpace (DirichletGradient.Energy h) := completeEnergy
  intro j K he v
  have hp := congrArg (fun w => inner ℝ w (DirichletGradient.equiv h hb hd v)) he
  change inner ℝ (u+t • K u) (DirichletGradient.equiv h hb hd v)=
    inner ℝ (lam • gram j u) (DirichletGradient.equiv h hb hd v) at hp
  simp only [inner_add_left,real_inner_smul_left] at hp
  rw [gram_pair,potential_pair] at hp
  rw [← DirichletGradient.dirichlet_form h hb hd,ContinuousLinearEquiv.apply_symm_apply]
  change inner ℝ u (DirichletGradient.equiv h hb hd v) + _ = _
  rw [potential_integral] at hp
  have hjv : j (DirichletGradient.equiv h hb hd v)=H10.toL2 h v := by simp [j,value]
  rw [hjv,L2.inner_def] at hp
  have hi : (∫ x in Ω, inner ℝ (j u x) (H10.toL2 h v x)) =
      ∫ x in Ω, j u x * H10.toL2 h v x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [hi] at hp
  exact hp

/-- An analytic branch for −Δu+tVu=lam(t)u with zero Dirichlet trace.
The only spectral premise is the simple base kernel. Compactness and all
coefficient dependence are obtained from the actual Sobolev operators. -/
theorem exists_dirichlet_branch [NeZero d] (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d:ℝ)) (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V)
    {B : ℝ} (hB : ∀ x, |V x| ≤ B) {lam0 : ℝ} :
    let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
    let j := value h hb hd
    ∀ e : ℝ ≃L[ℝ] ((1:DirichletGradient.Energy h →L[ℝ] DirichletGradient.Energy h)-lam0 • gram j).ker,
    ∃ (lam : ℝ → ℝ) (u : ℝ → H10 h),
      lam 0=lam0 ∧ u 0=(DirichletGradient.equiv h hb hd).symm (e 1) ∧
      AnalyticAt ℝ lam 0 ∧ AnalyticAt ℝ u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), u t≠0 ∧ WeakMode h V t (lam t) (u t) := by
  intro completeEnergy
  let : CompleteSpace (DirichletGradient.Energy h) := completeEnergy
  intro j e
  let K := energyPotential j (cutoffL2 V hV hB)
  have hsa : (gram j).adjoint=gram j := (gram_symmetric j).clm_adjoint_eq
  have hc : IsCompactOperator (gram j) := (value_compact h hb hd).clm_comp j.adjoint
  have hbranch : ∃ (lam : ℝ → ℝ) (u : ℝ → DirichletGradient.Energy h),
      lam 0=lam0 ∧ u 0=(e 1:DirichletGradient.Energy h) ∧
      AnalyticAt ℝ lam 0 ∧ AnalyticAt ℝ u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), AnalyticAt ℝ lam t ∧ AnalyticAt ℝ u t ∧ u t≠0 ∧
        ((1:DirichletGradient.Energy h →L[ℝ] DirichletGradient.Energy h)+t • K) (u t)=
          lam t • gram j (u t) :=
    @PotentialBranch.exists_branch (DirichletGradient.Energy h) _ _ completeEnergy
      (gram j) K hsa hc lam0 e
  obtain ⟨lam,u,hl,hu,al,au,he⟩ := hbranch
  let E := (DirichletGradient.equiv h hb hd).symm
  let Ec : DirichletGradient.Energy h →L[ℝ] H10 h := E.toContinuousLinearMap
  have hEc : AnalyticAt ℝ (fun w : DirichletGradient.Energy h => Ec w) (u 0) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := DirichletGradient.Energy h)
      (F := H10 h) Ec (u 0)
  have AEc : AnalyticAt ℝ (fun t : ℝ => Ec (u t)) 0 :=
    AnalyticAt.comp (g := fun w : DirichletGradient.Energy h => Ec w) (f := u)
      (x := (0:ℝ)) hEc au
  refine ⟨lam,fun t => Ec (u t),hl,?_,al,AEc,?_⟩
  · exact congrArg (fun w => Ec w) hu
  filter_upwards [he] with t ht
  refine ⟨fun hz => ht.2.2.1 (E.injective (hz.trans (map_zero E).symm)),?_⟩
  exact weakMode_of_energy h hb hd V hV hB t (lam t) (u t) ht.2.2.2

/-- A bounded, continuous, spatially nonconstant coefficient. -/
def sinePotential : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Real.sin (x 0)

theorem sine_continuous : Continuous sinePotential := by unfold sinePotential; fun_prop

theorem sine_bound (x : EuclideanSpace ℝ (Fin 3)) : |sinePotential x| ≤ 1 :=
  Real.abs_sin_le_one _

theorem sine_nonconstant : ∃ x y : EuclideanSpace ℝ (Fin 3), sinePotential x≠sinePotential y := by
  refine ⟨0,EuclideanSpace.single 0 (Real.pi/2),?_⟩
  simp [sinePotential,Real.sin_pi_div_two]

/-- The coefficient is already nonconstant inside a fixed smooth bounded
three-dimensional domain, not merely somewhere in the ambient space. -/
theorem sine_nonconstant_on_ball :
    ∃ x ∈ Metric.ball (0:EuclideanSpace ℝ (Fin 3)) Real.pi,
      ∃ y ∈ Metric.ball (0:EuclideanSpace ℝ (Fin 3)) Real.pi,
        sinePotential x≠sinePotential y := by
  refine ⟨0,?_,EuclideanSpace.single 0 (Real.pi/2),?_,?_⟩
  · simpa using Real.pi_pos
  · rw [Metric.mem_ball,dist_zero_right]
    simpa only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos (half_pos Real.pi_pos)]
      using (half_lt_self Real.pi_pos)
  · simp [sinePotential,Real.sin_pi_div_two]

end PDELibNextR6.Spectral.SpatialPotential
