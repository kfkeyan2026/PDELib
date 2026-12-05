module
public import PDELibNextR6.Spectral.SpatialPotential
public import PDELibNextR6.Spectral.PotentialVariation
public import PDELibNextR6.Spectral.PotentialResolvent

/-! # Actual Dirichlet first variation and compact selfadjoint resolvent
Original PDELib private-research proof, 2026-11-23. See SpatialPotential for
retained OpenAI/math multiplier attribution. This strengthens the physical
branch by the integral Hellmann–Feynman identity. Simplicity of the base
Dirichlet mode remains the explicit input e; it is not a conclusion. -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace MeasureTheory Set Filter
open scoped Topology
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.DirichletSpectrum
open PDELib.Operators.CompactEnergySpectrum
open PDELib.External.OpenAI.Analysis.PDE.Weak
namespace PDELibNextR6.Spectral.SpatialPotential
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem exists_dirichlet_branch_with_variation (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d:ℝ)) (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V)
    {B : ℝ} (hB : ∀ x, |V x| ≤ B) {lam0 : ℝ} :
    let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
    let j := value h hb hd
    ∀ e : ℝ ≃L[ℝ] ((1:DirichletGradient.Energy h →L[ℝ] DirichletGradient.Energy h)-lam0 • gram j).ker,
    ∃ (lam : ℝ → ℝ) (u : ℝ → H10 h),
      lam 0=lam0 ∧ u 0=(DirichletGradient.equiv h hb hd).symm (e 1) ∧
      AnalyticAt ℝ lam 0 ∧ AnalyticAt ℝ u 0 ∧
      HasDerivAt lam ((∫ x in Ω, V x * H10.toL2 h (u 0) x * H10.toL2 h (u 0) x) /
        (∫ x in Ω, H10.toL2 h (u 0) x * H10.toL2 h (u 0) x)) 0 ∧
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
  have h0 : u 0 ≠ 0 := he.self_of_nhds.2.2.1
  have hj0 : j (u 0) ≠ 0 := fun hz => h0 (value_injective h hb hd (hz.trans (map_zero j).symm))
  have hm : inner ℝ (gram j (u 0)) (u 0) ≠ 0 := by
    rw [gram_pair]
    exact (real_inner_self_pos.mpr hj0).ne'
  have der := PotentialBranch.first_variation (H := DirichletGradient.Energy h) (gram j) K hsa
    lam u al au (he.mono (fun _ ht => ht.2.2.2)) hm
  change HasDerivAt lam (inner ℝ (energyPotential j (cutoffL2 V hV hB) (u 0)) (u 0) /
    inner ℝ (gram j (u 0)) (u 0)) 0 at der
  rw [potential_pair,potential_integral,gram_pair,L2.inner_def] at der
  refine ⟨lam,fun t => Ec (u t),hl,congrArg (fun w => Ec w) hu,al,AEc,?_,?_⟩
  · exact der
  · filter_upwards [he] with t ht
    refine ⟨fun hz => ht.2.2.1 (E.injective (hz.trans (map_zero E).symm)),?_⟩
    exact weakMode_of_energy h hb hd V hV hB t (lam t) (u t) ht.2.2.2

/-- Compactness, selfadjointness and parameter analyticity of the actual L²
inverse for the spatial Schrödinger family, near parameter zero. -/
theorem dirichlet_resolvent_properties (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d:ℝ)) (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V)
    {B : ℝ} (hB : ∀ x, |V x| ≤ B) :
    let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
    let j := value h hb hd
    let K := energyPotential j (cutoffL2 V hV hB)
    AnalyticAt ℝ (PotentialResolvent.resolvent j K) 0 ∧
      (∀ t, IsCompactOperator (PotentialResolvent.resolvent j K t)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (PotentialResolvent.resolvent j K t).IsSymmetric := by
  intro completeEnergy
  let : CompleteSpace (DirichletGradient.Energy h) := completeEnergy
  intro j K
  refine ⟨PotentialResolvent.resolvent_analytic j K,
    fun t => PotentialResolvent.resolvent_compact j (value_compact h hb hd) K t,?_⟩
  apply PotentialResolvent.resolvent_symmetric
  apply potential_symmetric
  intro u v
  exact (inner_cutoffL2 V hV hB u v).symm

end PDELibNextR6.Spectral.SpatialPotential
