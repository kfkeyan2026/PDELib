module

public import PDELibNextR3.Perturbation.SimpleSpectralProjection
public import PDELib.Perturbation.CompactReduction
public import Mathlib.Analysis.Analytic.Constructions

/-! # Analytic branches for an actual variational potential perturbation
Original PDELib implementation for private research, 2026-11-23.
Uses the prior PDELib analytic spectral chart and Mathlib's analytic inversion.
The base simple-eigenvalue chart is required; the perturbed inverse and its
analyticity are constructed from a compact mass operator and a bounded potential. -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace Filter
open scoped Topology
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace PDELibNextR6.Spectral.PotentialBranch
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Ops" => H →L[ℝ] H

def perturbedInverse (G K : Ops) (t : ℝ) : Ops :=
  Ring.inverse (1+t • K) * G

omit [CompleteSpace H] in
theorem inverse_zero (G K : Ops) : perturbedInverse G K 0=G := by
  simp [perturbedInverse]

theorem inverse_analytic (G K : Ops) : AnalyticAt ℝ (perturbedInverse G K) 0 := by
  have A : AnalyticAt ℝ (fun t : ℝ => (1:Ops)+t • K) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have BI : AnalyticAt ℝ (Ring.inverse : Ops → Ops) ((1:Ops)+(0:ℝ) • K) := by
    simpa using (analyticAt_inverse (𝕜:=ℝ) (1:Opsˣ))
  have B := BI.comp_of_eq A (by rfl)
  exact B.mul analyticAt_const

theorem eventually_unit (K : Ops) : ∀ᶠ t : ℝ in 𝓝 0, IsUnit ((1:Ops)+t • K) := by
  have C : ContinuousAt (fun t : ℝ => (1:Ops)+t • K) 0 := by fun_prop
  have ev : ∀ᶠ y : Ops in 𝓝 (1:Ops), IsUnit y := Units.isOpen.mem_nhds isUnit_one
  simpa only [zero_smul,add_zero] using C.tendsto.eventually (by simpa using ev)

/-- An analytic weak eigenbranch for (I+tK)u=lamGu.  Its base eigenspace is
ker(I−lam0G). Compactness proves closed range; no perturbed spectral premise is used. -/
theorem exists_branch (G K : Ops) (hG : G.adjoint=G) (hcompact : IsCompactOperator G)
    {lam0 : ℝ} (e : ℝ ≃L[ℝ] ((1:Ops)-lam0 • G).ker) :
    ∃ (lam : ℝ → ℝ) (u : ℝ → H),
      lam 0=lam0 ∧ u 0=(e 1:H) ∧ AnalyticAt ℝ lam 0 ∧ AnalyticAt ℝ u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), AnalyticAt ℝ lam t ∧ AnalyticAt ℝ u t ∧ u t≠0 ∧
        ((1:Ops)+t • K) (u t)=lam t • G (u t) := by
  let T : Ops := 1-lam0 • G
  have hsa : T.adjoint=T := by
    simp only [T,map_sub,map_smul,hG]
    congr 1
    exact adjoint_id
  have hc : IsClosed (T.range : Set H) :=
    (PDELib.Perturbation.HilbertReduction.compact_perturbation (lam0 • G)
      (hcompact.smul _) (by simp [hG])).1
  obtain ⟨l,v,Q,hl,hv,hal,hav,_,_,he⟩ :=
    PDELib.Perturbation.SimpleSpectralProjection.analytic_eigenprojection T hsa hc e
  let S (t : ℝ) : Ops := 1-lam0 • perturbedInverse G K t-T
  have S0 : S 0=0 := by simp [S,T,inverse_zero]
  have AS : AnalyticAt ℝ S 0 := by
    unfold S
    exact ((analyticAt_const (v := (1:Ops))).sub
      ((analyticAt_const (v := lam0)).smul (inverse_analytic G K))).sub
        (analyticAt_const (v := T))
  let l' (t : ℝ) := l (S t)
  let u (t : ℝ) := v (S t)
  have l0 : l' 0=0 := by simp [l',S0,hl]
  have u0 : u 0=(e 1:H) := by
    change v (S 0)=_
    rw [S0]
    exact hv
  have Al : AnalyticAt ℝ l' 0 := (S0.symm ▸ hal).comp AS
  have Au : AnalyticAt ℝ u 0 := (S0.symm ▸ hav).comp AS
  let lam (t : ℝ) := lam0/(1-l' t)
  have Alam : AnalyticAt ℝ lam 0 := analyticAt_const.div
    (analyticAt_const.sub Al) (by simp [l0])
  refine ⟨lam,u,by simp [lam,l0],u0,Alam,Au,?_⟩
  have ev := AS.continuousAt.tendsto.eventually (S0 ▸ he)
  have ene : ∀ᶠ t in 𝓝 (0:ℝ), 1-l' t≠0 :=
    (continuousAt_const.sub Al.continuousAt).eventually_ne (by simp [l0])
  filter_upwards [ev,ene,eventually_unit K,Alam.eventually_analyticAt,Au.eventually_analyticAt]
    with t ht hne hunit hla hua
  refine ⟨hla,hua,ht.2.2.2.1,?_⟩
  have HE := ht.2.2.2.2.1
  have E : (1-l' t) • u t = lam0 • perturbedInverse G K t (u t) := by
    change (T+S t) (u t)=l' t • u t at HE
    have TS : T+S t=1-lam0 • perturbedInverse G K t := by dsimp [S]; abel
    rw [TS] at HE
    change u t-lam0 • perturbedInverse G K t (u t)=l' t • u t at HE
    rw [sub_smul,one_smul]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp HE).trans (add_comm _ _))
  have C := congrArg (fun w => ((1:Ops)+t • K) w) E
  have ID : ((1:Ops)+t • K) * perturbedInverse G K t=G := by
    rw [perturbedInverse,←mul_assoc,Ring.mul_inverse_cancel _ hunit,one_mul]
  simp only [map_smul] at C
  have CX : ((1:Ops)+t • K) (perturbedInverse G K t (u t))=G (u t) :=
    congrArg (fun A : Ops => A (u t)) ID
  rw [CX] at C
  have V := congrArg (fun x : H => (1-l' t)⁻¹ • x) C
  simpa [smul_smul,hne,lam,div_eq_mul_inv,mul_comm] using V

end PDELibNextR6.Spectral.PotentialBranch
