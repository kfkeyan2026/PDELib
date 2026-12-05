module
public import PDELibNextR6.Spectral.PotentialBranch

/-! # Compact selfadjoint L² resolvents of bounded potential forms
Original PDELib private-research implementation, 2026-11-23. The energy
coordinate inverse used to construct the branch need not be selfadjoint.
The physical-space resolvent defined here is selfadjoint, with proofs of
compactness and analyticity from the compact embedding and bounded form. -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace Filter
open scoped Topology
namespace PDELibNextR6.Spectral.PotentialResolvent
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
local notation "Ops" => H →L[ℝ] H

def resolvent (j : H →L[ℝ] L) (K : Ops) (t : ℝ) : L →L[ℝ] L :=
  j.comp ((Ring.inverse (1+t • K)).comp j.adjoint)

theorem resolvent_compact (j : H →L[ℝ] L) (hj : IsCompactOperator j) (K : Ops) (t : ℝ) :
    IsCompactOperator (resolvent j K t) := hj.comp_clm _

omit [CompleteSpace H] in
theorem inverse_symmetric (A : Ops) (hA : A.IsSymmetric) (hu : IsUnit A) :
    (Ring.inverse A).IsSymmetric := by
  have hi (x : H) : A (Ring.inverse A x)=x :=
    congrArg (fun T : Ops => T x) (Ring.mul_inverse_cancel A hu)
  intro x y
  calc
    inner ℝ (Ring.inverse A x) y = inner ℝ (Ring.inverse A x) (A (Ring.inverse A y)) := by rw [hi]
    _ = inner ℝ (A (Ring.inverse A x)) (Ring.inverse A y) := (hA _ _).symm
    _ = inner ℝ x (Ring.inverse A y) := by rw [hi]

theorem resolvent_symmetric (j : H →L[ℝ] L) (K : Ops) (hK : K.IsSymmetric) :
    ∀ᶠ t in 𝓝 (0:ℝ), (resolvent j K t).IsSymmetric := by
  filter_upwards [PotentialBranch.eventually_unit K] with t ht
  have hA : ((1:Ops)+t • K).IsSymmetric := by
    intro x y
    change inner ℝ (x+t • K x) y = inner ℝ x (y+t • K y)
    simp only [inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    have hxy : inner ℝ (K x) y=inner ℝ x (K y) := hK x y
    rw [hxy]
  have hI := inverse_symmetric _ hA ht
  intro x y
  change inner ℝ (j (Ring.inverse (1+t • K) (j.adjoint x))) y =
    inner ℝ x (j (Ring.inverse (1+t • K) (j.adjoint y)))
  rw [←j.adjoint_inner_right,←j.adjoint_inner_left]
  exact hI _ _

theorem resolvent_analytic (j : H →L[ℝ] L) (K : Ops) :
    AnalyticAt ℝ (resolvent j K) 0 := by
  have hI : AnalyticAt ℝ (fun t : ℝ => Ring.inverse ((1:Ops)+t • K)) 0 := by
    have h := PotentialBranch.inverse_analytic (1:Ops) K
    change AnalyticAt ℝ (fun t : ℝ => Ring.inverse ((1:Ops)+t • K)*(1:Ops)) 0 at h
    simpa only [mul_one] using h
  let R : Ops →L[ℝ] (L →L[ℝ] H) := (compL ℝ L H H).flip j.adjoint
  let T : (L →L[ℝ] H) →L[ℝ] (L →L[ℝ] L) := compL ℝ L H L j
  exact (T.analyticAt _).comp ((R.analyticAt _).comp hI)


/-- The resolvent is the value of the unique energy solution of the form
problem. The equation is proved for every forcing and every energy test. -/
theorem weak_solution (j : H →L[ℝ] L) (K : Ops) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ f : L, ∃! u : H,
      j u=resolvent j K t f ∧ ∀ v : H,
        inner ℝ u v+t*inner ℝ (K u) v=inner ℝ f (j v) := by
  filter_upwards [PotentialBranch.eventually_unit K] with t ht
  let A : Ops := 1+t • K
  have hi (w : H) : A (Ring.inverse A w)=w :=
    congrArg (fun T : Ops => T w) (Ring.mul_inverse_cancel A ht)
  have hir (w : H) : Ring.inverse A (A w)=w :=
    congrArg (fun T : Ops => T w) (Ring.inverse_mul_cancel A ht)
  intro f
  refine ⟨Ring.inverse A (j.adjoint f),⟨rfl,?_⟩,?_⟩
  · intro v
    have hv := congrArg (fun w => inner ℝ w v) (hi (j.adjoint f))
    change inner ℝ (Ring.inverse A (j.adjoint f)+t • K (Ring.inverse A (j.adjoint f))) v=
      inner ℝ (j.adjoint f) v at hv
    simpa only [inner_add_left,real_inner_smul_left,j.adjoint_inner_left] using hv
  · intro u hu
    have he : A u=j.adjoint f := by
      apply ext_inner_right ℝ
      intro v
      change inner ℝ (u+t • K u) v=inner ℝ (j.adjoint f) v
      simpa only [inner_add_left,real_inner_smul_left,j.adjoint_inner_left] using hu.2 v
    rw [←hir u,he]

end PDELibNextR6.Spectral.PotentialResolvent
