module

public import PDELib.Elliptic.SemilinearBarriers

/-!
Nonhomogeneous Dirichlet data represented by the actual affine Sobolev space
`g + H10 Ω`. This constructs a bounded solution operator on every bounded open
Euclidean domain in dimension greater than two; no trace-surjectivity or boundary
regularity theorem is assumed. The boundary datum is an H¹ lift, with equivalent
lifts differing by the closure of compact smooth tests.

Original R6 implementation, using PDELib's DirichletGradient construction and
mathlib's Hilbert-space adjoint. Private research continuation; the authors of
PDELib and mathlib retain the provenance and acknowledgments of their modules.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

namespace PDELibNextR6.Boundary.AffineDirichlet

open PDELib.FunctionSpaces.Sobolev DirichletGradient
open Set MeasureTheory Filter
open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private theorem adjoint_correction_pairing
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (j : E →L[ℝ] F) (k : E →L[ℝ] G) (f : F) (g : G) (v : E) :
    inner ℝ g (k v) + inner ℝ (j.adjoint f - k.adjoint g) v = inner ℝ f (j v) := by
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- The actual vector of weak partial derivatives of an H¹ element. -/
def fullGradient : H1 Ω →L[ℝ] PiLp 2 (fun _ : Fin d => DomainL2 Ω) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => H1.partialL2 i))

@[simp] theorem fullGradient_toH1 (hΩ : IsOpen Ω) (v : H10 hΩ) :
    fullGradient (H10.toH1 hΩ v) = gradient hΩ v := rfl

/-- Equality of boundary values expressed without presupposing a classical trace. -/
def SameBoundary (hΩ : IsOpen Ω) (u g : H1 Ω) : Prop :=
  u - g ∈ Set.range (H10.toH1 hΩ)

/-- The physical weak Poisson equation for a possibly nonzero boundary lift. -/
def Solves (hΩ : IsOpen Ω) (u : H1 Ω) (f : DomainL2 Ω) : Prop :=
  ∀ v : H10 hΩ, inner ℝ (fullGradient u) (gradient hΩ v) =
    inner ℝ f (H10.toL2 hΩ v)

theorem solves_iff_integrals (hΩ : IsOpen Ω) (u : H1 Ω) (f : DomainL2 Ω) :
    Solves hΩ u f ↔ ∀ v : H10 hΩ,
      (∑ i : Fin d, ∫ x in Ω,
        H1.partialL2 i u x * H1.partialL2 i (H10.toH1 hΩ v) x) =
      ∫ x in Ω, f x * H10.toL2 hΩ v x := by
  unfold Solves
  apply forall_congr'
  intro v
  have hp : inner ℝ (fullGradient u) (gradient hΩ v) =
      ∑ i : Fin d, ∫ x in Ω,
        H1.partialL2 i u x * H1.partialL2 i (H10.toH1 hΩ v) x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hf : inner ℝ f (H10.toL2 hΩ v) =
      ∫ x in Ω, f x * H10.toL2 hΩ v x := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hp, hf]

/-- Two solutions with the same forcing and the same affine boundary class coincide. -/
theorem unique (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    {u z g : H1 Ω} {f : DomainL2 Ω}
    (hu : SameBoundary hΩ u g) (hz : SameBoundary hΩ z g)
    (heu : Solves hΩ u f) (hez : Solves hΩ z f) : u = z := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨w, hw⟩ := hz
  have hid : H10.toH1 hΩ (v - w) = u - z := by
    change H10.toH1 hΩ v - H10.toH1 hΩ w = u - z
    rw [hv, hw]
    abel
  have he : inner ℝ (gradient hΩ (v - w)) (gradient hΩ (v - w)) = 0 := by
    change inner ℝ (fullGradient (H10.toH1 hΩ (v - w))) (gradient hΩ (v - w)) = 0
    rw [hid, map_sub, inner_sub_left, heu, hez, sub_self]
  have hzero : gradient hΩ (v - w) = 0 := inner_self_eq_zero.mp he
  have hvw : v - w = 0 := by
    apply (DirichletGradient.equiv hΩ hb hd).injective
    apply Subtype.ext
    exact hzero
  have : u - z = 0 := by rw [← hid, hvw, map_zero]
  exact sub_eq_zero.mp this

/-- A bounded linear solver in both the H¹ lift and the L² forcing.
The right inverse is constructed from the closed gradient range, not assumed. -/
theorem exists_solution_operator (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) :
    ∃ S : (H1 Ω × DomainL2 Ω) →L[ℝ] H1 Ω,
      ∀ g f, SameBoundary hΩ (S (g, f)) g ∧ Solves hΩ (S (g, f)) f := by
  let : CompleteSpace (Energy hΩ) := DirichletGradient.complete hΩ hb hd
  let e := DirichletGradient.equiv hΩ hb hd
  let j := (H10.toL2 hΩ).comp e.symm.toContinuousLinearMap
  let k : Energy hΩ →L[ℝ] PiLp 2 (fun _ : Fin d => DomainL2 Ω) :=
    (gradient hΩ).range.subtypeL
  let I := (H10.toH1 hΩ).comp e.symm.toContinuousLinearMap
  let C : (H1 Ω × DomainL2 Ω) →L[ℝ] Energy hΩ :=
    j.adjoint.comp (ContinuousLinearMap.snd ℝ _ _) -
      k.adjoint.comp (fullGradient.comp (ContinuousLinearMap.fst ℝ _ _))
  let S : (H1 Ω × DomainL2 Ω) →L[ℝ] H1 Ω :=
    ContinuousLinearMap.fst ℝ _ _ + I.comp C
  refine ⟨S, fun g f => ⟨?_, ?_⟩⟩
  · refine ⟨e.symm (C (g, f)), ?_⟩
    change I (C (g, f)) = (g + I (C (g, f))) - g
    abel
  · intro v
    change inner ℝ (fullGradient (g + H10.toH1 hΩ (e.symm (C (g, f)))))
      (gradient hΩ v) = _
    rw [map_add, fullGradient_toH1, inner_add_left]
    have he : inner ℝ (gradient hΩ (e.symm (C (g, f)))) (gradient hΩ v) =
        inner ℝ (C (g, f)) (e v) := by
      change inner ℝ (e (e.symm (C (g, f)))) (e v) = _
      rw [e.apply_symm_apply]
    rw [he]
    change inner ℝ (fullGradient g) (gradient hΩ v) +
      inner ℝ (j.adjoint f - k.adjoint (fullGradient g)) (e v) = _
    have hj : j (e v) = H10.toL2 hΩ v := by simp [j]
    have hk : k (e v) = gradient hΩ v := rfl
    simpa only [hj, hk] using adjoint_correction_pairing j k f (fullGradient g) (e v)

def solutionOperator (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) : (H1 Ω × DomainL2 Ω) →L[ℝ] H1 Ω :=
  (exists_solution_operator hΩ hb hd).choose

theorem solutionOperator_spec (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (g : H1 Ω) (f : DomainL2 Ω) :
    SameBoundary hΩ (solutionOperator hΩ hb hd (g, f)) g ∧
      Solves hΩ (solutionOperator hΩ hb hd (g, f)) f :=
  (exists_solution_operator hΩ hb hd).choose_spec g f

/-- Domain-dependent stability, simultaneously in the boundary lift and forcing. -/
theorem stability (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (g₁ g₂ : H1 Ω) (f₁ f₂ : DomainL2 Ω) :
    ‖solutionOperator hΩ hb hd (g₁, f₁) - solutionOperator hΩ hb hd (g₂, f₂)‖ ≤
      ‖solutionOperator hΩ hb hd‖ * max ‖g₁ - g₂‖ ‖f₁ - f₂‖ := by
  simpa only [← map_sub, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using
    (solutionOperator hΩ hb hd).le_opNorm ((g₁, f₁) - (g₂, f₂))

/-- The answer depends only on the boundary class, not on the chosen lift. -/
theorem lift_independent (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) {g₁ g₂ : H1 Ω}
    (h : SameBoundary hΩ g₁ g₂) (f : DomainL2 Ω) :
    solutionOperator hΩ hb hd (g₁, f) = solutionOperator hΩ hb hd (g₂, f) := by
  obtain ⟨v, hv⟩ := h
  have h₁ := solutionOperator_spec hΩ hb hd g₁ f
  have h₂ := solutionOperator_spec hΩ hb hd g₂ f
  apply unique hΩ hb hd (g := g₂) _ h₂.1 h₁.2 h₂.2
  obtain ⟨w, hw⟩ := h₁.1
  refine ⟨w + v, ?_⟩
  rw [map_add, hw, hv]
  abel

/-- The canonical weak harmonic representative of an affine H¹ boundary class. -/
def harmonicLift (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) : H1 Ω →L[ℝ] H1 Ω :=
  (solutionOperator hΩ hb hd).comp (ContinuousLinearMap.inl ℝ _ _)

theorem harmonicLift_spec (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (g : H1 Ω) :
    SameBoundary hΩ (harmonicLift hΩ hb hd g) g ∧
      Solves hΩ (harmonicLift hΩ hb hd g) 0 :=
  solutionOperator_spec hΩ hb hd g 0

theorem harmonicLift_eq_self (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) {g : H1 Ω} (hg : Solves hΩ g 0) :
    harmonicLift hΩ hb hd g = g := by
  apply unique hΩ hb hd (harmonicLift_spec hΩ hb hd g).1 _
    (harmonicLift_spec hΩ hb hd g).2 hg
  exact ⟨0, by simp⟩

/-- Harmonic lifting is a bounded projection, constructed on actual H¹ functions. -/
theorem harmonicLift_idempotent (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (g : H1 Ω) :
    harmonicLift hΩ hb hd (harmonicLift hΩ hb hd g) = harmonicLift hΩ hb hd g :=
  harmonicLift_eq_self hΩ hb hd (harmonicLift_spec hΩ hb hd g).2

/-- Its kernel is exactly H¹₀, establishing the precise boundary quotient. -/
theorem harmonicLift_eq_zero_iff (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (g : H1 Ω) :
    harmonicLift hΩ hb hd g = 0 ↔ g ∈ Set.range (H10.toH1 hΩ) := by
  constructor
  · intro hg
    obtain ⟨v, hv⟩ := (harmonicLift_spec hΩ hb hd g).1
    refine ⟨-v, ?_⟩
    change -(H10.toH1 hΩ v) = g
    rw [hv, hg]
    simp
  · rintro ⟨v, rfl⟩
    have h : SameBoundary hΩ (H10.toH1 hΩ v) 0 := ⟨v, by simp⟩
    change solutionOperator hΩ hb hd (H10.toH1 hΩ v, 0) = 0
    rw [lift_independent hΩ hb hd h 0]
    exact map_zero _

end PDELibNextR6.Boundary.AffineDirichlet
