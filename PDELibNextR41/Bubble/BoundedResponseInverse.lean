import PDELibNextR39.Bubble.ContractingDerivative

/-!
# A bounded augmented response operator from a small state perturbation

Original private PDELib R41 proofs by OpenAI Codex (contributor joint_response_bound).
The operator is constructed from the Neumann inverse of identity minus the
actual state block, reusing the accepted R39 norm-small inversion lemma and
Mathlib's continuous linear equivalences (Mathlib contributors, Apache 2.0).
The source control function need only be subadditive: homogeneity is not
needed because the constructed response inherits linearity from the given
operators. The norm bound controls state and multiplier together. No inverse
or solution of the perturbed equation is a hypothesis. This abstract module
does not alone establish any PDE, Robin expansion or reduced zero.
Inherited authors and licenses retained. Personal research use only.
-/

noncomputable section

namespace PDELibNextR41.BoundedResponseInverse

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The small state block constructs an actual continuous linear augmented
response. Its fixed equation has a unique state/multiplier pair for each source. -/
theorem exists_inverse
    (S : F →L[ℝ] E × G) (B : E →L[ℝ] F)
    (hsmall : ‖(ContinuousLinearMap.fst ℝ E G).comp (S.comp B)‖ < 1) :
    ∃ T : F →L[ℝ] E × G,
      (∀ f : F, T f = S (f+B (T f).1)) ∧
      (∀ (f : F) (v : E) (a : G), (v,a)=S (f+B v) → (v,a)=T f) := by
  let P : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E G).comp S
  let A : E →L[ℝ] E := P.comp B
  have hA : ‖A‖<1 := hsmall
  obtain ⟨e,he⟩ := PDELibNextR39.ContractingDerivative.id_sub_isInvertible A hA
  let V : F →L[ℝ] E := (e.symm : E →L[ℝ] E).comp P
  let T : F →L[ℝ] E × G := S.comp (ContinuousLinearMap.id ℝ F+B.comp V)
  have hV (f : F) : (ContinuousLinearMap.id ℝ E-A) (V f)=P f := by
    rw [←he]
    exact e.apply_symm_apply (P f)
  have hstate (f : F) : (T f).1=V f := by
    have H := hV f
    change V f-P (B (V f))=P f at H
    change (S (f+B (V f))).1=V f
    change P (f+B (V f))=V f
    rw [map_add]
    exact (sub_eq_iff_eq_add.mp H).symm
  have hfixed (f : F) : T f=S (f+B (T f).1) := by
    rw [hstate]
    rfl
  refine ⟨T,hfixed,?_⟩
  intro f v a hpair
  have hv : v=P (f+B v) := congrArg Prod.fst hpair
  have hev : (ContinuousLinearMap.id ℝ E-A) v=P f := by
    change v-P (B v)=P f
    rw [map_add] at hv
    exact sub_eq_iff_eq_add.mpr hv
  have hvV : v=V f := by
    apply e.injective
    change (e : E →L[ℝ] E) v=(e : E →L[ℝ] E) (V f)
    rw [he,hev,hV]
  calc
    (v,a)=S (f+B v) := hpair
    _ = S (f+B (T f).1) := by rw [hstate,hvV]
    _ = T f := (hfixed f).symm

/-- A weighted smallness estimate proves the required state-block bound and
constructs a response with the joint estimate `2 C N(f)`. The final three
conclusions are, in order, its equation, pair uniqueness, and joint bound. -/
theorem exists_bounded_inverse
    (S : F →L[ℝ] E × G) (B : E →L[ℝ] F) (N : F → ℝ) (C : ℝ)
    (hC : 0≤C)
    (hNadd : ∀ f g : F, N (f+g)≤N f+N g)
    (hS : ∀ f : F, ‖(S f).1‖+‖(S f).2‖≤C*N f)
    (hsmall : ∀ v : E, C*N (B v)≤(1/2:ℝ)*‖v‖) :
    ∃ T : F →L[ℝ] E × G,
      (∀ f : F, T f = S (f+B (T f).1)) ∧
      (∀ (f : F) (v : E) (a : G), (v,a)=S (f+B v) → (v,a)=T f) ∧
      (∀ f : F, ‖(T f).1‖+‖(T f).2‖≤2*C*N f) := by
  have hblock : ‖(ContinuousLinearMap.fst ℝ E G).comp (S.comp B)‖≤(1/2:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖(S (B v)).1‖≤(1/2:ℝ)*‖v‖
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hS (B v))).trans (hsmall v)
  obtain ⟨T,hfixed,hunique⟩ := exists_inverse S B (hblock.trans_lt (by norm_num))
  refine ⟨T,hfixed,hunique,?_⟩
  intro f
  have H : ‖(T f).1‖+‖(T f).2‖≤C*N f+(1/2:ℝ)*‖(T f).1‖ := by
    calc
      ‖(T f).1‖+‖(T f).2‖≤C*N (f+B (T f).1) := by
        conv_lhs => rw [hfixed f]
        exact hS _
      _ ≤ C*(N f+N (B (T f).1)) := mul_le_mul_of_nonneg_left (hNadd _ _) hC
      _ = C*N f+C*N (B (T f).1) := mul_add _ _ _
      _ ≤ C*N f+(1/2:ℝ)*‖(T f).1‖ := by linarith [hsmall (T f).1]
  have ha := norm_nonneg (T f).2
  nlinarith

end PDELibNextR41.BoundedResponseInverse
