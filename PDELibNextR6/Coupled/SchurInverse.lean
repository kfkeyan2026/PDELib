import PDELib.Operators.Schur
import PDELib.Variational.DualEquation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A quantitative inverse for the genuinely indefinite block operator
    (u,v) ↦ (u + K* v, K u - v).
The Schur complement is coercive for every bounded K. Its energy estimate
is independent of the size of K. This file reuses PDELib's block elimination
and Lax–Milgram solver. New proofs written for the private PDELib R6 project. -/
noncomputable section
open scoped InnerProductSpace
namespace PDELibNextR6.Coupled
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def schurForm (K : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ContinuousLinearMap.id ℝ H + K.adjoint.comp K)

theorem schurForm_apply (K : H →L[ℝ] H) (u w : H) :
    schurForm K u w = inner ℝ u w + inner ℝ (K u) (K w) := by
  change inner ℝ (u + K.adjoint (K u)) w = _
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]

theorem schur_coercive (K : H →L[ℝ] H) : IsCoercive (schurForm K) := by
  refine ⟨1,by norm_num,fun u => ?_⟩
  rw [schurForm_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖K u‖]

/-- The solved Schur complement, obtained from coercivity without a spectral-gap premise. -/
def first (K : H →L[ℝ] H) (f g : H) : H :=
  PDELib.Variational.DualEquation.solve (schur_coercive K) (innerSL ℝ (f + K.adjoint g))

def second (K : H →L[ℝ] H) (f g : H) : H := K (first K f g)-g

theorem first_equation (K : H →L[ℝ] H) (f g : H) :
    first K f g + K.adjoint (K (first K f g)) = f+K.adjoint g := by
  apply ext_inner_right ℝ
  intro w
  exact PDELib.Variational.DualEquation.solves (schur_coercive K)
    (innerSL ℝ (f+K.adjoint g)) w

/-- Reuse the library's original exact block-elimination theorem. -/
theorem block_iff (K : H →L[ℝ] H) (f g u v : H) :
    (u + K.adjoint v = f ∧ K u - v = g) ↔
      (u + K.adjoint (K u) = f + K.adjoint g ∧ v = K u - g) := by
  simpa [sub_eq_add_neg] using
    (PDELib.Operators.Schur.schur_equations_iff (LinearMap.id : H →ₗ[ℝ] H)
      K.toLinearMap K.adjoint.toLinearMap (LinearEquiv.neg ℝ) u v f g)

theorem block_equations (K : H →L[ℝ] H) (f g : H) :
    first K f g + K.adjoint (second K f g) = f ∧
    K (first K f g)-second K f g=g :=
  (block_iff K f g _ _).mpr ⟨first_equation K f g, rfl⟩

theorem block_unique (K : H →L[ℝ] H) (f g u v : H)
    (h1 : u+K.adjoint v=f) (h2 : K u-v=g) :
    u=first K f g ∧ v=second K f g := by
  obtain ⟨hschur, vform⟩ := (block_iff K f g u v).mp ⟨h1,h2⟩
  have hu : u=first K f g := by
    apply (schur_coercive K).continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro w
    rw [(schur_coercive K).continuousLinearEquivOfBilin_apply,
      (schur_coercive K).continuousLinearEquivOfBilin_apply]
    change inner ℝ (u+K.adjoint (K u)) w = inner ℝ (first K f g+K.adjoint (K (first K f g))) w
    rw [hschur,first_equation]
  exact ⟨hu,by simpa [second,hu] using vform⟩

/-- Sum energy estimate. The constant 2 holds for every bounded coupling K. -/
theorem block_bound (K : H →L[ℝ] H) (f g u v : H)
    (h1 : u+K.adjoint v=f) (h2 : K u-v=g) :
    ‖u‖+‖v‖ ≤ 2*(‖f‖+‖g‖) := by
  have A := congrArg (fun w => inner ℝ w u) h1
  have B := congrArg (fun w => inner ℝ w v) h2
  simp only [inner_add_left,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at A B
  rw [real_inner_comm (K u) v] at A
  have E : ‖u‖^2+‖v‖^2=inner ℝ f u-inner ℝ g v := by linarith
  have Q : ‖u‖^2+‖v‖^2≤‖f‖*‖u‖+‖g‖*‖v‖ := by
    rw [E]
    have F := real_inner_le_norm f u
    have G := real_inner_le_norm (-g) v
    simp only [inner_neg_left,norm_neg] at G
    linarith
  have P : ‖u‖^2+‖v‖^2≤(‖f‖+‖g‖)*(‖u‖+‖v‖) := by
    nlinarith [mul_nonneg (norm_nonneg f) (norm_nonneg v),
      mul_nonneg (norm_nonneg g) (norm_nonneg u)]
  by_cases hz : ‖u‖ + ‖v‖ = 0
  · rw [hz]
    positivity
  have hp : 0 < ‖u‖ + ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  apply le_of_mul_le_mul_right (a := ‖u‖ + ‖v‖) ?_ hp
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

/-- Positive and negative copies of H remain present at every coupling strength. -/
def quadratic (K : H →L[ℝ] H) (u v : H) : ℝ :=
  inner ℝ u u+2*inner ℝ (K u) v-inner ℝ v v

omit [CompleteSpace H] in
theorem quadratic_signs (K : H →L[ℝ] H) {w : H} (hw : w≠0) :
    0<quadratic K w 0 ∧ quadratic K 0 w<0 := by
  have hp := norm_pos_iff.mpr hw
  simp only [quadratic,map_zero,inner_zero_right,inner_zero_left,mul_zero,add_zero,
    sub_zero,zero_sub,real_inner_self_eq_norm_sq]
  constructor <;> nlinarith


/-- A Hilbert-energy equation driven by a bounded symmetric spatial operator. -/
def EmbeddedSystem {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (j : H →L[ℝ] L) (M : L →L[ℝ] L) (f g : L) (u v : H) : Prop :=
  (∀ w, inner ℝ u w + inner ℝ (M (j v)) (j w) = inner ℝ f (j w)) ∧
  (∀ w, inner ℝ (M (j u)) (j w) - inner ℝ v w = inner ℝ g (j w))

/-- Transfer the uniform inverse along any bounded Hilbert embedding.
Only symmetry of the lower-order operator is required. -/
theorem embedded_exists_unique {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [CompleteSpace L] (j : H →L[ℝ] L) (M : L →L[ℝ] L)
    (hM : ∀ x y, inner ℝ (M x) y = inner ℝ x (M y)) (f g : L) :
    ∃ u v, EmbeddedSystem j M f g u v ∧
      (∀ u' v', EmbeddedSystem j M f g u' v' → u'=u ∧ v'=v) ∧
      ‖u‖ + ‖v‖ ≤ 2 * ‖j‖ * (‖f‖ + ‖g‖) := by
  let K : H →L[ℝ] H := j.adjoint.comp (M.comp j)
  have Kpair (x y : H) : inner ℝ (K x) y = inner ℝ (M (j x)) (j y) := by
    exact ContinuousLinearMap.adjoint_inner_left j _ _
  have Kself : K.adjoint = K := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, Kpair]
    rw [real_inner_comm (K y) x, Kpair, hM, real_inner_comm (M (j x)) (j y)]
  let F := j.adjoint f
  let G := j.adjoint g
  have bridge (u v : H) : EmbeddedSystem j M f g u v ↔
      u + K.adjoint v = F ∧ K u - v = G := by
    rw [Kself]
    constructor
    · rintro ⟨hu,hv⟩
      constructor
      · apply ext_inner_right ℝ
        intro w
        simpa only [inner_add_left, Kpair, F, ContinuousLinearMap.adjoint_inner_left] using hu w
      · apply ext_inner_right ℝ
        intro w
        simpa only [inner_sub_left, Kpair, G, ContinuousLinearMap.adjoint_inner_left] using hv w
    · rintro ⟨hu,hv⟩
      constructor
      · intro w
        have h := congrArg (fun z => inner ℝ z w) hu
        simpa only [inner_add_left, Kpair, F, ContinuousLinearMap.adjoint_inner_left] using h
      · intro w
        have h := congrArg (fun z => inner ℝ z w) hv
        simpa only [inner_sub_left, Kpair, G, ContinuousLinearMap.adjoint_inner_left] using h
  refine ⟨first K F G, second K F G, (bridge _ _).mpr (block_equations K F G), ?_, ?_⟩
  · intro u v huv
    obtain ⟨hu,hv⟩ := (bridge u v).mp huv
    exact block_unique K F G u v hu hv
  · have bd := block_bound K F G _ _ (block_equations K F G).1 (block_equations K F G).2
    have hf : ‖F‖ ≤ ‖j‖ * ‖f‖ := by
      exact (j.adjoint.le_opNorm f).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    have hg : ‖G‖ ≤ ‖j‖ * ‖g‖ := by
      exact (j.adjoint.le_opNorm g).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    nlinarith

end PDELibNextR6.Coupled
