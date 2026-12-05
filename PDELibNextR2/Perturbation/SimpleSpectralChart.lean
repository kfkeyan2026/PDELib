module
public import PDELib.Perturbation.AnalyticBranch
public import PDELib.Perturbation.HilbertReduction

/-! # Simple isolated eigenpair as a nonsingular normalized equation
The unperturbed derivative T is the original operator with its eigenvalue
subtracted. We fix the projection of the eigenvector to its one-dimensional
eigenspace. In these coordinates the nonlinear equation has a bounded inverse
at the base point. -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace PDELib.Perturbation.SimpleSpectralChart
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Original shifted spectral equation in the affine normalization v+w. -/
def residual (T : H →L[ℝ] H) (v : H) (z : (H →L[ℝ] H) × (ℝ × T.kerᗮ)) : H :=
  T z.2.2 + z.1 (v + z.2.2) - z.2.1 • (v + z.2.2)

omit [CompleteSpace H] in
theorem analytic_residual (T : H →L[ℝ] H) (v : H) :
    AnalyticAt ℝ (residual T v) (0,0) := by
  have h : ContDiff ℝ ω (residual T v)  := by
    let Z := (H →L[ℝ] H) × (ℝ × T.kerᗮ)
    have hw : ContDiff ℝ ω (fun z : Z => (z.2.2 : H)) :=
      T.kerᗮ.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd)
    unfold residual
    exact ((T.contDiff.comp hw).add (contDiff_fst.clm_apply (contDiff_const.add hw))).sub
      ((contDiff_fst.comp contDiff_snd).smul (contDiff_const.add hw))
  exact h.contDiffAt.analyticAt

/-- The derivative in eigenvalue and normalized eigenstate coordinates. -/
def block (T : H →L[ℝ] H) (v : H) : (ℝ × T.kerᗮ) →L[ℝ] H :=
  T.comp (T.kerᗮ.subtypeL.comp (snd ℝ ℝ T.kerᗮ)) - (fst ℝ ℝ T.kerᗮ).smulRight v

omit [CompleteSpace H] in
theorem block_apply (T : H →L[ℝ] H) (v : H) (q : ℝ × T.kerᗮ) :
    block T v q = T q.2 - q.1 • v := rfl

omit [CompleteSpace H] in
theorem state_derivative (T : H →L[ℝ] H) (v : H) :
    fderiv ℝ (residual T v) (0,0) ∘L inr ℝ (H →L[ℝ] H) (ℝ × T.kerᗮ) = block T v := by
  let i := inr ℝ (H →L[ℝ] H) (ℝ × T.kerᗮ)
  let L := T.kerᗮ.subtypeL.comp (snd ℝ ℝ T.kerᗮ)
  let h₁ := ((T.comp L).hasFDerivAt (x := (0 : ℝ × T.kerᗮ)))
  let h₂ := ((fst ℝ ℝ T.kerᗮ).hasFDerivAt (x := (0 : ℝ × T.kerᗮ))).smul (L.hasFDerivAt.const_add v)
  have hF : HasFDerivAt (residual T v ∘ i) (block T v) 0 := by
    convert h₁.sub h₂ using 1
    · funext q
      simp [residual,i,L]
    · apply ContinuousLinearMap.ext
      intro q
      simp [block,L]
  have hi := ((analytic_residual T v).differentiableAt.hasFDerivAt).comp (0 : ℝ × T.kerᗮ) i.hasFDerivAt
  exact hi.unique hF

/-- Closed range and self-adjointness give inversion on the orthogonal
complement. The kernel generator supplies inversion of the scalar block. -/
theorem block_invertible (T : H →L[ℝ] H) (hself : T.adjoint = T) (hc : IsClosed (T.range : Set H))
    (e : ℝ ≃L[ℝ] T.ker) : (block T (e 1)).IsInvertible := by
  obtain ⟨A,hA⟩ := HilbertReduction.complementMap_isInvertible T hself hc
  let k := (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).trans e
  refine ⟨(k.prodCongr A).trans (HilbertReduction.coordinates T),?_⟩
  apply ContinuousLinearMap.ext
  intro q
  have hmem : T q.2 ∈ T.kerᗮ := by
    exact (SetLike.ext_iff.mp (HilbertReduction.range_eq_complement T hself hc) _).mp
      (LinearMap.mem_range_self T.toLinearMap (q.2 : H))
  have hAq : (A q.2 : H) = T (q.2:H) := by
    have he := congrArg (fun a : T.kerᗮ →L[ℝ] T.kerᗮ => a q.2) hA
    change A q.2 = T.kerᗮ.orthogonalProjectionOnto (T (q.2:H)) at he
    rw [show T.kerᗮ.orthogonalProjectionOnto (T (q.2:H)) = ⟨_,hmem⟩ from
      T.kerᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_,hmem⟩ : T.kerᗮ)] at he
    exact congrArg Subtype.val he
  have he (r : ℝ) : (e r:H) = r • (e 1:H) := by
    have hm := e.map_smul r (1 : ℝ)
    exact congrArg Subtype.val (by simpa only [smul_eq_mul,mul_one] using hm : e r = r • e 1)
  change (k q.1 : H) + A q.2 = T q.2 - q.1 • (e 1 : H)
  change (e (-q.1) : H) + A q.2 = _
  rw [hAq,he,neg_smul]
  abel

end PDELib.Perturbation.SimpleSpectralChart
