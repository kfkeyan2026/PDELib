import PDELibNextR49.Bubble.ResidualDerivative

/-!
# Actual source and Poisson-section parameter derivatives

Original private PDELib R50 proofs by OpenAI Codex (contributor source_r50).
The source operator is the unchanged R30/R29 actual compact three-mode source.
Its derivative is proved in the uniform/operator norm, with exact spatial
evaluation in terms of the original smooth sourceFamily. The derivative of
the actual zero-trace section is the fixed Poisson operator applied to this
source derivative. No derivative, PDE, inverse or uniform-scale estimate is
assumed. Retain inherited PDELib, Mathlib, DifferentialGeometry and all source
author notices. Personal research only; no external publication/transmission.
-/
noncomputable section
open Set
open scoped Topology ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR50.SourceDerivative
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poissonZeroTrace)
open PDELibNextR49.ResidualC1 (Parameter)
open PDELibNextR49.ResidualDerivative (sectionMap)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The actual source operator in scale-centre-load coordinates. -/
def sourceOperator (D : Domain) (q : Parameter) :
    (Fin 3 → ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  PDELibNextR30.BanachParametersBubble.sourceOperator D q.1

theorem sourceOperator_eq_original (D : Domain) {q : Parameter} (hq : 0<q.1.1) :
    sourceOperator D q = PDELibNextR29.SmoothBubbleSource.sourceOperator D hq q.1.2 :=
  PDELibNextR30.BanachParametersBubble.sourceOperator_eq D hq

theorem geometry_sourceOperator_contDiffAt (D : Domain) {p : ℝ × ℂ} (hp : 0<p.1) :
    ContDiffAt ℝ 1 (PDELibNextR30.BanachParametersBubble.sourceOperator D) p :=
  (PDELibNextR30.BanachParametersBubble.sourceOperator_contDiffOn D).contDiffAt
    (PDELibNextR30.BanachParametersBubble.positive_isOpen.mem_nhds hp)

theorem sourceOperator_contDiffAt (D : Domain) {q : Parameter} (hq : 0<q.1.1) :
    ContDiffAt ℝ 1 (sourceOperator D) q :=
  (geometry_sourceOperator_contDiffAt D hq).comp q contDiffAt_fst

theorem sourceOperator_hasFDerivAt (D : Domain) {q : Parameter} (hq : 0<q.1.1) :
    HasFDerivAt (sourceOperator D) (fderiv ℝ (sourceOperator D) q) q :=
  ((sourceOperator_contDiffAt D hq).differentiableAt (by norm_num)).hasFDerivAt

/-- The source has no physical-load contribution to its parameter derivative. -/
theorem sourceOperator_fderiv_geometry (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (h : Parameter) :
    fderiv ℝ (sourceOperator D) q h =
      fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceOperator D) q.1 h.1 := by
  have hd := ((geometry_sourceOperator_contDiffAt D hq).differentiableAt
    (by norm_num)).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜:=ℝ))
  have he := (sourceOperator_hasFDerivAt D hq).unique hd
  exact congrArg (fun T => T h) he

theorem sourceOperator_fderiv_load_zero (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (l : ℝ) : fderiv ℝ (sourceOperator D) q ((0,0),l)=0 := by
  rw [sourceOperator_fderiv_geometry D hq]
  exact map_zero _

/-- Exact actual-source synthesis before differentiating. -/
theorem geometry_sourceOperator_apply (D : Domain) (p : ℝ × ℂ) (a : Fin 3 → ℝ) :
    PDELibNextR30.BanachParametersBubble.sourceOperator D p a =
      ∑ i : Fin 3, a i • PDELibNextR30.BanachParametersBubble.sourceMap D i p := by
  simp only [PDELibNextR30.BanachParametersBubble.sourceOperator,
    sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

theorem geometry_sourceOperator_fderiv_apply (D : Domain) {p : ℝ × ℂ}
    (hp : 0<p.1) (v : ℝ × ℂ) (a : Fin 3 → ℝ) :
    (fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceOperator D) p v) a =
      ∑ i : Fin 3, a i • fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceMap D i) p v := by
  have ho := ((geometry_sourceOperator_contDiffAt D hp).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha := ho.clm_apply (hasFDerivAt_const a p)
  simp only [ContinuousLinearMap.comp_zero,zero_add] at ha
  have hs : HasFDerivAt
      (fun r : ℝ × ℂ => ∑ i : Fin 3, a i • PDELibNextR30.BanachParametersBubble.sourceMap D i r)
      (∑ i : Fin 3, a i • fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceMap D i) p) p := by
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin 3)), HasFDerivAt
        (fun r : ℝ × ℂ => a i • PDELibNextR30.BanachParametersBubble.sourceMap D i r)
        (a i • fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceMap D i) p) p := by
      intro i _
      exact (((PDELibNextR30.BanachParametersBubble.sourceMap_contDiffAt D i hp).differentiableAt
        (by norm_num)).hasFDerivAt).const_smul (a i)
    exact HasFDerivAt.fun_sum hi
  have hfun : (fun r : ℝ × ℂ =>
      PDELibNextR30.BanachParametersBubble.sourceOperator D r a) =
      (fun r : ℝ × ℂ => ∑ i : Fin 3, a i • PDELibNextR30.BanachParametersBubble.sourceMap D i r) := by
    funext r
    exact geometry_sourceOperator_apply D r a
  rw [← hfun] at hs
  have he := congrArg (fun T => T v) (ha.unique hs)
  simpa only [ContinuousLinearMap.flip_apply,sum_apply,
    smul_apply] using he

/-- Uniform-norm source differentiation agrees with the actual smooth spatial source. -/
theorem sourceOperator_fderiv_apply_point (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (h : Parameter) (a : Fin 3 → ℝ) (z : closure D.region) :
    (fderiv ℝ (sourceOperator D) q h) a z =
      ∑ i : Fin 3, a i *
        fderiv ℝ (PDELibNextR29.SmoothBubbleParameterSmooth.sourceFamily i)
          (q.1,(z:ℂ)) (h.1,0) := by
  rw [sourceOperator_fderiv_geometry D hq,geometry_sourceOperator_fderiv_apply D hq]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [PDELibNextR30.BanachParametersBubble.sourceMap_fderiv_apply D i hq]

/-- Exact Poisson source representation of the actual section. -/
theorem section_apply (D : Domain) (q : Parameter) (a : Fin 3 → ℝ) :
    sectionMap D q a = poissonZeroTrace D (sourceOperator D q a) := rfl

/-- Differentiation commutes with the fixed actual zero-trace Poisson solver. -/
theorem section_fderiv_apply (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (h : Parameter) (a : Fin 3 → ℝ) :
    (fderiv ℝ (sectionMap D) q h) a =
      poissonZeroTrace D ((fderiv ℝ (sourceOperator D) q h) a) := by
  have hQ := (sourceOperator_hasFDerivAt D hq).clm_apply (hasFDerivAt_const a q)
  simp only [ContinuousLinearMap.comp_zero,zero_add] at hQ
  have hP := (poissonZeroTrace D).hasFDerivAt.comp q hQ
  have hS := ((((PDELibNextR49.SectionC1.sectionZeroTrace_contDiffAt D hq).comp q
    contDiffAt_fst).differentiableAt (by norm_num)).hasFDerivAt).clm_apply
      (hasFDerivAt_const a q)
  simp only [ContinuousLinearMap.comp_zero,zero_add] at hS
  have he := hS.unique hP
  exact congrArg (fun T => T h) he

end PDELibNextR50.SourceDerivative
