import PDELibNextR30.Bubble.BanachParametersJoint
import PDELibNextR29.Bubble.SmoothBubbleSourceBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual compact bubble and source families are C¹ in Banach norms

Original private PDELib R30 proofs by OpenAI Codex (contributor banach_parameters_r30).
The ambient continuous-map families equal the accepted physical functions for
positive scales. Their genuine uniform-norm C¹ regularity is derived from the
proved joint regularity and the compact restriction theorem; source/section
operator C¹ follows by finite linear synthesis. No concentration-uniform bound
or Jacobi inverse is claimed. Preserve inherited PDELib, Mathlib and source
credits. Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
open scoped ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
namespace PDELibNextR30.BanachParametersBubble
open PDELibNextR7.MovingProjection
open PDELibNextR29.SmoothBubbleParameterSmooth
open PDELibNextR29.SmoothBubbleBasis
abbrev Parameter := ℝ × ℂ

def positive : Set Parameter := {p | 0<p.1}

theorem positive_isOpen : IsOpen positive := isOpen_lt continuous_const continuous_fst

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

theorem rescaledSpatial_continuous (D : Domain) (p : Parameter) :
    Continuous (fun z : closure D.region => p.1⁻¹ • ((z:ℂ)-p.2)) := by
  exact (continuous_const : Continuous (fun _z : closure D.region => p.1⁻¹)).smul
    (continuous_subtype_val.sub continuous_const)

def basisMap (D : Domain) (i : Fin 3) (p : Parameter) : C(closure D.region,ℝ) :=
  ⟨fun z => basisFamily i (p,z),by
    exact (basis_continuous (by norm_num : (0:ℝ)<1) 0 i).comp
      (rescaledSpatial_continuous D p)⟩

def sourceMap (D : Domain) (i : Fin 3) (p : Parameter) : C(closure D.region,ℝ) :=
  ⟨fun z => sourceFamily i (p,z),by
    have hf : Continuous (fun z : closure D.region =>
        -Laplacian.laplacian (basis (by norm_num : (0:ℝ)<1) 0 i)
          (p.1⁻¹ • ((z:ℂ)-p.2))) :=
      (PDELibNextR29.SmoothBubbleSourcePoisson.laplacian_smooth
        (basis_smooth (by norm_num : (0:ℝ)<1) 0 i ⊤)).neg.continuous.comp
        (rescaledSpatial_continuous D p)
    exact (continuous_const : Continuous (fun _z : closure D.region => p.1⁻¹^2)).mul hf⟩

theorem basisMap_eq (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    basisMap D i p=PDELibNextR29.SmoothBubbleDomain.basisMap D hp p.2 i := by
  ext z
  exact basisFamily_eq hp p.2 z i

theorem sourceMap_eq (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    sourceMap D i p=PDELibNextR29.SmoothBubbleSource.sourceMap D hp p.2 i := by
  ext z
  exact sourceFamily_eq hp p.2 z i

/-- Actual source and basis families, as maps into the original uniform norm. -/
theorem basisMap_contDiffOn (D : Domain) (i : Fin 3) :
    ContDiffOn ℝ 1 (basisMap D i) positive := by
  apply BanachParametersJoint.contDiffOn_one_of_joint (basisMap D i)
    (basisFamily i) (fun z : closure D.region => (z:ℂ)) continuous_subtype_val
    (fun _ _ => rfl) positive_isOpen
  exact ((basisFamily_contDiffOn i).of_le (by norm_num)).mono (fun _ h => h.1)

theorem sourceMap_contDiffOn (D : Domain) (i : Fin 3) :
    ContDiffOn ℝ 1 (sourceMap D i) positive := by
  apply BanachParametersJoint.contDiffOn_one_of_joint (sourceMap D i)
    (sourceFamily i) (fun z : closure D.region => (z:ℂ)) continuous_subtype_val
    (fun _ _ => rfl) positive_isOpen
  exact ((sourceFamily_contDiffOn i).of_le (by norm_num)).mono (fun _ h => h.1)

theorem basisMap_contDiffAt (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ 1 (basisMap D i) p :=
  (basisMap_contDiffOn D i p hp).contDiffAt (positive_isOpen.mem_nhds hp)

theorem sourceMap_contDiffAt (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ 1 (sourceMap D i) p :=
  (sourceMap_contDiffOn D i p hp).contDiffAt (positive_isOpen.mem_nhds hp)

/-- Genuine uniform-norm derivative, evaluated at an actual spatial point. -/
theorem basisMap_fderiv_apply (D : Domain) (i : Fin 3) {p : Parameter}
    (hp : 0<p.1) (v : Parameter) (z : closure D.region) :
    fderiv ℝ (basisMap D i) p v z=fderiv ℝ (basisFamily i) (p,(z:ℂ)) (v,0) := by
  apply BanachParametersJoint.fderiv_apply_of_joint (basisMap D i)
    (basisFamily i) (fun z : closure D.region => (z:ℂ)) continuous_subtype_val
    (fun _ _ => rfl) positive_isOpen _ hp v z
  exact ((basisFamily_contDiffOn i).of_le (by norm_num)).mono (fun _ h => h.1)

theorem sourceMap_fderiv_apply (D : Domain) (i : Fin 3) {p : Parameter}
    (hp : 0<p.1) (v : Parameter) (z : closure D.region) :
    fderiv ℝ (sourceMap D i) p v z=fderiv ℝ (sourceFamily i) (p,(z:ℂ)) (v,0) := by
  apply BanachParametersJoint.fderiv_apply_of_joint (sourceMap D i)
    (sourceFamily i) (fun z : closure D.region => (z:ℂ)) continuous_subtype_val
    (fun _ _ => rfl) positive_isOpen _ hp v z
  exact ((sourceFamily_contDiffOn i).of_le (by norm_num)).mono (fun _ h => h.1)

def sectionOperator (D : Domain) (p : Parameter) :
    (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (basisMap D i p)

def sourceOperator (D : Domain) (p : Parameter) :
    (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (sourceMap D i p)

theorem sectionOperator_eq (D : Domain) {p : Parameter} (hp : 0<p.1) :
    sectionOperator D p=PDELibNextR29.SmoothBubbleDomain.sectionOperator D hp p.2 := by
  simp only [sectionOperator,PDELibNextR29.SmoothBubbleDomain.sectionOperator,basisMap_eq D _ hp]

theorem sourceOperator_eq (D : Domain) {p : Parameter} (hp : 0<p.1) :
    sourceOperator D p=PDELibNextR29.SmoothBubbleSource.sourceOperator D hp p.2 := by
  simp only [sourceOperator,PDELibNextR29.SmoothBubbleSource.sourceOperator,sourceMap_eq D _ hp]

theorem sectionOperator_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (sectionOperator D) positive := by
  apply ContDiffOn.sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 3→ℝ) C(closure D.region,ℝ))
    (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (basisMap_contDiffOn D i)

theorem sourceOperator_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (sourceOperator D) positive := by
  apply ContDiffOn.sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 3→ℝ) C(closure D.region,ℝ))
    (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (sourceMap_contDiffOn D i)

/-- Quantitative compact-parameter stability follows from proved Banach C¹. -/
theorem sectionOperator_lipschitzOn_compact (D : Domain) {K : Set Parameter}
    (hc : IsCompact K) (hv : Convex ℝ K) (hp : ∀p∈K,0<p.1) :
    ∃ L : NNReal, LipschitzOnWith L (sectionOperator D) K := by
  exact ((sectionOperator_contDiffOn D).mono hp).exists_lipschitzOnWith
    (by norm_num) hv hc

theorem sourceOperator_lipschitzOn_compact (D : Domain) {K : Set Parameter}
    (hc : IsCompact K) (hv : Convex ℝ K) (hp : ∀p∈K,0<p.1) :
    ∃ L : NNReal, LipschitzOnWith L (sourceOperator D) K := by
  exact ((sourceOperator_contDiffOn D).mono hp).exists_lipschitzOnWith
    (by norm_num) hv hc

end PDELibNextR30.BanachParametersBubble
