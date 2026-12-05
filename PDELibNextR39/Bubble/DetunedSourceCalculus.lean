import PDELibNextR38.Bubble.DetunedStability
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Actual Banach-space calculus of the load-detuned exponential source

Original private PDELib R39 proofs by OpenAI Codex (contributor calculus_r39).
The exponential map is the genuine pointwise exponential on the original
compact domain closure. Its strict Fréchet derivative follows from Mathlib's
Banach-algebra exponential and the actual evaluation homomorphism. The physical
load and state derivatives are derived from the explicit accepted source.
Inherited PDELib, Mathlib and DifferentialGeometry authors/licenses retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR39.DetunedSourceCalculus
open PDELibNextR7.MovingProjection
open PDELibNextR38.DetunedStability (expMap)

/-- The actual pointwise exponential equals the Banach algebra exponential. -/
theorem expMap_eq (D : Domain) (u : C(closure D.region,ℝ)) :
    expMap D u=NormedSpace.exp u := by
  ext x
  have H := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (continuous_eval_const x) u
  simpa only [ContinuousMap.evalAlgHom_apply,←Real.exp_eq_exp_ℝ,expMap,ContinuousMap.coe_mk] using H.symm

/-- Strict derivative in the original supremum-norm function space. -/
theorem expMap_hasStrictFDerivAt (D : Domain) (u : C(closure D.region,ℝ)) :
    HasStrictFDerivAt (expMap D)
      (expMap D u • (1 : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ))) u := by
  have heq : expMap D=NormedSpace.exp := funext (expMap_eq D)
  rw [heq]
  exact hasStrictFDerivAt_exp (𝕂:=ℝ) (x:=u)

/-- The physical right-hand side produced by varying the logarithmic load. -/
def parameterField (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ*expMap D u

/-- The physical source linearization with respect to the state. -/
def stateField (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  parameterField D hδ hd hsep σ u-PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)

def stateDerivative (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ)) (stateField D hδ hd hsep σ u)

def parameterDerivative (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) : ℝ →L[ℝ] C(closure D.region,ℝ) :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (parameterField D hδ hd hsep σ u)

def jointDerivative (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) :
    (ℝ×C(closure D.region,ℝ)) →L[ℝ] C(closure D.region,ℝ) :=
  (parameterDerivative D hδ hd hsep σ u).coprod (stateDerivative D hδ hd hsep σ u)

@[simp] theorem parameterDerivative_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (t : ℝ) :
    parameterDerivative D hδ hd hsep σ u t=t • parameterField D hδ hd hsep σ u := rfl

@[simp] theorem stateDerivative_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u v : C(closure D.region,ℝ)) :
    stateDerivative D hδ hd hsep σ u v=stateField D hδ hd hsep σ u*v := rfl

@[simp] theorem jointDerivative_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (p : ℝ×C(closure D.region,ℝ)) :
    jointDerivative D hδ hd hsep σ u p=
      p.1 • parameterField D hδ hd hsep σ u+stateField D hδ hd hsep σ u*p.2 := rfl

/-- Exact simplification of the physical source, including its sign. -/
theorem source_normal (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) :
    PDELibNextR38.DetunedData.source D hδ hd hsep σ u=
      -PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)-
        PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)*u+
        Real.exp σ • (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep*expMap D u) := by
  ext x
  simp only [PDELibNextR38.DetunedData.source_apply,PDELibNextR38.DetunedData.defectMap,
    PDELibNextR38.DetunedData.coefficientMap,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.neg_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    expMap,ContinuousMap.coe_mk]
  ring

/-- Joint strict differentiation of the actual physical source in load and state. -/
theorem hasStrictFDerivAt_source (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) :
    HasStrictFDerivAt
      (fun p : ℝ×C(closure D.region,ℝ)=>PDELibNextR38.DetunedData.source D hδ hd hsep p.1 p.2)
      (jointDerivative D hδ hd hsep σ u) (σ,u) := by
  let X := C(closure D.region,ℝ)
  let B := PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)
  let A := PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep
  have hs := (ContinuousLinearMap.snd ℝ ℝ X).hasStrictFDerivAt (x:=(σ,u))
  have ht := (ContinuousLinearMap.fst ℝ ℝ X).hasStrictFDerivAt (x:=(σ,u))
  have he := (Real.hasStrictDerivAt_exp σ).hasStrictFDerivAt.comp (σ,u) ht
  have hu := (expMap_hasStrictFDerivAt D u).comp (σ,u) hs
  have H := ((hasStrictFDerivAt_const (-B) (σ,u)).sub (hs.const_mul B)).add (he.smul (hu.const_mul A))
  convert H using 1
  · funext p
    exact source_normal D hδ hd hsep p.1 p.2
  · apply ContinuousLinearMap.ext
    intro p
    apply ContinuousMap.ext
    intro x
    simp [jointDerivative,parameterDerivative,stateDerivative,stateField,parameterField,
      PDELibNextR38.DetunedData.coefficientMap,
      ContinuousLinearMap.smulRight_apply,B,A]
    change _ = -(B x*p.2 x)+(Real.exp σ*(A x*(expMap D u x*p.2 x))+
      p.1*Real.exp σ*(A x*expMap D u x))
    dsimp [A,B]
    ring

end PDELibNextR39.DetunedSourceCalculus
