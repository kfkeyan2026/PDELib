import PDELibNextR37.Bubble.ClosedNonlinearSource

/-!
# Actual load-detuned projected bubble coefficients

Original private PDELib R38 proofs by OpenAI Codex (contributor detuning_r38).
The detuning multiplies the real matching load by exp σ and leaves the actual
Perron background and original whole-bubble Jacobi operator unchanged. All
fields are on the original domain closure, with the original weighted norm.
Inherited PDELib, Mathlib and DifferentialGeometry authors/licenses retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR38.DetunedData
open PDELibNextR7.MovingProjection

/-- Actual positive physical load, with a real logarithmic detuning. -/
def load (D : Domain) (δ : ℝ) (ξ : ℂ) (σ : ℝ) : ℝ :=
  matchingLoad D (δ^2) ξ*Real.exp σ

theorem load_pos (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (σ : ℝ) :
    0<load D δ ξ σ :=
  mul_pos (matchingLoad_positive (sq_pos_of_pos hδ) D ξ) (Real.exp_pos σ)

@[simp] theorem load_zero (D : Domain) (δ : ℝ) (ξ : ℂ) :
    load D δ ξ 0=matchingLoad D (δ^2) ξ := by simp [load]

/-- The true detuned load times the exponential of the Perron projection. -/
def coefficientMap (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ) :
    C(closure D.region,ℝ) :=
  Real.exp σ • PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep

@[simp] theorem coefficientMap_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (x : closure D.region) :
    coefficientMap D hδ hd hsep σ x=load D δ ξ σ*Real.exp (projected D (δ^2) ξ x) := by
  simp only [coefficientMap,ContinuousMap.smul_apply,smul_eq_mul,
    PDELibNextR37.ClosedProjectedData.coefficientMap_apply,
    PDELibNextR23.ProjectedCoefficient.potential,load]
  ring

@[simp] theorem coefficientMap_zero (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    coefficientMap D hδ hd hsep 0=PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep := by
  simp [coefficientMap]

/-- Continuous coefficient difference; no boundary Laplacian is postulated. -/
def defectMap (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ) :
    C(closure D.region,ℝ) :=
  PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)-coefficientMap D hδ hd hsep σ

@[simp] theorem defectMap_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (x : closure D.region) :
    defectMap D hδ hd hsep σ x=
      PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) x-
        load D δ ξ σ*Real.exp (projected D (δ^2) ξ x) := by
  simp only [defectMap,ContinuousMap.sub_apply,coefficientMap_apply]

@[simp] theorem defectMap_zero (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    defectMap D hδ hd hsep 0=PDELibNextR37.ClosedProjectedData.defectMap D hδ hd hsep := by
  simp [defectMap,PDELibNextR37.ClosedProjectedData.defectMap]

theorem defectMap_decompose (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ) :
    defectMap D hδ hd hsep σ=PDELibNextR37.ClosedProjectedData.defectMap D hδ hd hsep+
      (1-Real.exp σ) • PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep := by
  ext x
  simp only [defectMap,coefficientMap,PDELibNextR37.ClosedProjectedData.defectMap,
    ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem coefficientMap_decompose (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ) :
    coefficientMap D hδ hd hsep σ=PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep+
      (Real.exp σ-1) • PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep := by
  ext x
  simp only [coefficientMap,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

/-- The physical correction source for the unchanged operator -Δ-B. -/
def source (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  PDELibNextR37.ClosedExponential.source D (defectMap D hδ hd hsep σ)
    (coefficientMap D hδ hd hsep σ) u

@[simp] theorem source_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (x : closure D.region) :
    source D hδ hd hsep σ u x=
      -defectMap D hδ hd hsep σ x-defectMap D hδ hd hsep σ x*u x+
        coefficientMap D hδ hd hsep σ x*(Real.exp (u x)-1-u x) := rfl

@[simp] theorem source_zero (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ) :
    source D hδ hd hsep σ 0= -defectMap D hδ hd hsep σ := by simp [source]

theorem source_balance (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (x : closure D.region) :
    PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) x+
      PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) x*u x+
      source D hδ hd hsep σ u x=
        load D δ ξ σ*Real.exp (projected D (δ^2) ξ x+u x) := by
  simp only [source_apply,defectMap_apply,coefficientMap_apply,Real.exp_add]
  ring

end PDELibNextR38.DetunedData
