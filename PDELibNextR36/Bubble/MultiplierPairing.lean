import PDELibNextR22.Bubble.SmoothWeakEquation
import PDELibNextR29.Bubble.SmoothBubbleSource

/-!
# Actual weak testing identities for finite augmented Jacobi sources

Original private PDELib R36 proofs by OpenAI Codex /root, 2026.
The sign is the physical convention -Δu-Vu=f+ΣcⱼQⱼ. This module derives
multiplier pairings from real compact C² tests and proves all integrability;
no target mixed identity, multiplier bound or right inverse is assumed.
Inherited PDELib, Mathlib and DifferentialGeometry authors/licenses retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR36.MultiplierPairing
open PDELibNextR22.SmoothWeakEquation

/-- The actual negative Jacobi operator applied to the test. -/
def defect (V φ : ℂ → ℝ) (x : ℂ) : ℝ :=
  -Laplacian.laplacian φ x-V x*φ x

/-- Finite multiplier identity obtained by testing the actual augmented PDE. -/
theorem identity {Ω : Set ℂ} {u V f φ : ℂ → ℝ} {Q : Fin 3 → ℂ → ℝ}
    (c : Fin 3 → ℝ) (hu : Continuous u) (hV : Continuous V)
    (hf : Continuous f) (hQ : ∀j,Continuous (Q j))
    (hw : C2WeakOn Ω u V (fun x => -(f x+∑j,c j*Q j x)))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆Ω) :
    (∑j,c j*(∫x,Q j x*φ x))=(∫x,u x*defect V φ x)-(∫x,f x*φ x) := by
  have hd : Continuous (Laplacian.laplacian φ) :=
    PDELibNextR14.PhysicalWeakGeometry.laplacian_continuous hφ
  have hdc : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have iD : Integrable (fun x=>u x*Laplacian.laplacian φ x) :=
    (hu.mul hd).integrable_of_hasCompactSupport hdc.mul_left
  have iV : Integrable (fun x=>(u x*V x)*φ x) :=
    ((hu.mul hV).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have iF : Integrable (fun x=>f x*φ x) :=
    (hf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have iQ (j : Fin 3) : Integrable (fun x=>c j*(Q j x*φ x)) :=
    ((hQ j).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left |>.const_mul _
  have iS : Integrable (fun x=>∑j,c j*(Q j x*φ x)) :=
    integrable_finsetSum _ (fun j _=>iQ j)
  have hsum : (∫x,∑j,c j*(Q j x*φ x))=∑j,c j*(∫x,Q j x*φ x) := by
    rw [integral_finsetSum _ (fun j _=>iQ j)]
    simp only [integral_const_mul]
  have H := hw φ hφ hc hs
  have hleft : (∫x,u x*PDELibNextR15.WeakRemovableBasic.adjoint V φ x)=
      -(∫x,u x*defect V φ x) := by
    rw [adjoint_pairing_eq isOpen_univ hu.continuousOn hV.continuousOn
      hφ hc (subset_univ _)]
    have he : (fun x=>u x*defect V φ x)=
        (fun x=>-(u x*Laplacian.laplacian φ x+(u x*V x)*φ x)) := by
      funext x
      dsimp [defect]
      ring
    rw [he,integral_neg,integral_add iD iV,neg_neg]
  have hright : (∫x,-(f x+∑j,c j*Q j x)*φ x)=
      -((∫x,f x*φ x)+(∑j,c j*(∫x,Q j x*φ x))) := by
    have he : (fun x=>-(f x+∑j,c j*Q j x)*φ x)=
        (fun x=>-(f x*φ x+∑j,c j*(Q j x*φ x))) := by
      funext x
      simp only [add_mul,Finset.sum_mul,mul_assoc,neg_mul]
    rw [he,integral_neg,integral_add iF iS,hsum]
  rw [hleft,hright] at H
  linarith

end PDELibNextR36.MultiplierPairing
