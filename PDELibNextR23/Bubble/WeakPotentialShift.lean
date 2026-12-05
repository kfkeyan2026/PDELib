import PDELibNextR22.Bubble.SmoothWeakEquation

/-!
# Actual weak potential changes on an arbitrary open planar set

Original private PDELib R23 proof by OpenAI Codex /root. The operator change
is obtained by actual locally integrable compact-test pairings. No candidate
representation, differentiability, inverse, or integrability premise is hidden
in the weak equation. Existing Mathlib, DifferentialGeometry and PDELib
attributions are retained. Personal research use only.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR23.WeakPotentialShift
open PDELibNextR22.SmoothWeakEquation

/-- The actual load change under a change of continuous potential. -/
theorem load_pairing {Ω : Set ℂ} (ho : IsOpen Ω) {u V P F φ : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hP : ContinuousOn P Ω)
    (hF : ContinuousOn F Ω) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) :
    (∫x : ℂ,(F x+(V x-P x)*u x)*φ x)=
      (∫x : ℂ,F x*φ x)+(∫x : ℂ,(u x*V x)*φ x)-(∫x : ℂ,(u x*P x)*φ x) := by
  have iF := pairing_integrable ho hF hφ hc hs
  have iV : Integrable (fun x : ℂ => (u x*V x)*φ x) :=
    pairing_integrable ho (hu.mul hV) hφ hc hs
  have iP : Integrable (fun x : ℂ => (u x*P x)*φ x) :=
    pairing_integrable ho (hu.mul hP) hφ hc hs
  have e : (fun x : ℂ => (F x+(V x-P x)*u x)*φ x)=
      fun x => (F x*φ x+(u x*V x)*φ x)-(u x*P x)*φ x := by funext x;ring
  rw [e]
  calc
    _ = (∫x : ℂ,F x*φ x+(u x*V x)*φ x)-(∫x : ℂ,(u x*P x)*φ x) :=
      integral_sub (iF.add iV) iP
    _ = _ := by rw [integral_add iF iV]

/-- Changing the actual potential is equivalent to adding its actual defect
multiplied by the candidate to the load; only local continuity is needed. -/
theorem c2_iff {Ω : Set ℂ} (ho : IsOpen Ω) {u V P F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hP : ContinuousOn P Ω)
    (hF : ContinuousOn F Ω) :
    C2WeakOn Ω u P F ↔ C2WeakOn Ω u V (fun x => F x+(V x-P x)*u x) := by
  constructor <;> intro h φ hφ hc hs
  all_goals
    have eV := adjoint_pairing_eq ho hu hV hφ hc hs
    have eP := adjoint_pairing_eq ho hu hP hφ hc hs
    have eF := load_pairing ho hu hV hP hF hφ.continuous hc hs
    have H := h φ hφ hc hs
    linarith

/-- The same proved potential-change identity in the conventional smooth-test
formulation, via the actual R22 test-density bridge. -/
theorem smooth_iff {Ω : Set ℂ} (ho : IsOpen Ω) {u V P F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hP : ContinuousOn P Ω)
    (hF : ContinuousOn F Ω) :
    SmoothWeakOn Ω u P F ↔ SmoothWeakOn Ω u V (fun x => F x+(V x-P x)*u x) := by
  have hG : ContinuousOn (fun x => F x+(V x-P x)*u x) Ω :=
    hF.add ((hV.sub hP).mul hu)
  exact (smooth_iff_c2 ho hu hP hF).trans
    ((c2_iff ho hu hV hP hF).trans (smooth_iff_c2 ho hu hV hG).symm)

end PDELibNextR23.WeakPotentialShift
