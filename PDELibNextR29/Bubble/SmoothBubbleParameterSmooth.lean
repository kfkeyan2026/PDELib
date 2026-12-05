import PDELibNextR29.Bubble.SmoothBubbleParameters
import PDELibNextR29.Bubble.SmoothBubbleSourcePoisson

/-!
# Actual joint smoothness at positive bubble scales

Original private PDELib R29 proofs by OpenAI Codex (contributor smooth_parameters_r29).
The globally written families below equal the actual compact basis and actual
negative-Laplacian source whenever the scale is positive. Their joint C∞
regularity in scale, centre and space follows from the proved fixed profile
identities and genuine spatial regularity. No parameter regularity is supplied
as an assumption. This is joint smoothness of real-valued functions; it does
not by itself assert C1 regularity in a Banach operator norm.
Preserve inherited PDELib, Mathlib and DifferentialGeometry credits/notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
open scoped ContDiff
namespace PDELibNextR29.SmoothBubbleParameterSmooth
open SmoothBubbleBasis SmoothBubbleParameters

/-- An ambient formula agreeing with the actual basis at positive scales. -/
def basisFamily (i : Fin 3) (q : (ℝ × ℂ) × ℂ) : ℝ :=
  basis (by norm_num : (0:ℝ)<1) 0 i (q.1.1⁻¹ • (q.2-q.1.2))

/-- An ambient formula agreeing with the actual PDE source at positive scales. -/
def sourceFamily (i : Fin 3) (q : (ℝ × ℂ) × ℂ) : ℝ :=
  q.1.1⁻¹^2 * (-Laplacian.laplacian
    (basis (by norm_num : (0:ℝ)<1) 0 i) (q.1.1⁻¹ • (q.2-q.1.2)))

theorem basisFamily_eq {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    basisFamily i ((δ,ξ),z)=basis hδ ξ i z :=
  (basis_scaling hδ ξ z i).symm

theorem sourceFamily_eq {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    sourceFamily i ((δ,ξ),z)=-Laplacian.laplacian (basis hδ ξ i) z :=
  (source_scaling hδ ξ z i).symm

theorem rescaledPoint_contDiffAt (q : (ℝ × ℂ) × ℂ) (hq : q.1.1≠0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℂ => q.1.1⁻¹ • (q.2-q.1.2)) q := by
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℂ => q.1.1) q := by fun_prop
  exact (hd.inv hq).smul (by fun_prop)

/-- Smoothness jointly in scale, both centre coordinates and both space coordinates. -/
theorem basisFamily_contDiffAt (i : Fin 3) (q : (ℝ × ℂ) × ℂ) (hq : q.1.1≠0) :
    ContDiffAt ℝ ∞ (basisFamily i) q :=
  (basis_smooth (by norm_num : (0:ℝ)<1) 0 i ⊤).contDiffAt.comp q
    (rescaledPoint_contDiffAt q hq)

/-- The actual differentiated source has joint C∞ regularity as well. -/
theorem sourceFamily_contDiffAt (i : Fin 3) (q : (ℝ × ℂ) × ℂ) (hq : q.1.1≠0) :
    ContDiffAt ℝ ∞ (sourceFamily i) q := by
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℂ => q.1.1) q := by fun_prop
  exact ((hd.inv hq).pow 2).mul
    ((SmoothBubbleSourcePoisson.laplacian_smooth
      (basis_smooth (by norm_num : (0:ℝ)<1) 0 i ⊤)).neg.contDiffAt.comp q
        (rescaledPoint_contDiffAt q hq))

theorem basisFamily_contDiffOn (i : Fin 3) :
    ContDiffOn ℝ ∞ (basisFamily i) {q : (ℝ × ℂ) × ℂ | 0<q.1.1} := by
  intro q hq
  exact (basisFamily_contDiffAt i q hq.ne').contDiffWithinAt

theorem sourceFamily_contDiffOn (i : Fin 3) :
    ContDiffOn ℝ ∞ (sourceFamily i) {q : (ℝ × ℂ) × ℂ | 0<q.1.1} := by
  intro q hq
  exact (sourceFamily_contDiffAt i q hq.ne').contDiffWithinAt

end PDELibNextR29.SmoothBubbleParameterSmooth
