import PDELibNextR21.Bubble.WeakEquationAlgebra
import PDELibNextR21.Bubble.WeakFourierLocal
import PDELibNextR21.Bubble.WeakODERegularity
import PDELibNextR20.Bubble.LocalDiskCompleteness
import PDELibNextR20.Bubble.ModalInterior

/-!
# Actual continuous weak Dirichlet kernel on a round disk

Original private PDELib R21 proofs, 2026. Author: annular_test_r21 implementation
agent. Actual Cartesian weak equations yield continuous Fourier coefficients'
weak ODEs; the proved one-dimensional weak regularity yields their actual
derivatives. Interior modal uniqueness and genuine Fourier completeness then
recover the physical field. No physical C² regularity, Fourier equation,
representation, inverse, or a priori norm bound is an input.
Inherited PDELib/Mathlib authorship and personal research use are retained.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR21.WeakDiskUniqueness
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierBounds
open PDELibNextR20.ContinuousDiskExtension
open PDELibNextR21.WeakFourierEquation
open PDELibNextR21.WeakODEConvolution
open PDELibBubble.Jacobi (p)

/-- The actual weak equation forces all actual Fourier modes to vanish.
Global continuity here is only an auxiliary representative; no global PDE is used. -/
theorem coefficients_zero_global {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (cu : Continuous u)
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hw : WeakEquation δ ξ T u (fun _ => 0)) :
    ∀b n t, t≤T → coefficient δ ξ u b n t=0 := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall ξ (δ*Real.exp T)).exists_bound_of_continuousOn
    cu.continuousOn
  have hb : ∀x∈closedBall ξ (δ*Real.exp T), |u x|≤M :=
    fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx
  intro b n t ht
  have C := coefficient_continuous hδ ξ cu b n
  have cp : Continuous p := by
    unfold p
    exact continuous_const.sub (PDELibBubble.Jacobi.cz.pow 2)
  have CF : Continuous (fun s => ((n:ℝ)^2-2*p s)*coefficient δ ξ u b n s) :=
    (continuous_const.sub (continuous_const.mul cp)).mul C
  have W : WeakSecondOn (coefficient δ ξ u b n)
      (fun s => ((n:ℝ)^2-2*p s)*coefficient δ ξ u b n s) T := by
    intro η hη hc hs
    simpa [PDELibNextR8.FourierSource.angularSource] using
      WeakFourierEquation.second hδ ξ cu continuous_const hw hη hc hs b n
  have D (s : ℝ) (hs : s<T) := WeakODERegularity.hasDerivAt C CF W hs
  have DD (s : ℝ) (hs : s<T) := WeakODERegularity.hasSecondDerivAt C CF W hs
  have B (s : ℝ) (hs : s≤T) := coefficient_bound hδ ξ hb b n hs
  have Z := coefficient_trace hδ ξ htrace b n
  by_cases hn0 : n=0
  · subst n
    apply PDELibNextR20.ModalInterior.scale_zero
      (PDELibNextR12.ScaleSource.z_pos hT).ne' C.continuousOn D ?_ B Z t ht
    intro s hs
    convert DD s hs using 1
    norm_num
  by_cases hn1 : n=1
  · subst n
    apply PDELibNextR20.ModalInterior.translation_zero C.continuousOn D ?_ B Z t ht
    intro s hs
    simpa only [Nat.cast_one,one_pow] using DD s hs
  have hnR : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact PDELibNextR20.ModalInterior.high_zero hnR C.continuousOn D DD B Z t ht

/-- Only original closed-disk continuity is needed for vanishing of every mode.
The ambient continuous representative and its local weak identity are proved. -/
theorem coefficients_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hw : WeakEquation δ ξ T u (fun _ => 0)) :
    ∀b n t, t≤T → coefficient δ ξ u b n t=0 := by
  let v := extension ξ (δ*Real.exp T) u cu
  have H : WeakEquation δ ξ T v (fun _ => 0) :=
    WeakFourierLocal.weak_congr
      (fun _ hx => extension_agrees ξ (δ*Real.exp T) u cu hx)
      (fun _ _ => rfl) hw
  have Z : ∀x∈sphere ξ (δ*Real.exp T), v x=0 := by
    intro x hx
    rw [show v x=u x from extension_agrees ξ (δ*Real.exp T) u cu
      (sphere_subset_closedBall hx)]
    exact htrace x hx
  have K := coefficients_zero_global hδ hT ξ v.continuous Z H
  intro b n t ht
  rw [←coefficient_agrees hδ ξ u cu b n ht]
  exact K b n t ht

/-- The actual homogeneous Cartesian weak equation and original zero boundary
trace have only the zero continuous solution in the whole closed disk. -/
theorem zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hw : WeakEquation δ ξ T u (fun _ => 0)) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=0 :=
  PDELibNextR20.LocalDiskUniqueness.zero_of_coefficients hδ ξ cu
    (coefficients_zero hδ hT ξ cu htrace hw)

/-- Two original continuous weak solutions with the same source and boundary
trace coincide; physical derivatives and off-disk measurability are unnecessary. -/
theorem same_source {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u v F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=v x)
    (hu : WeakEquation δ ξ T u F) (hv : WeakEquation δ ξ T v F) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=v x := by
  have H := zero hδ hT ξ (cu.sub cv)
    (fun x hx => sub_eq_zero.mpr (htrace x hx))
    (WeakEquationAlgebra.sub_same_source hδ ξ cu cv hu hv)
  intro x hx
  exact sub_eq_zero.mp (H x hx)

end PDELibNextR21.WeakDiskUniqueness
