import PDELibNextR47.Bubble.MomentKernelDual
import PDELibNextR47.Bubble.MomentKernelAE
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurable actual derivatives and the original L¹ kernel map

Original private PDELib R48 proofs by OpenAI Codex /root. The globally positive
scale retraction is used only to prove measurability: it agrees on an actual
neighbourhood of every positive base parameter with the original annular
weight. The derivative and L¹ kernel below are those of the unchanged weight.
No derivative of a continuous test field and no Bochner integral of evaluation
operators are introduced. All inherited authors and notices are retained.
Personal research only; no publication, push or external transmission.
-/
noncomputable section
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PDELibNextR48.KernelDerivativeData
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubbleMomentModes (weight weight_continuous weight_compact)
open PDELibNextR28.BubbleMomentParameters (PositiveParameter)
open PDELibNextR47.MomentKernelDual (Kernel momentKernel ofIntegrable)

abbrev Parameter := ℝ × ℂ

/-- A global positive-scale representation, locally identical to the original. -/
def safeWeight (a : ℝ) (i : Fin 3) (p : Parameter) (x : ℂ) : ℝ :=
  weight (max a p.1) p.2 i x

theorem safeWeight_joint_continuous {a : ℝ} (ha : 0<a) (i : Fin 3) :
    Continuous (fun q : Parameter × ℂ => safeWeight a i q.1 q.2) := by
  let f : Parameter × ℂ → PositiveParameter × ℂ := fun q =>
    (⟨(max a q.1.1,q.1.2),ha.trans_le (le_max_left _ _)⟩,q.2)
  have hf : Continuous f := by
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact (continuous_const.max continuous_fst.fst).prodMk continuous_fst.snd
  exact Continuous.comp (f := f)
    (PDELibNextR28.BubbleMomentParameters.weight_joint_continuous i) hf

theorem safeWeight_eventuallyEq {a : ℝ} (i : Fin 3) {p : Parameter}
    (ha : a<p.1) (x : ℂ) :
    (fun q => safeWeight a i q x) =ᶠ[𝓝 p] (fun q => weight q.1 q.2 i x) := by
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ha]
    with q hq
  simp only [safeWeight,max_eq_right hq.le]

/-- The actual parameter derivative, zero by the usual fderiv convention at a kink. -/
def weightDerivative (i : Fin 3) (p : Parameter) (x : ℂ) : Parameter →L[ℝ] ℝ :=
  fderiv ℝ (fun q : Parameter => weight q.1 q.2 i x) p

private theorem derivative_slice_stronglyMeasurable (f : ℂ → Parameter → ℝ)
    (hf : Continuous (Function.uncurry f)) (p : Parameter) :
    StronglyMeasurable (fun x : ℂ => fderiv ℝ (f x) p) := by
  have hm : Measurable (fun z : ℂ × Parameter => fderiv ℝ (f z.1) z.2) :=
    measurable_fderiv_with_param ℝ (f := f) hf
  have hg : Measurable (fun x : ℂ => (x,p)) := measurable_id.prodMk measurable_const
  have hh : Measurable (fun x : ℂ => fderiv ℝ (f x) p) :=
    Measurable.comp (f := fun x : ℂ => (x,p))
      (g := fun z : ℂ × Parameter => fderiv ℝ (f z.1) z.2) hm hg
  exact hh.stronglyMeasurable

/-- Genuine spatial measurability of the original parameter derivative. -/
theorem weightDerivative_stronglyMeasurable (i : Fin 3) {p : Parameter}
    (hp : 0<p.1) : StronglyMeasurable (weightDerivative i p) := by
  let a : ℝ := p.1/2
  have ha : 0<a := by dsimp [a]; linarith
  have hap : a<p.1 := by dsimp [a]; linarith
  have hc : Continuous (Function.uncurry (fun x : ℂ => fun q : Parameter =>
      safeWeight a i q x)) := by
    change Continuous ((fun q : Parameter × ℂ => safeWeight a i q.1 q.2) ∘ Prod.swap)
    exact Continuous.comp (f := Prod.swap)
      (g := fun q : Parameter × ℂ => safeWeight a i q.1 q.2)
      (safeWeight_joint_continuous ha i) continuous_swap
  have hsm := derivative_slice_stronglyMeasurable (fun x q => safeWeight a i q x) hc p
  have he : (fun x : ℂ => fderiv ℝ (fun q : Parameter => safeWeight a i q x) p) =
      weightDerivative i p := by
    funext x
    exact Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (f₁ := fun q : Parameter => safeWeight a i q x)
      (f := fun q : Parameter => weight q.1 q.2 i x)
      (x := p) (safeWeight_eventuallyEq i hap x)
  exact he ▸ hsm

theorem weight_ae_hasFDerivAt (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    ∀ᵐ x : ℂ, HasFDerivAt (fun q : Parameter => weight q.1 q.2 i x)
      (weightDerivative i p x) p := by
  exact (PDELibNextR47.MomentKernelAE.weight_ae_differentiableAt hp p.2 i).mono
    (fun _ hx => hx.hasFDerivAt)

/-- Ambient extension used only at positive scales; there it is the exact old L¹ class. -/
def kernel (D : Domain) (i : Fin 3) (p : Parameter) : Kernel D :=
  if hp : 0<p.1 then momentKernel D hp p.2 i else 0

theorem kernel_eq (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    kernel D i p = momentKernel D hp p.2 i := by
  simp only [kernel,dite_eq_left hp]

/-- The L¹ representative is the original weight under the actual restricted area measure. -/
theorem kernel_ae_eq (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    (fun x => kernel D i p x) =ᵐ[volume.restrict (closure D.region)]
      (fun x => weight p.1 p.2 i x) := by
  rw [kernel_eq D i hp]
  exact ((weight_continuous hp p.2 i).integrable_of_hasCompactSupport
    (weight_compact hp p.2 i)).integrableOn.coeFn_toL1

end PDELibNextR48.KernelDerivativeData
