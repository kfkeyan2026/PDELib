import PDELibNextR19.Bubble.ClassicalFourierCompleteness
import PDELibNextR19.Bubble.ClassicalDiskGeometry

/-!
# Linear Fourier algebra and faithful reconstruction on the entire plane

Original private PDELib R33 proofs by OpenAI Codex (contributor whole_plane_r33), 2026.
All coefficients are the actual normalized angular integrals. Integrability is
proved from continuity, and equality on the entire plane follows from the
accepted Hilbert Fourier completeness on each actual circle and continuity at
the center. No pointwise Fourier-series convergence is assumed. Inherited
PDELib and Mathlib authors are acknowledged. Personal research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR33.WholePlaneReconstruction
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR13.PolarDifferential

/-- Genuine angular integrability for a continuous physical field. -/
theorem angular_integrable (δ : ℝ) (ξ : ℂ) {u : ℂ → ℝ} (hu : Continuous u)
    (b : Bool) (n : ℕ) (t : ℝ) :
    IntervalIntegrable (fun θ => u (point δ ξ t θ)*trig b n θ) volume 0 (2*Real.pi) := by
  have C : Continuous (fun θ : ℝ => point δ ξ t θ) :=
    continuous_iff_continuousAt.mpr (fun θ => (angular_point δ ξ t θ).continuousAt)
  exact ((hu.comp C).mul (trig_contDiff b n (m:=0)).continuous).intervalIntegrable _ _

theorem coefficient_sub (δ : ℝ) (ξ : ℂ) {u v : ℂ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (b : Bool) (n : ℕ) (t : ℝ) :
    coefficient δ ξ (fun x => u x-v x) b n t=
      coefficient δ ξ u b n t-coefficient δ ξ v b n t := by
  unfold coefficient PDELibNextR19.ClassicalFourierCalculus.average pullback
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (angular_integrable δ ξ hu b n t)
    (angular_integrable δ ξ hv b n t)]
  ring

theorem coefficient_const_mul (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ)
    (a : ℝ) (b : Bool) (n : ℕ) (t : ℝ) :
    coefficient δ ξ (fun x => a*u x) b n t=a*coefficient δ ξ u b n t := by
  unfold coefficient PDELibNextR19.ClassicalFourierCalculus.average pullback
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The actual angular integral commutes with a finite physical linear combination. -/
theorem coefficient_sum {ι : Type*} [Fintype ι] (δ : ℝ) (ξ : ℂ)
    (a : ι → ℝ) (v : ι → ℂ → ℝ) (hv : ∀ i, Continuous (v i))
    (b : Bool) (n : ℕ) (t : ℝ) :
    coefficient δ ξ (fun x => ∑ i,a i*v i x) b n t=
      ∑ i,a i*coefficient δ ξ (v i) b n t := by
  unfold coefficient PDELibNextR19.ClassicalFourierCalculus.average pullback
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (angular_integrable δ ξ (hv i) b n t).const_mul (a i))]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Vanishing of every actual Fourier coefficient gives pointwise vanishing
on the complete plane, including the center. -/
theorem zero {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ} (hu : Continuous u)
    (hc : ∀ b n t, coefficient δ ξ u b n t=0) : ∀ x, u x=0 := by
  have C (t θ : ℝ) : u (PDELibNextR8.FourierSource.circlePoint δ ξ t θ)=0 := by
    simpa only [point_eq_circlePoint] using
      PDELibNextR19.ClassicalFourierCompleteness.circle_zero hδ ξ hu t
        (fun b n => hc b n t) θ
  have E : u ξ=0 := by
    apply tendsto_nhds_unique
      (hu.continuousAt.tendsto.comp (PDELibNextR19.ClassicalDiskGeometry.circle_inward δ ξ))
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (C t 0).symm))
  intro x
  by_cases hx : x=ξ
  · simpa only [hx] using E
  have hp : 0<‖x-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let T := Real.log (‖x-ξ‖/δ)
  have R : δ*Real.exp T=‖x-ξ‖ := by
    dsimp [T]
    rw [Real.exp_log (div_pos hp hδ)]
    field_simp
  have H : x∈Metric.closedBall ξ (δ*Real.exp T) := by
    rw [R,Metric.mem_closedBall,dist_eq_norm]
  obtain ⟨t,_,θ,heq⟩ := PDELibNextR19.ClassicalDiskGeometry.circle_representation hδ ξ H hx
  rw [←heq]
  exact C t θ

/-- Equality of all actual coefficients faithfully identifies continuous
physical fields on the whole plane. -/
theorem ext {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u v : ℂ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hc : ∀ b n t, coefficient δ ξ u b n t=coefficient δ ξ v b n t) : u=v := by
  funext x
  apply sub_eq_zero.mp
  exact zero hδ ξ (hu.sub hv) (fun b n t => by
    change coefficient δ ξ (fun x => u x-v x) b n t=0
    rw [coefficient_sub δ ξ hu hv,hc,sub_self]) x

end PDELibNextR33.WholePlaneReconstruction
