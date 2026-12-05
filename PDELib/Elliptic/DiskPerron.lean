module

public import PDELib.Elliptic.DiskDirichlet
public import PDELib.Elliptic.MaximumPrinciple

/-! # Harmonic comparison and the Perron envelope on the disk

Competitors are upper semicontinuous on the closed disk and satisfy harmonic
comparison on every closed subdisk in the open disk. A compact-level-set
argument transfers boundary bounds to the whole disk. Classical functions with
nonnegative Laplacian enter the class by the maximum principle. 
以圆盘的调和比较类界定 Perron 上包络，并与给定边值的 Poisson 解比较。
-/

@[expose] public noncomputable section
open Metric Set InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.DiskPerron

local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- A real-valued lower Perron competitor with upper boundary trace. -/
structure Subsolution (g u : ℂ → ℝ) : Prop where
  upper : UpperSemicontinuousOn u K
  boundary : ∀ z ∈ S, u z ≤ g z
  compare : ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ D →
    ∀ h : ℂ → ℝ, HarmonicContOnCl h (ball c r) →
      (∀ z ∈ sphere c r, u z ≤ h z) → ∀ z ∈ closedBall c r, u z ≤ h z

/-- Classical subsolutions satisfy comparison with every harmonic majorant. -/
theorem of_laplacian_nonneg {g u : ℂ → ℝ} (hus : UpperSemicontinuousOn u K)
    (hd : ∀ z ∈ D, ContDiffAt ℝ 2 u z) (hΔ : ∀ z ∈ D, 0 ≤ Laplacian.laplacian u z)
    (hb : ∀ z ∈ S, u z ≤ g z) : Subsolution g u := by
  refine ⟨hus, hb, fun c r hr hball h hh htrace z hz => ?_⟩
  have hcl := closure_ball c hr.ne'
  have hhcont : ContinuousOn h (closedBall c r) := hcl ▸ hh.continuousOn
  have hcmp := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
    (s := ball c r) (f := u-h) (C := 0) (hcl ▸ isCompact_closedBall c r)
    (by rw [hcl]; exact (hus.mono (hball.trans ball_subset_closedBall)).add hhcont.neg.upperSemicontinuousOn)
    (fun x hx => by
      rw [isOpen_ball.interior_eq] at hx
      exact (hd x (hball (ball_subset_closedBall hx))).sub (hh.1 x hx).1)
    (fun x hx => by
      rw [isOpen_ball.interior_eq] at hx
      have hD := hball (ball_subset_closedBall hx)
      rw [(hd x hD).laplacian_sub (hh.1 x hx).1, (hh.1 x hx).2.self_of_nhds, Pi.zero_apply, sub_zero]
      exact hΔ x hD)
    (fun x hx => sub_nonpos.mpr (htrace x (by simpa [frontier_ball c hr.ne'] using hx)))
  exact sub_nonpos.mp (hcmp z (by rwa [hcl]))

/-- Every real-valued Perron competitor is bounded above on the entire closed
disk by a harmonic extension of its boundary majorant. -/
theorem Subsolution.le_harmonic {g u h : ℂ → ℝ} (hu : Subsolution g u)
    (hh : HarmonicContOnCl h D) (hb : ∀ z ∈ S, g z ≤ h z) :
    ∀ z ∈ K, u z ≤ h z := by
  intro z hz
  by_contra! hn
  let ε := (u z - h z)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hn)
  have hhc : ContinuousOn h K := by simpa only [closure_ball _ one_ne_zero] using hh.continuousOn
  have hupper : UpperSemicontinuousOn (fun x => u x - h x) K :=
    hu.upper.add hhc.neg.upperSemicontinuousOn
  let L := K ∩ (fun x => u x - h x) ⁻¹' Ici ε
  have hzL : z ∈ L := ⟨hz, show ε ≤ u z - h z by dsimp [ε]; linarith⟩
  have hL : IsCompact L := by
    obtain ⟨v, hv, heq⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp hupper ε
    change IsCompact (K ∩ (fun x => u x - h x) ⁻¹' Ici ε)
    rw [heq]
    exact (isCompact_closedBall (0 : ℂ) 1).inter_right hv
  have hinner (x : ℂ) (hx : x ∈ L) : ‖x‖ < 1 := by
    have hn' := mem_closedBall_zero_iff.mp hx.1
    by_contra! hnot
    have hs : x ∈ S := by simpa [mem_sphere] using hn'.antisymm hnot
    have hp : ε ≤ u x - h x := hx.2
    linarith [(hu.boundary x hs).trans (hb x hs)]
  obtain ⟨w, hw, hmax⟩ := hL.exists_isMaxOn ⟨z, hzL⟩ continuous_norm.continuousOn
  let r := (‖w‖ + 1)/2
  have hwr : ‖w‖ < r := by dsimp [r]; linarith [hinner w hw]
  have hr1 : r < 1 := by dsimp [r]; linarith [hinner w hw]
  have hr : 0 < r := (norm_nonneg w).trans_lt hwr
  have hsub : closedBall (0 : ℂ) r ⊆ D := fun x hx =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hr1)
  have hcomp := hu.compare 0 r hr hsub (h + fun _ => ε) ((hh.mono (ball_subset_ball hr1.le)).add_const ε)
    (fun x hs => by
      have hxr : ‖x‖ = r := by simpa using mem_sphere.mp hs
      by_contra! hgt
      have hxL : x ∈ L := ⟨ball_subset_closedBall (hsub (sphere_subset_closedBall hs)),
        show ε ≤ u x - h x by change h x + ε < u x at hgt; linarith⟩
      exact hwr.not_ge (hxr ▸ hmax hxL))
    z (mem_closedBall_zero_iff.mpr ((hmax hzL).trans hwr.le))
  change u z ≤ h z + ε at hcomp
  dsimp [ε] at hcomp
  linarith

/-- At every point in the closed disk the supremum over the entire comparison
class equals the classical Poisson solution for continuous circle data. -/
theorem envelope_eq_solution {g : ℂ → ℝ} (hg : ContinuousOn g S) {z : ℂ} (hz : z ∈ K) :
    sSup {a : ℝ | ∃ u : ℂ → ℝ, Subsolution g u ∧ u z = a} = DiskDirichlet.solution g z := by
  let h := DiskDirichlet.solution g
  have hh := DiskDirichlet.classical_solution hg
  have hsub : Subsolution g h := of_laplacian_nonneg
    (by simpa [h, closure_ball _ one_ne_zero] using hh.continuousOn.upperSemicontinuousOn)
    (fun x hx => (hh.1 x hx).1) (fun x hx => (hh.1 x hx).2.self_of_nhds.ge)
    (fun x hx => (DiskDirichlet.solution_boundary _ hx).le)
  have hmember : h z ∈ {a : ℝ | ∃ u : ℂ → ℝ, Subsolution g u ∧ u z = a} := ⟨h,hsub,rfl⟩
  have hupper : h z ∈ upperBounds {a : ℝ | ∃ u : ℂ → ℝ, Subsolution g u ∧ u z = a} := by
    rintro a ⟨u,hu,rfl⟩
    exact hu.le_harmonic hh (fun _ hx => (DiskDirichlet.solution_boundary _ hx).ge) z hz
  exact le_antisymm (csSup_le ⟨_,hmember⟩ hupper) (le_csSup ⟨_,hupper⟩ hmember)

end PDELib.Elliptic.DiskPerron
