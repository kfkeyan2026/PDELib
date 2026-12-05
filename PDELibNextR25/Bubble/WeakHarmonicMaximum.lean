import PDELibNextR25.Bubble.WeakHarmonicMollifier

/-!
# Genuine zero-Dirichlet uniqueness for continuous weak harmonic fields

Original private PDELib R25 proof by OpenAI Codex /weak_identification_r25.
Positive superlevel sets have compact closure strictly inside the physical
open set. The proved interior weak maximum principle applies there. No
classical derivatives, harmonic regularity or assumed uniqueness enter.
Inherited Mathlib, DifferentialGeometry and PDELib authorship is retained.
Personal research use only; not an assertion of a projected Jacobi inverse.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology
namespace PDELibNextR25.WeakHarmonicMollifier

/-- Sign change preserves the actual compact-test weak harmonic equation. -/
theorem weak_neg {Ω : Set ℂ} {u : ℂ → ℝ} (hw : WeakOn Ω u) :
    WeakOn Ω (-u) := by
  intro φ hφ hc hs
  have H := hw φ hφ hc hs
  simpa only [Pi.neg_apply,neg_mul,integral_neg,zero_mul,integral_zero,neg_zero]
    using congrArg Neg.neg H

/-- The true weak maximum principle, proved by compact positive superlevel sets.
Global continuity is used only for an ambient representative; no derivatives
of the weak candidate are needed. -/
theorem nonpos_of_nonpos_off {Ω : Set ℂ} {u : ℂ → ℝ}
    (ho : IsOpen Ω) (hu : Continuous u) (hc : HasCompactSupport u)
    (hw : WeakOn Ω u) (hb : ∀x∉Ω,u x≤0) : ∀x,u x≤0 := by
  intro x
  by_contra h
  have hp : 0<u x := lt_of_not_ge h
  let a := u x/2
  have ha : 0<a := by dsimp [a]; positivity
  let s : Set ℂ := {z | a<u z}
  have hs : s ⊆ Function.support u := by
    intro z hz
    exact ne_of_gt (ha.trans hz)
  have hK : IsCompact (closure s) :=
    hc.of_isClosed_subset isClosed_closure (closure_mono hs)
  have hle : closure s ⊆ {z | a≤u z} :=
    closure_lt_subset_le continuous_const hu
  have hKΩ : closure s ⊆ Ω := by
    intro z hz
    by_contra hno
    have H := hb z hno
    have H' : a≤u z := hle hz
    linarith
  have hfront : ∀z∈frontier s,u z≤a := by
    intro z hz
    have H : a=u z := frontier_lt_subset_eq continuous_const hu hz
    exact H.ge
  have hx : x∈closure s := subset_closure (show x∈s by dsimp [s,a]; linarith)
  have H := interior_maximum ho hK hKΩ hu hc hw hfront x hx
  dsimp [a] at H
  linarith

/-- A genuine compact continuous zero extension with zero weak Laplacian in
its physical open set vanishes everywhere. -/
theorem eq_zero_of_zero_off {Ω : Set ℂ} {u : ℂ → ℝ}
    (ho : IsOpen Ω) (hu : Continuous u) (hc : HasCompactSupport u)
    (hw : WeakOn Ω u) (hb : ∀x∉Ω,u x=0) : u=0 := by
  have H := nonpos_of_nonpos_off ho hu hc hw (fun x hx => (hb x hx).le)
  have N := nonpos_of_nonpos_off ho hu.neg hc.neg (weak_neg hw)
    (fun x hx => by simp only [Pi.neg_apply,hb x hx,neg_zero,le_refl])
  funext x
  have hn := N x
  change -u x≤0 at hn
  exact le_antisymm (H x) (neg_nonpos.mp hn)

end PDELibNextR25.WeakHarmonicMollifier
