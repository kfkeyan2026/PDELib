import PDELib.Elliptic.MaximumPrinciple
import Mathlib.Tactic

/-!
# Comparison of two components in a semilinear Dirichlet system

Original PDELib research contribution, prepared with OpenAI Codex. For private
research. The pointwise Laplacian and the maximum principle are the attributed
DifferentialGeometry and PDELib constructions imported above. The coupled
identities and comparison argument below are new to this extension.
-/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PDELibNextR59.Coupled.Synchronization

/-- A row with self weight `1-a` and cross weight `a`. -/
def row (g : ℝ → ℝ) (a s t : ℝ) : ℝ := (1-a)*g s + a*g t

@[simp] theorem row_diag (g : ℝ → ℝ) (a s : ℝ) : row g a s s = g s := by
  unfold row
  ring

/-- The two pointwise equations, allowing different cross weights and independent forcing. -/
def RowsOn (Ω : Set ℂ) (g : ℝ → ℝ) (a b ℓ : ℝ)
    (u v f h : ℂ → ℝ) : Prop :=
  (∀ x ∈ Ω, -Laplacian.laplacian u x = ℓ * row g a (u x) (v x) + f x) ∧
  (∀ x ∈ Ω, -Laplacian.laplacian v x = ℓ * row g b (v x) (u x) + h x)

/-- Subtracting the actual equations identifies the transverse reaction, including its sign. -/
theorem difference_equation {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ : ℝ}
    {u v f h : ℂ → ℝ} (H : RowsOn Ω g a b ℓ u v f h) {x : ℂ} (hx : x ∈ Ω)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Laplacian.laplacian (u-v) x =
      ℓ*(a+b-1)*(g (u x)-g (v x)) - (f x-h x) := by
  rw [hu.laplacian_sub hv]
  have h₁ := H.1 x hx
  have h₂ := H.2 x hx
  unfold row at h₁ h₂
  linear_combination h₂ - h₁

/-- An upper bound propagates from the boundary if the actual transverse
reaction dominates the difference of the two sources above that bound. -/
theorem difference_le {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ B : ℝ}
    {u v f h : ℂ → ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f h)
    (hdom : ∀ x ∈ Ω, B < u x-v x →
      f x-h x < ℓ*(a+b-1)*(g (u x)-g (v x)))
    (hbd : ∀ x ∈ frontier Ω, u x-v x ≤ B) :
    ∀ x ∈ closure Ω, u x-v x ≤ B := by
  intro x hx
  by_contra hbad
  have hcont : ContinuousOn (u-v) (closure Ω) := hu.sub hv
  obtain ⟨y, hy, hm⟩ := hcont.upperSemicontinuousOn.exists_isMaxOn ⟨x,hx⟩ hc
  have hgap : B < u y-v y := (lt_of_not_ge hbad).trans_le (hm hx)
  have hyΩ : y ∈ Ω := by
    by_contra hnot
    have hyb : y ∈ frontier Ω := ⟨hy, by simpa only [ho.interior_eq] using hnot⟩
    exact (not_lt_of_ge (hbd y hyb)) hgap
  have hloc : IsLocalMax (u-v) y := by
    filter_upwards [ho.mem_nhds hyΩ] with z hz
    exact hm (subset_closure hz)
  have hnon := PDELib.Elliptic.MaximumPrinciple.laplacian_nonpos_of_localMax
    ((du y hyΩ).sub (dv y hyΩ)) hloc
  have hΔ := difference_equation H hyΩ (du y hyΩ) (dv y hyΩ)
  change Laplacian.laplacian (u-v) y ≤ 0 at hnon
  linarith only [hnon, hΔ, hdom y hyΩ hgap]

/-- With a strictly increasing scalar reaction and dominant cross coupling,
ordered forcing and ordered boundary traces give ordered components. -/
theorem ordered_components {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ : ℝ}
    {u v f h : ℂ → ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f h) (hg : StrictMono g) (hℓ : 0 < ℓ)
    (hab : 1 < a+b) (hf : ∀ x ∈ Ω, f x ≤ h x)
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have Hle := difference_le ho hc hu hv du dv H (B := 0) (fun x hx hgap => by
    exact lt_of_le_of_lt (sub_nonpos.mpr (hf x hx))
      (mul_pos (mul_pos hℓ (sub_pos.mpr hab)) (sub_pos.mpr (hg (sub_pos.mp hgap)))))
    (fun x hx => sub_nonpos.mpr (hbd x hx))
  exact fun x hx => sub_nonpos.mp (Hle x hx)

/-- At the borderline the two rows have identical reaction and their
difference is harmonic when the external sources coincide. The same
ordered comparison follows for ordered sources, without monotonicity. -/
theorem ordered_at_balance {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ : ℝ}
    {u v f h : ℂ → ℝ} (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f h) (hab : a+b = 1)
    (hf : ∀ x ∈ Ω, f x ≤ h x) (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have cmp := PDELib.Elliptic.MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
    (s := Ω) (f := u-v) (C := 0) hc (hu.sub hv).upperSemicontinuousOn (fun x hx =>
      (du x (interior_subset hx)).sub (dv x (interior_subset hx))) (fun x hx => by
      have hxΩ : x ∈ Ω := interior_subset hx
      rw [difference_equation H hxΩ (du x hxΩ) (dv x hxΩ), hab]
      simp only [sub_self, mul_zero, zero_mul, zero_sub, neg_nonneg]
      exact sub_nonpos.mpr (hf x hxΩ))
    (fun x hx => sub_nonpos.mpr (hbd x hx))
  exact fun x hx => sub_nonpos.mp (cmp x hx)

/-- Every solution with equal forcing and traces synchronizes, including
the row-balance endpoint. No smallness or closeness of the fields is assumed. -/
theorem synchronized {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ : ℝ}
    {u v f : ℂ → ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f f) (hg : StrictMono g) (hℓ : 0 < ℓ)
    (hab : 1 ≤ a+b) (hbd : ∀ x ∈ frontier Ω, u x = v x) :
    EqOn u v (closure Ω) := by
  have Hswap : RowsOn Ω g b a ℓ v u f f := ⟨H.2, H.1⟩
  by_cases h : 1 < a+b
  · have p := ordered_components ho hc hu hv du dv H hg hℓ h
      (fun _ _ => le_rfl) (fun x hx => (hbd x hx).le)
    have q := ordered_components ho hc hv hu dv du Hswap hg hℓ (by linarith : 1 < b+a)
      (fun _ _ => le_rfl) (fun x hx => (hbd x hx).symm.le)
    exact fun x hx => le_antisymm (p x hx) (q x hx)
  · have p := ordered_at_balance hc hu hv du dv H (by linarith : a+b = 1)
      (fun _ _ => le_rfl) (fun x hx => (hbd x hx).le)
    have q := ordered_at_balance hc hv hu dv du Hswap (by linarith : b+a = 1)
      (fun _ _ => le_rfl) (fun x hx => (hbd x hx).symm.le)
    exact fun x hx => le_antisymm (p x hx) (q x hx)

end PDELibNextR59.Coupled.Synchronization
