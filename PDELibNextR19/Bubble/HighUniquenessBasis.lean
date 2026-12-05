import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conserved mixed Wronskians on an inward half-line

Original private PDELib R19 proofs by OpenAI Codex, 2026.
The two functions and their slopes satisfy the same actual scalar second-order
equation. Constancy is derived from these derivative statements; no inward
endpoint derivative or Wronskian limit is assumed. Mathlib authors are thanked
for the mean value theorem. Private research use; no external publication.
-/

noncomputable section
open Set
namespace PDELibNextR19.ODEBasis

/-- A zero derivative on a closed half-line gives equality with its endpoint. -/
theorem constant_on_halfline {f : ℝ → ℝ} {T t : ℝ}
    (hf : ∀ x ≤ T, HasDerivAt f 0 x) (ht : t ≤ T) : f t = f T := by
  have H := (convex_Iic T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0)
    (fun x hx => (hf x hx).hasDerivWithinAt)
    (fun _ _ => by simp) (show t ∈ Iic T from ht) (by simp : T ∈ Iic T)
  have hz : ‖f T - f t‖ = 0 := le_antisymm (by simpa using H) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Conserved Wronskian, proved solely from the two differential equations. -/
theorem mixed_wronskian_const {u du v dv V : ℝ → ℝ} {T t : ℝ}
    (hu : ∀ x ≤ T, HasDerivAt u (du x) x)
    (hdu : ∀ x ≤ T, HasDerivAt du (V x * u x) x)
    (hv : ∀ x ≤ T, HasDerivAt v (dv x) x)
    (hdv : ∀ x ≤ T, HasDerivAt dv (V x * v x) x)
    (ht : t ≤ T) :
    u t * dv t - du t * v t = u T * dv T - du T * v T := by
  apply constant_on_halfline (t := t) (T := T) ?_ ht
  intro x hx
  convert ((hu x hx).mul (hdv x hx)).sub ((hdu x hx).mul (hv x hx)) using 1
  ring

end PDELibNextR19.ODEBasis
