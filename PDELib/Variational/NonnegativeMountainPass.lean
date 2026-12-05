module

public import PDELib.Variational.PowerMountainPass
public import Mathlib.MeasureTheory.Function.LpOrder

/-! # Nonnegative mountain-pass extremizers / 非负山路解
A contraction realizing absolute values in the energy space preserves the optimal
embedding norm, hence gives a nonnegative extremizer for the same path level. -/
@[expose] public noncomputable section
open Filter MeasureTheory
namespace PDELib.Variational.MountainPass

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- A Markov contraction of the value function gives a nonnegative nontrivial
weak critical point precisely at the least path peak. -/
theorem exists_nonnegative_critical_at_pass (hq : 2 < q)
    (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (hj : IsCompactOperator j) (hn : j ≠ 0)
    (habs : ∀ w : H, ∃ z : H, j z = |j w| ∧ ‖z‖ ≤ ‖w‖) :
    ∃ u : H, j u ≠ 0 ∧ (∀ᵐ x ∂μ, 0 ≤ j u x) ∧
      (∀ v : H, inner ℝ u v = ∫ x, |j u x|^(q-2) * j u x * j v x ∂μ) ∧
      0 < energy j u ∧ IsLeast (pathPeaks (energy j)) (energy j u) := by
  obtain ⟨w, hw, hjw⟩ := compact_norm_attained j hj hn
  obtain ⟨z, hz, hzle⟩ := habs w
  have hC := norm_pos_iff.mpr hn
  have hjz : ‖j z‖ = ‖j‖ := by rw [hz, norm_abs_eq_norm, hjw]
  have hzn : ‖z‖ = 1 := by
    refine le_antisymm (hzle.trans_eq hw) ?_
    have h := j.le_opNorm z
    rw [hjz] at h
    nlinarith
  let r := ‖j‖^(-q/(q-2))
  have hr : 0 < r := Real.rpow_pos_of_pos hC _
  have hs : r^(q-2) * ‖j‖^q = 1 := by
    rw [show r^(q-2) = ‖j‖^(-q) by dsimp [r]; rw [← Real.rpow_mul hC.le]; congr 1; field_simp]
    rw [← Real.rpow_add hC, neg_add_cancel, Real.rpow_zero]
  let u := r • z
  have hu : ‖u‖ = r := by simp [u, norm_smul, hr.le, hzn]
  have hju : ‖j u‖ = ‖j‖*r := by simp [u, norm_smul, hr.le, hjz, mul_comm]
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ j u x := by
    have hz' : ⇑(j z) =ᵐ[μ] (fun x => |j w x|) := hz ▸ Lp.coeFn_abs (j w)
    rw [show j u = r • j z by exact map_smul j r z]
    filter_upwards [hz', Lp.coeFn_smul r (j z)] with x hx hsmul
    simpa only [hsmul, Pi.smul_apply, smul_eq_mul, hx] using mul_nonneg hr.le (abs_nonneg (j w x))
  obtain ⟨b, _, hbn, _, hb0, hbE, hb⟩ := exists_critical_at_pass hq j hj hn
  have split : r^q = r^(q-2) * r^2 := by
    rw [← Real.rpow_add_natCast' hr.le (n := 2) (by push_cast; linarith)]
    congr 1
    push_cast
    ring
  have hbal : ‖j u‖^q = r^2 := by
    rw [hju, Real.mul_rpow hC.le hr.le, split]
    linear_combination r^2 * hs
  have he : energy j u = energy j b := by rw [hbE, hbn]; change ‖u‖^2/2 - ‖j u‖^q/q = _; rw [hu,hbal]; ring
  exact ⟨u, norm_pos_iff.mp (hju ▸ mul_pos hC hr), hnonneg,
    fun v => stationary hq j u v (hu ▸ hju) (hu ▸ hr) (hu ▸ hs),
    he ▸ hb0, he ▸ hb⟩

end PDELib.Variational.MountainPass
