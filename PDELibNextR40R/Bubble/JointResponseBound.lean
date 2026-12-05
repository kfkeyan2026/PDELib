import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Joint derivative estimates without losing the sum norm

Original private PDELib R40R proofs by OpenAI Codex (contributor joint_response_bound).
Uses Mathlib's slope characterization of derivatives (Yury Kudryashov and
Mathlib contributors, Apache 2.0) and closedness of the real order. The bound
is derived from the same joint difference estimate, rather than adding two
separate estimates and losing a factor of two. No derivative continuity is
asserted. Inherited authors and licenses retained. Personal research use only.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace PDELibNextR40R.JointResponseBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A joint local difference bound controls the sum of the two derivative
norms with exactly the same constant. -/
theorem norm_add_le_of_eventually_bound
    {f : ℝ → E} {g : ℝ → F} {v : E} {a : F} {x L : ℝ}
    (hf : HasDerivAt f v x) (hg : HasDerivAt g a x)
    (hbound : ∀ᶠ y in 𝓝 x, ‖f y-f x‖+‖g y-g x‖≤L*|y-x|) :
    ‖v‖+‖a‖≤L := by
  have hlim : Tendsto (fun y=>‖slope f x y‖+‖slope g x y‖)
      (𝓝[≠] x) (𝓝 (‖v‖+‖a‖)) := hf.tendsto_slope.norm.add hg.tendsto_slope.norm
  apply le_of_tendsto hlim
  filter_upwards [hbound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with y hy hne
  have hxy : y-x≠0 := sub_ne_zero.mpr hne
  simp only [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    |y-x|⁻¹*‖f y-f x‖+|y-x|⁻¹*‖g y-g x‖
        = |y-x|⁻¹*(‖f y-f x‖+‖g y-g x‖) := (mul_add _ _ _).symm
    _ ≤ |y-x|⁻¹*(L*|y-x|) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (abs_nonneg _))
    _ = L := by rw [mul_comm L, inv_mul_cancel_left₀ (abs_ne_zero.mpr hxy)]

/-- The original closed admissible interval supplies the needed local bound
at every interior parameter. The endpoints are deliberately excluded. -/
theorem norm_add_le_of_closed_interval
    {f : ℝ → E} {g : ℝ → F} {v : E} {a : F} {x L s : ℝ}
    (hf : HasDerivAt f v x) (hg : HasDerivAt g a x) (hx : |x|<s)
    (hbound : ∀ y z : ℝ, |y|≤s → |z|≤s →
      ‖f y-f z‖+‖g y-g z‖≤L*|y-z|) : ‖v‖+‖a‖≤L := by
  apply norm_add_le_of_eventually_bound hf hg
  have hn : {y : ℝ | |y|<s} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  filter_upwards [hn] with y hy
  exact hbound y x hy.le hx.le

/-- The same estimate for the canonical derivatives of an actual family. -/
theorem deriv_norm_add_le_of_closed_interval
    {f : ℝ → E} {g : ℝ → F} {x L s : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : |x|<s)
    (hbound : ∀ y z : ℝ, |y|≤s → |z|≤s →
      ‖f y-f z‖+‖g y-g z‖≤L*|y-z|) : ‖deriv f x‖+‖deriv g x‖≤L :=
  norm_add_le_of_closed_interval hf.hasDerivAt hg.hasDerivAt hx hbound

end PDELibNextR40R.JointResponseBound
