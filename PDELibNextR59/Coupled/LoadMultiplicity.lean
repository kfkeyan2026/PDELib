import PDELibBubble.Disk

/-!
# The two distinct radial Gelfand profiles at prescribed load

Original PDELib research contribution, prepared with OpenAI Codex for private
research. This file uses the scalar disk profile and the previously proved
small root in PDELibBubble.Disk. It identifies the other scale and separates
the two physical solutions by their values at the centre.
-/

noncomputable section
namespace PDELibNextR59.Coupled.LoadMultiplicity
open PDELibBubble.Disk

theorem reciprocal_load {a : ℝ} (ha : 0 < a) : load a⁻¹ = load a := by
  unfold load
  have h₁ : 1 + a⁻¹ ≠ 0 := by positivity
  have h₂ : 1 + a ≠ 0 := by positivity
  field_simp
  ring

theorem central_value {a : ℝ} (ha : 0 < a) : profile a 0 0 = 2*Real.log (1+a⁻¹) := by
  simp only [profile, radiusSq, zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero]
  rw [← mul_sub, ← Real.log_div (by positivity : 1+a ≠ 0) ha.ne']
  congr 2
  field_simp
  ring

theorem central_separation {a : ℝ} (ha : 0 < a) (hlt : a < 1) :
    profile a⁻¹ 0 0 < profile a 0 0 := by
  rw [central_value (inv_pos.mpr ha), central_value ha, inv_inv]
  have hg : 1 < a⁻¹ := by
    rw [← one_div, lt_div_iff₀ ha]
    simpa using hlt
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity)
    (by linarith : 1+a < 1+a⁻¹)) (by norm_num)

/-- Two scales with exactly the same prescribed load and distinct central
amplitudes. This asserts existence of two profiles, without classifying
arbitrary nonradial solutions. -/
theorem two_scales {ℓ : ℝ} (hℓ : 0 < ℓ) (htwo : ℓ < 2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ load a = ℓ ∧ load b = ℓ ∧
      profile b 0 0 < profile a 0 0 := by
  obtain ⟨ha, hlt, hload⟩ := scale_spec hℓ htwo
  exact ⟨branchScale ℓ, (branchScale ℓ)⁻¹, ha, inv_pos.mpr ha, hload,
    (reciprocal_load ha).trans hload, central_separation ha hlt⟩

end PDELibNextR59.Coupled.LoadMultiplicity
