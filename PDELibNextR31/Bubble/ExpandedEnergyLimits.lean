import PDELibNextR31.Bubble.ExpandedEnergy

/-!
# Actual large-radius limits and the dilation obstruction

Original private PDELib R31 proofs by OpenAI Codex (contributor energy_r31).
The estimates apply to arbitrary positive concentrating scales and arbitrary
moving centres. Only the independent cutoff radius tends to infinity. The
scale mode has a proved positive energy obstruction for this fixed-ratio
cutoff family; this is not an assertion of nonexistence for other cutoffs.
These are full-plane compact fields; original-domain Dirichlet use requires
the enlarged support to lie in that domain along the chosen parameter path.
Preserve inherited Mathlib/PDELib/DifferentialGeometry authors and notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Filter
open scoped Topology
namespace PDELibNextR31.ExpandedEnergyLimits
open ExpandedEnergy
open ExpandedEnergyCutoff (unitEnergy unitEnergy_pos)

/-- Translation-mode cutoff energy vanishes even with independently moving
centres and positive bubble scales; no target convergence is assumed. -/
theorem translation_energy_tendsto_zero {α : Type*} {l : Filter α}
    (δ R : α→ℝ) (ξ : α→ℂ) (hδ : ∀a,0<δ a) (hR : ∀a,0<R a)
    (hlim : Tendsto R l atTop) (i : Fin 3) (hi : i≠0) :
    Tendsto (fun a => jacobiEnergy (hδ a) (hR a) (ξ a) i) l (𝓝 0) := by
  have hb : Tendsto (fun a => 4*unitEnergy/(R a)^2) l (𝓝 0) := by
    have h : Tendsto (fun a => (4*unitEnergy)*((R a)⁻¹)^2) l
        (𝓝 ((4*unitEnergy)*(0:ℝ)^2)) :=
      tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.comp hlim).pow 2)
    convert h using 1 <;> simp [div_eq_mul_inv,inv_pow]
  exact squeeze_zero (fun a => energy_nonneg (hδ a) (hR a) (ξ a) i)
    (fun a => translation_energy_le (hδ a) (hR a) (ξ a) i hi) hb

/-- Merely enlarging a cutoff with fixed outer/inner ratio fails for the
actual dilation mode, uniformly over moving scales and centres. -/
theorem dilation_energy_not_tendsto_zero {α : Type*} {l : Filter α} [NeBot l]
    (δ R : α→ℝ) (ξ : α→ℂ) (hδ : ∀a,0<δ a) (hR : ∀a,0<R a)
    (hlim : Tendsto R l atTop) :
    ¬Tendsto (fun a => jacobiEnergy (hδ a) (hR a) (ξ a) 0) l (𝓝 0) := by
  intro hz
  have hpos : (0:ℝ)<unitEnergy/4 := div_pos unitEnergy_pos (by norm_num)
  have he := hz.eventually (gt_mem_nhds hpos)
  have hr := hlim.eventually (eventually_ge_atTop (2:ℝ))
  have hfalse : ∀ᶠ a in l, False := by
    filter_upwards [he,hr] with a ha hRa
    exact (not_lt_of_ge (dilation_energy_ge (hδ a) (hR a) hRa (ξ a))) ha
  exact hfalse.exists.elim (fun _ ha => ha)

end PDELibNextR31.ExpandedEnergyLimits
