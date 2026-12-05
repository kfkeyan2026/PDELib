import PDELibNextR23.Bubble.ProjectedCoefficient

/-!
# Uniform projection geometry from a fixed positive interior margin

Original private PDELib R37 proofs by OpenAI Codex (contributor geometry_r37).
All constants are obtained from the actual compact domain closure and the
specified interior-ball condition. No projection estimate, nonlinear bound,
or inverse is supplied as a geometric premise. The inherited Perron domain,
author credits and licenses are retained. Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR37.InteriorGeometry
open PDELibNextR7.MovingProjection

/-- A centre with a positive interior ball belongs to the actual domain. -/
theorem center_mem (D : Domain) {ρ : ℝ} {ξ : ℂ} (hρ : 0<ρ)
    (hinside : ball ξ ρ⊆D.region) : ξ∈D.region :=
  hinside (mem_ball_self hρ)

/-- The original boundary-separation condition follows from the interior ball. -/
theorem separated (D : Domain) {ρ : ℝ} {ξ : ℂ}
    (hinside : ball ξ ρ⊆D.region) : Separated D ρ ξ := by
  intro x hx
  by_contra hn
  have hb : x∈ball ξ ρ := by
    rw [mem_ball,dist_eq_norm]
    exact lt_of_not_ge hn
  have hi : x∈interior D.region := D.isOpen.interior_eq.symm ▸ hinside hb
  exact (disjoint_left.mp disjoint_interior_frontier) hi hx

/-- A half-radius closed ball fits strictly inside the given open ball. -/
theorem closedBall_half (D : Domain) {ρ : ℝ} {ξ : ℂ} (hρ : 0<ρ)
    (hinside : ball ξ ρ⊆D.region) : closedBall ξ (ρ/2)⊆D.region :=
  (closedBall_subset_ball (by linarith : ρ/2<ρ)).trans hinside

/-- A single positive outer radius controls boundary distance for every centre
in the actual compact closure; it does not depend on the moving centre. -/
theorem exists_uniform_outer_radius (D : Domain) :
    ∃R : ℝ,0<R ∧ ∀ξ∈closure D.region,
      ∀x∈frontier D.region,‖x-ξ‖≤R := by
  obtain ⟨R,hR,hbound⟩ := D.compact.isBounded.exists_pos_norm_le
  refine ⟨2*R,by positivity,?_⟩
  intro ξ hξ x hx
  have hxR := hbound x (frontier_subset_closure hx)
  have hξR := hbound ξ hξ
  exact (norm_sub_le x ξ).trans (by linarith)

/-- All auxiliary geometry used by the existing projected-residual analysis
is uniform on the family of centres with the stated fixed interior margin. -/
theorem uniform_projection_geometry (D : Domain) {ρ : ℝ} (hρ : 0<ρ) :
    ∃R : ℝ,0<R ∧ ∀ξ : ℂ,ball ξ ρ⊆D.region →
      Separated D ρ ξ ∧ closedBall ξ (ρ/2)⊆D.region ∧
      (∀x∈frontier D.region,‖x-ξ‖≤R) := by
  obtain ⟨R,hR,houter⟩ := exists_uniform_outer_radius D
  refine ⟨R,hR,?_⟩
  intro ξ hi
  exact ⟨separated D hi,closedBall_half D hρ hi,
    houter ξ (subset_closure (center_mem D hρ hi))⟩

/-- The actual residual constant is strictly positive for positive separation
and inner radius, including when the amplitude term vanishes. -/
theorem residualConstant_pos (d R r : ℝ) (hd : 0<d) (hr : 0<r) :
    0<residualConstant d R r := by
  have hM := regularAmplitude_nonneg d R
  unfold residualConstant exponentCap
  positivity

end PDELibNextR37.InteriorGeometry
