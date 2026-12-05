import PDELibNextR18.Bubble.ZeroExtension

/-!
# Actual coordinates of arbitrary continuous Dirichlet disk candidates

Original private PDELib R22 implementation by OpenAI Codex /candidate_r22.
The input is an ordinary physical function, continuous on the actual closed
disk and zero on its actual outer circle. Restriction constructs its element
of the closed Dirichlet space; the accepted R18 operator constructs its
continuous zero extension in the weighted-coordinate source space. Neither
an extension, a source encoding, nor an inverse representation is assumed.
Mathlib continuous restriction and uniform norms are reused. All inherited
authorship and personal research-use restrictions remain applicable.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR22.WeakCandidate
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8.WeightedSource
open PDELibNextR17
open PDELibNextR18

/-- Restriction of the actual candidate, with the original sphere trace. -/
def dirichlet (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0) :
    DirichletSpace.Space δ T ξ :=
  ⟨⟨fun x => w x, continuousOn_iff_continuous_domRestrict.mp hw⟩,
    fun x hx => htrace x (by simpa only [mem_sphere,dist_eq_norm] using hx)⟩

@[simp] theorem dirichlet_apply (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (x : closedBall ξ (δ*Real.exp T)) :
    (dirichlet δ T ξ hw htrace : DirichletSpace.Ambient δ T ξ) x=w x := rfl

/-- Actual coordinate, built from the candidate rather than supplied by it. -/
def coordinate (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0) : Space D :=
  ZeroExtension.operator D δ T ξ (dirichlet δ T ξ hw htrace)

theorem coordinate_on (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (x : D.region) (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    coordinate D δ T ξ hw htrace x=w x :=
  ZeroExtension.operator_apply_on D δ T ξ _ x hx

theorem coordinate_off (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (x : D.region) (hx : (x:ℂ)∉closedBall ξ (δ*Real.exp T)) :
    coordinate D δ T ξ hw htrace x=0 :=
  ZeroExtension.operator_apply_off D δ T ξ _ x hx

theorem dirichlet_norm_le (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    {a : ℝ} (ha : 0≤a) (hbound : ∀ x∈closedBall ξ (δ*Real.exp T), ‖w x‖≤a) :
    ‖dirichlet δ T ξ hw htrace‖≤a := by
  change ‖(dirichlet δ T ξ hw htrace : DirichletSpace.Ambient δ T ξ)‖≤a
  exact (ContinuousMap.norm_le _ ha).mpr fun x => hbound x x.property

/-- Physical pointwise smallness implies actual coordinate smallness. -/
theorem coordinate_norm_le (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    {a : ℝ} (ha : 0≤a) (hbound : ∀ x∈closedBall ξ (δ*Real.exp T), ‖w x‖≤a) :
    ‖coordinate D δ T ξ hw htrace‖≤a :=
  (ZeroExtension.coordinate_bound D δ T ξ _).trans
    (dirichlet_norm_le δ T ξ hw htrace ha hbound)

theorem coordinate_norm_eq (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (hball : closedBall ξ (δ*Real.exp T)⊆D.region) :
    ‖coordinate D δ T ξ hw htrace‖=‖dirichlet δ T ξ hw htrace‖ :=
  ZeroExtension.operator_norm_eq D δ T ξ hball _

/-- No information on the physical closed disk is lost by the encoding. -/
theorem coordinate_norm_le_iff (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (hball : closedBall ξ (δ*Real.exp T)⊆D.region) {a : ℝ} (ha : 0≤a) :
    ‖coordinate D δ T ξ hw htrace‖≤a ↔
      ∀ x∈closedBall ξ (δ*Real.exp T), ‖w x‖≤a := by
  constructor
  · intro H x hx
    rw [←coordinate_on D δ T ξ hw htrace ⟨x,hball hx⟩ hx]
    exact ((coordinate D δ T ξ hw htrace).norm_coe_le_norm _).trans H
  · exact coordinate_norm_le D δ T ξ hw htrace ha

end PDELibNextR22.WeakCandidate
