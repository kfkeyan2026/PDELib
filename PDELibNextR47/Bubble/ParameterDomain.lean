import PDELibNextR46.Bubble.SelectedFamily
import PDELibNextR25.Bubble.HarmonicDiagonalC1

/-!
# Open physical load windows and interior parameter patches

Original private PDELib R47 proofs by OpenAI Codex (contributor parameter_r47).
The actual matching load is composed with the accepted R25 moving-diagonal C¹
result; that analytic regularity is reused, not assumed anew. A doubled interior
margin gives a genuine open patch in the existing physical parameter space.
The fixed-margin admissible set itself is not asserted to be open.
Retain all inherited PDELib, Mathlib and DifferentialGeometry authors/notices.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR47.ParameterDomain
open PDELibNextR7.MovingProjection
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR46.SelectedFamily (AdmissibleSet)

/-- The positive bubble scale in the physical parameter space. -/
def scale (D : Domain) (z : Parameter D) : ℝ := z.1.val.val.1

/-- The actual moving bubble centre. -/
def center (D : Domain) (z : Parameter D) : ℂ := z.1.val.val.2

theorem scale_continuous (D : Domain) : Continuous (scale D) :=
  continuous_fst.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_fst))

theorem center_continuous (D : Domain) : Continuous (center D) :=
  continuous_snd.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_fst))

theorem scale_pos (D : Domain) (z : Parameter D) : 0<scale D z := z.1.val.property

theorem center_mem (D : Domain) (z : Parameter D) : center D z∈D.region := by
  apply z.1.property
  exact mem_closedBall_self (le_of_lt (mul_pos (by norm_num)
    (mul_pos z.1.val.property (Real.exp_pos _))))

/-- Simultaneous scale and centre dependence of the original matching load. -/
theorem matchingLoad_continuous (D : Domain) :
    Continuous (fun z : Parameter D => matchingLoad D (scale D z^2) (center D z)) := by
  have hc : Continuous (fun z : Parameter D =>
      PDELibNextR24.HarmonicDiagonal.diagonal D (center D z)) := by
    apply continuousOn_univ.mp
    exact (PDELibNextR25.HarmonicDiagonalC1.diagonal_contDiffOn_one D).continuousOn.comp
      (center_continuous D).continuousOn (fun z _ => center_mem D z)
  exact (continuous_const.mul ((scale_continuous D).pow 2)).mul (Real.continuous_exp.comp hc.neg)

theorem matchingLoad_pos (D : Domain) (z : Parameter D) :
    0<matchingLoad D (scale D z^2) (center D z) := by
  unfold matchingLoad
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (scale_pos D z))) (Real.exp_pos _)

/-- The original strict lower physical load edge. -/
def lower (D : Domain) (M : ℝ) (z : Parameter D) : ℝ :=
  matchingLoad D (scale D z^2) (center D z) * Real.exp (-(M*scale D z))

/-- The original strict upper physical load edge. -/
def upper (D : Domain) (M : ℝ) (z : Parameter D) : ℝ :=
  matchingLoad D (scale D z^2) (center D z) * Real.exp (M*scale D z)

theorem lower_continuous (D : Domain) (M : ℝ) : Continuous (lower D M) :=
  (matchingLoad_continuous D).mul (Real.continuous_exp.comp (continuous_const.mul (scale_continuous D)).neg)

theorem upper_continuous (D : Domain) (M : ℝ) : Continuous (upper D M) :=
  (matchingLoad_continuous D).mul (Real.continuous_exp.comp (continuous_const.mul (scale_continuous D)))

/-- Only the strict load inequalities, with the actual moving matching load. -/
def LoadWindow (D : Domain) (M : ℝ) : Set (Parameter D) :=
  {z | lower D M z<z.2 ∧ z.2<upper D M z}

theorem loadWindow_isOpen (D : Domain) (M : ℝ) : IsOpen (LoadWindow D M) :=
  (isOpen_lt (lower_continuous D M) continuous_snd).inter
    (isOpen_lt continuous_snd (upper_continuous D M))

theorem scaleWindow_isOpen (D : Domain) (δ₀ : ℝ) :
    IsOpen {z : Parameter D | scale D z<δ₀} :=
  isOpen_lt (scale_continuous D) continuous_const

/-- A concrete margin under moving centres, without any smooth-boundary input. -/
theorem ball_shift_subset (D : Domain) {ρ : ℝ} {ξ η : ℂ}
    (hgeom : ball ξ (2*ρ)⊆D.region) (hshift : η∈ball ξ ρ) :
    ball η ρ⊆D.region := by
  intro x hx
  apply hgeom
  simp only [mem_ball] at hshift hx ⊢
  calc
    dist x ξ ≤ dist x η+dist η ξ := dist_triangle _ _ _
    _ < ρ+ρ := add_lt_add hx hshift
    _ = 2*ρ := by ring

/-- The actual finite-scale load and geometry patch around a reference centre. -/
def Patch (D : Domain) (ρ M δ₀ : ℝ) (p : Parameter D) : Set (Parameter D) :=
  {z | scale D z<δ₀} ∩ (center D ⁻¹' ball (center D p) ρ) ∩ LoadWindow D M

theorem patch_isOpen (D : Domain) (ρ M δ₀ : ℝ) (p : Parameter D) :
    IsOpen (Patch D ρ M δ₀ p) :=
  ((scaleWindow_isOpen D δ₀).inter
    (isOpen_ball.preimage (center_continuous D))).inter (loadWindow_isOpen D M)

theorem mem_patch (D : Domain) {ρ M δ₀ : ℝ} {p : Parameter D} (hρ : 0<ρ)
    (hp : p∈AdmissibleSet D ρ M δ₀) : p∈Patch D ρ M δ₀ p :=
  ⟨⟨hp.1,show center D p∈ball (center D p) ρ from mem_ball_self hρ⟩,hp.2.2⟩

theorem patch_subset_admissible (D : Domain) {ρ M δ₀ : ℝ} {p : Parameter D}
    (hgeom : ball (center D p) (2*ρ)⊆D.region) :
    Patch D ρ M δ₀ p⊆AdmissibleSet D ρ M δ₀ := by
  intro z hz
  exact ⟨hz.1.1,ball_shift_subset D hgeom hz.1.2,hz.2⟩

/-- Ambient openness here means the existing physical parameter topology.
The stronger reference margin is explicit; no openness of a fixed-margin
ball-containment condition is inferred. -/
theorem exists_open_subset_admissible (D : Domain) {ρ M δ₀ : ℝ} {p : Parameter D}
    (hρ : 0<ρ) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hgeom : ball (center D p) (2*ρ)⊆D.region) :
    ∃ U : Set (Parameter D), IsOpen U ∧ p∈U ∧ U⊆AdmissibleSet D ρ M δ₀ :=
  ⟨Patch D ρ M δ₀ p,patch_isOpen D ρ M δ₀ p,mem_patch D hρ hp,
    patch_subset_admissible D hgeom⟩

end PDELibNextR47.ParameterDomain
