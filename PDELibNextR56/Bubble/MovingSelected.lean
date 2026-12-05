import PDELibNextR56.Bubble.MovingLimit
import PDELibNextR55.Bubble.SelectedLeading

/-!
# Leading rows and multipliers along moving-centre paths

Original private PDELib R56 implementation by OpenAI Codex (contributor selection_r56).
This file reuses the accepted R55 SelectedLeading proof pattern, by
OpenAI Codex (contributor taylor_r55), and the R54 actual nonlinear remainder comparisons, by the
PDELib authors. The new input is the proved moving-centre density limit from
R56 MovingLimit. Centres may approach their interior limit at any rate; no
continuity, differentiability or O(scale) speed hypothesis is imposed.
The terminal theorem constructs the same actual nonlinear augmented PDE
family from geometry and retains its first response and pair uniqueness.
This first-order statement does not close the higher-order scale equation,
identify Robin derivatives, or construct an unaugmented concentration branch.
Inherited PDELib, Mathlib and DifferentialGeometry author/license notices
remain. Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR56.MovingSelected
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily
open PDELibNextR53
open PDELibNextR53.SelectedPairing (detuning)
open PDELibNextR54.ReducedRemainder
open PDELibNextR55.BareLimit (leadingVector)
open PDELibNextR55.SelectedLeading (barePairings_eq_integral path_scale_tendsto path_detuning_bound)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- Actual bare row vector, normalized by the original positive scale. -/
theorem bare_pairings_tendsto (D : Domain) {ρ M δ₀ : ℝ} (hρ : 0<ρ)
    (ξ : ℂ) (hξ : ξ∈D.region) (p : ℝ→Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀)
    (hscale : ∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1=t)
    (hcenter : Tendsto (fun t=>(p t).1.val.val.2) (𝓝[>] (0:ℝ)) (𝓝 ξ)) :
    Tendsto (fun t=>(p t).1.val.val.1⁻¹ •
      barePairings D (p t) (GrowingCutoff.width (ρ/2) (p t).1.val.val.1))
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ)) := by
  have hinside : ∀ᶠ t in 𝓝[>] (0:ℝ),ball (p t).1.val.val.2 ρ⊆D.region := by
    filter_upwards [hp] with t ht
    exact ht.2.1
  have hσ := path_detuning_bound D p hp hscale
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ),t<(ρ/2)/(2*Real.exp 1) :=
    (eventually_lt_nhds (by positivity : (0:ℝ)<(ρ/2)/(2*Real.exp 1))).filter_mono
      nhdsWithin_le_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  have H := MovingLimit.detuned_integral_tendsto D hρ hξ
    (fun t=>(p t).1.val.val.2) hcenter hinside
    (fun t=>detuning D (p t)) hσ i
  apply H.congr'
  filter_upwards [hp,hscale,hsmall] with t ht hst hsm
  have hs : (p t).1.val.val.1<(ρ/2)/(2*Real.exp 1) := by simpa only [hst] using hsm
  have hc := PDELibNextR37.InteriorGeometry.closedBall_half D hρ ht.2.1
  have hsep := PDELibNextR37.InteriorGeometry.separated D ht.2.1
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [barePairings_eq_integral D (p t) hρ hsep
    (PDELibNextR46.PhysicalUniqueness.load_pos D ht) (half_pos hρ) hs hc i,hst]
  ring

/-- The first-order vector of the actual reduced rows of the unchanged PDE
family. The correction/source error is proved by R54, not assumed here. -/
theorem selected_rows_tendsto (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (ξ : ℂ) (hξ : ξ∈D.region) (p : ℝ→Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀)
    (hscale : ∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1=t)
    (hcenter : Tendsto (fun t=>(p t).1.val.val.2) (𝓝[>] (0:ℝ)) (𝓝 ξ)) :
    Tendsto (fun t=>(p t).1.val.val.1⁻¹ •
      rows D (p t) (s (p t)) (GrowingCutoff.width (ρ/2) (p t).1.val.val.1))
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ)) := by
  have hball : ∀ᶠ t in 𝓝[>] (0:ℝ),closedBall (p t).1.val.val.2 (ρ/2)⊆D.region := by
    filter_upwards [hp] with t ht
    exact PDELibNextR37.InteriorGeometry.closedBall_half D hρ ht.2.1
  have HE := selected_normalized_rows_tendsto_zero D hρ hM hK (half_pos hρ)
    hf p hp (path_scale_tendsto p hscale) hball
  have HB := bare_pairings_tendsto D hρ ξ hξ p hp hscale hcenter
  have H := HE.add HB
  simp only [zero_add] at H
  convert H using 1
  funext t i
  simp only [normalizedRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Actual original multipliers have the first-order vector given by the
original fixed source/test inverse. No diagonalization is substituted. -/
theorem selected_multipliers_tendsto (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (ξ : ℂ) (hξ : ξ∈D.region) (p : ℝ→Parameter D)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀)
    (hscale : ∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1=t)
    (hcenter : Tendsto (fun t=>(p t).1.val.val.2) (𝓝[>] (0:ℝ)) (𝓝 ξ)) :
    Tendsto (fun t=>(p t).1.val.val.1⁻¹ • (s (p t)).2)
      (𝓝[>] (0:ℝ))
      (𝓝 (MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0 (leadingVector D ξ))) := by
  let A := MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0
  have HR := selected_rows_tendsto D hρ hM hK hf ξ hξ p hp hscale hcenter
  have H := (A.continuous.tendsto (leadingVector D ξ)).comp HR
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1<(ρ/2)/(2*Real.exp 1) :=
    ((path_scale_tendsto p hscale).mono_right nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (by positivity : (0:ℝ)<(ρ/2)/(2*Real.exp 1)))
  apply H.congr'
  filter_upwards [hp,hsmall] with t ht hsm
  have hb := PDELibNextR37.InteriorGeometry.closedBall_half D hρ ht.2.1
  have hw : closedBall (p t).1.val.val.2
      ((2*((p t).1.val.val.1*Real.exp 1))*Real.exp
        (GrowingCutoff.width (ρ/2) (p t).1.val.val.1))⊆D.region := by
    simpa only [GrowingCutoff.radius_eq (half_pos hρ) (p t).1.val.property] using hb
  change A (_ • _) = _
  rw [map_smul]
  congr 1
  exact fixed_inverse_rows D (p t) hρ
    (PDELibNextR37.InteriorGeometry.separated D ht.2.1) (s (p t))
    (hf (p t) ht).1 (hf (p t) ht).2.2.1
    (GrowingCutoff.width_pos (p t).1.val.property hsm) hw

/-- Leading limits of original rows and multipliers along arbitrary convergent
centre paths with the same physical admissibility and actual scale. -/
def HasMovingCentreLeading (D : Domain) (ρ M δ₀ : ℝ)
    (s : Parameter D→State D) : Prop :=
  ∀ ξ : ℂ, ξ∈D.region → ∀ p : ℝ→Parameter D,
    (∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀) →
    (∀ᶠ t in 𝓝[>] (0:ℝ),(p t).1.val.val.1=t) →
    Tendsto (fun t=>(p t).1.val.val.2) (𝓝[>] (0:ℝ)) (𝓝 ξ) →
    Tendsto (fun t=>(p t).1.val.val.1⁻¹ •
      rows D (p t) (s (p t)) (GrowingCutoff.width (ρ/2) (p t).1.val.val.1))
      (𝓝[>] (0:ℝ)) (𝓝 (leadingVector D ξ)) ∧
    Tendsto (fun t=>(p t).1.val.val.1⁻¹ • (s (p t)).2)
      (𝓝[>] (0:ℝ))
      (𝓝 (MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0 (leadingVector D ξ)))

/-- Geometry-only terminal construction: the same genuine nonlinear family
retains continuity, pair uniqueness and full first response while gaining
computed first-order limits of its actual residual rows and multipliers. -/
theorem exists_same_family_leading (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C K δ₀ : ℝ,0<C ∧ 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D→State D,
      HasFamily D ρ M K δ₀ s ∧ ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ p∈AdmissibleSet D ρ M δ₀,∀ x : State D,
        IsState D p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p) ∧
      HasFirstResponse D ρ M δ₀ C s ∧ HasMovingCentreLeading D ρ M δ₀ s := by
  obtain ⟨C,K,δ₀,_N,hC,hK,hδ₀,_hN,s,hf,hc,hu,hr,_hrest⟩ :=
    exists_same_family_remainder_control D hρ hM
  refine ⟨C,K,δ₀,hC,hK,hδ₀,s,hf,hc,hu,hr,?_⟩
  intro ξ hξ p hp hs hctr
  exact ⟨selected_rows_tendsto D hρ hM.le hK.le hf ξ hξ p hp hs hctr,
    selected_multipliers_tendsto D hρ hM.le hK.le hf ξ hξ p hp hs hctr⟩

end PDELibNextR56.MovingSelected
