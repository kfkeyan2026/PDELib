import PDELibNextR58.Bubble.DiskState
import PDELibNextR58.Bubble.DiskConcentration
import PDELibNextR57.Bubble.SelectedResponse

/-!
# Exact unit-disk calibration of the same actual nonlinear family

Original private PDELib R58 proofs by OpenAI Codex /root. The exact disk
state is identified with the existing selected family by its proved small-ball
uniqueness. The original three multipliers and original integral rows vanish;
the output solves the unaugmented physical PDE. The same family retains its
general-domain continuity, response and PDE approximation properties.
This centred disk calibration does not prove general-domain Robin closure or
any coupled-system branch. Preserve all inherited source and author notices.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR58.DiskSelected
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36.DomainJacobiBridge (zeroField zeroField_on)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily
open PDELibNextR54.ReducedRemainder
open PDELibNextR56.MovingSelected
open PDELibNextR57.LinearResponse
open PDELibNextR57.SecondResponse
open PDELibNextR57.SelectedResponse
open DiskProjection (domain)

local instance : NormedAddCommGroup C(closure domain.region,ℝ) := inferInstance
local instance : NormedSpace ℝ C(closure domain.region,ℝ) := inferInstance
local instance : NormedAddCommGroup (zeroTrace domain) := inferInstance
local instance : NormedSpace ℝ (zeroTrace domain) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- Exactly the original total field of the selected physical state. -/
def field (s : Parameter domain→State domain) (p : Parameter domain) : ℂ→ℝ :=
  fun z=>projected domain (p.1.val.val.1^2) p.1.val.val.2 z+
    zeroField domain ((s p).1:C(closure domain.region,ℝ)) z

/-- Pair uniqueness identifies both correction and all original multipliers. -/
theorem selected_zero {M K δ₀ δ : ℝ} (hK : 0≤K)
    {s : Parameter domain→State domain}
    (hu : ∀p∈AdmissibleSet domain (1/2) M δ₀,∀x : State domain,
      IsState domain p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p)
    (hδ : 0<δ) (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region)
    (hp : DiskState.parameter hδ hball∈AdmissibleSet domain (1/2) M δ₀) :
    s (DiskState.parameter hδ hball)=0 := by
  symm
  apply hu _ hp 0 (DiskState.isState_zero hδ hball)
  simpa only [DiskState.parameter,Prod.fst_zero,norm_zero] using mul_nonneg hK hδ.le

theorem field_eq_profile {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region)
    {s : Parameter domain→State domain} (hs : s (DiskState.parameter hδ hball)=0)
    {z : ℂ} (hz : z∈closure domain.region) :
    field s (DiskState.parameter hδ hball) z=PDELibBubble.Disk.profile (δ^2) z.re z.im := by
  simp only [field,hs,Prod.fst_zero,Submodule.coe_zero]
  rw [zeroField_on domain 0 ⟨z,hz⟩]
  simp only [ContinuousMap.zero_apply,add_zero,DiskState.parameter]
  exact DiskProjection.projected_eq _ hz

/-- The physical field solves the original equation without multiplier sources. -/
theorem original_weak {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region)
    {s : Parameter domain→State domain} (hs : s (DiskState.parameter hδ hball)=0) :
    PDELibNextR24.GelfandWeakEquation.WeakOn domain.region
      (field s (DiskState.parameter hδ hball)) (PDELibBubble.Disk.load (δ^2)) (fun _=>0) := by
  have hx : IsState domain (DiskState.parameter hδ hball)
      (s (DiskState.parameter hδ hball)) := by
    rw [hs]
    exact DiskState.isState_zero hδ hball
  have H := hx.1
  change PDELibNextR24.GelfandWeakEquation.WeakOn domain.region
    (field s (DiskState.parameter hδ hball)) (PDELibBubble.Disk.load (δ^2)) _ at H
  simpa only [hs,Prod.snd_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero,neg_zero] using H

/-- All original integral rows, not merely their fixed inverse, vanish. -/
theorem rows_zero {δ T : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region)
    {s : Parameter domain→State domain} (hs : s (DiskState.parameter hδ hball)=0)
    (hT : 0<T) (hwide : closedBall (0:ℂ)
      ((2*(δ*Real.exp 1))*Real.exp T)⊆domain.region) :
    rows domain (DiskState.parameter hδ hball) (s (DiskState.parameter hδ hball)) T=0 := by
  let p := DiskState.parameter hδ hball
  have hsep : Separated domain 1 p.1.val.val.2 := DiskProjection.separated
  have hℓ : 0<p.2 := DiskState.load_pos hδ
  have hx : IsState domain p 0 := DiskState.isState_zero hδ hball
  have hr := congrArg (fun f : ℝ→Fin 3→ℝ=>f T)
    (rows_eq domain p (by norm_num : (0:ℝ)<1) hsep 0 hℓ)
  have hrow := PDELibNextR53.SelectedPairing.physicalPairings_eq_unit domain p
    (by norm_num : (0:ℝ)<1) hsep 0 hℓ hx hT hwide
  rw [hs]
  exact hr.trans (hrow.trans (map_zero _))

/-- Both actual domain linear-response iterates are exactly zero on this path. -/
theorem responses_zero {δ : ℝ} (hδ : 0<δ)
    (hball : closedBall (0:ℂ) (2*(δ*Real.exp 1))⊆domain.region)
    (S : C(closure domain.region,ℝ) →L[ℝ] Pair domain (DiskState.parameter hδ hball)) :
    linearState domain (DiskState.parameter hδ hball) S=0 ∧
    secondState domain (DiskState.parameter hδ hball) S=0 := by
  have hfirst : linearState domain (DiskState.parameter hδ hball) S=0 := by
    rw [linearState,DiskState.bareDefect_zero hδ hball,neg_zero,S.map_zero]
    rfl
  refine ⟨hfirst,?_⟩
  rw [secondState,hfirst,DiskState.source_zero hδ hball,S.map_zero]
  rfl

/-- A genuine nonempty exact-load path of the same family. The support, open
load-band membership, zero state and unaugmented PDE are all conclusions. -/
def HasDiskCalibration (M δ₀ : ℝ) (s : Parameter domain→State domain) : Prop :=
  0<DiskState.threshold M δ₀ ∧ ∀δ : ℝ,∀hδ : 0<δ,
    ∀hsmall : δ<DiskState.threshold M δ₀,
      let hball := DiskState.support hsmall
      let p := DiskState.parameter hδ hball
      p∈AdmissibleSet domain (1/2) M δ₀ ∧ s p=0 ∧
      (∀z∈closure domain.region,field s p z=PDELibBubble.Disk.profile (δ^2) z.re z.im) ∧
      PDELibNextR24.GelfandWeakEquation.WeakOn domain.region (field s p)
        (PDELibBubble.Disk.load (δ^2)) (fun _=>0) ∧
      (∀T : ℝ,0<T → closedBall (0:ℂ) ((2*(δ*Real.exp 1))*Real.exp T)⊆domain.region →
        rows domain p (s p) T=0) ∧
      ∀S : C(closure domain.region,ℝ) →L[ℝ] Pair domain p,
        linearState domain p S=0 ∧ secondState domain p S=0

theorem calibration_of_unique {M K δ₀ : ℝ} (hM : 0<M) (hK : 0≤K) (hδ₀ : 0<δ₀)
    {s : Parameter domain→State domain}
    (hu : ∀p∈AdmissibleSet domain (1/2) M δ₀,∀x : State domain,
      IsState domain p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p) :
    HasDiskCalibration M δ₀ s := by
  refine ⟨DiskState.threshold_pos hM hδ₀,?_⟩
  intro δ hδ hsmall
  dsimp only
  have hp := DiskState.parameter_admissible hδ (DiskState.support hsmall) hsmall
  have hs := selected_zero hK hu hδ (DiskState.support hsmall) hp
  exact ⟨hp,hs,fun _ hz=>field_eq_profile hδ _ hs hz,original_weak hδ _ hs,
    fun _ hT hwide=>rows_zero hδ _ hs hT hwide,responses_zero hδ _⟩

/-- The actual selected field along the calibrated interval. Values outside
that interval are set to zero only to express one-sided limit statements. -/
def branchField (M δ₀ : ℝ) (s : Parameter domain→State domain) (δ : ℝ) : ℂ→ℝ :=
  if hδ : 0<δ then
    if hsmall : δ<DiskState.threshold M δ₀ then
      field s (DiskState.parameter hδ (DiskState.support hsmall))
    else 0
  else 0

theorem branchField_eq_projected {M δ₀ δ : ℝ} {s : Parameter domain→State domain}
    (hc : HasDiskCalibration M δ₀ s) (hδ : 0<δ)
    (hsmall : δ<DiskState.threshold M δ₀) {z : ℂ} (hz : z∈closure domain.region) :
    branchField M δ₀ s δ z=projected domain (δ^2) 0 z := by
  rw [branchField,dite_eq_left hδ,dite_eq_left hsmall]
  exact ((hc.2 δ hδ hsmall).2.2.1 z hz).trans (DiskProjection.projected_eq _ hz).symm

theorem branchField_positive {M δ₀ δ : ℝ} {s : Parameter domain→State domain}
    (hc : HasDiskCalibration M δ₀ s) (hδ : 0<δ)
    (hsmall : δ<DiskState.threshold M δ₀) {z : ℂ} (hz : z∈domain.region) :
    0<branchField M δ₀ s δ z := by
  rw [branchField_eq_projected hc hδ hsmall (subset_closure hz)]
  exact DiskConcentration.projected_pos (sq_pos_of_pos hδ) hz

theorem branchField_boundary {M δ₀ δ : ℝ} {s : Parameter domain→State domain}
    (hc : HasDiskCalibration M δ₀ s) (hδ : 0<δ)
    (hsmall : δ<DiskState.threshold M δ₀) {z : ℂ} (hz : z∈frontier domain.region) :
    branchField M δ₀ s δ z=0 := by
  rw [branchField_eq_projected hc hδ hsmall (frontier_subset_closure hz)]
  exact DiskProjection.projected_trace (sq_nonneg δ) hz

theorem branchField_weak {M δ₀ δ : ℝ} {s : Parameter domain→State domain}
    (hc : HasDiskCalibration M δ₀ s) (hδ : 0<δ)
    (hsmall : δ<DiskState.threshold M δ₀) :
    PDELibNextR24.GelfandWeakEquation.WeakOn domain.region (branchField M δ₀ s δ)
      (PDELibBubble.Disk.load (δ^2)) (fun _=>0) := by
  rw [branchField,dite_eq_left hδ,dite_eq_left hsmall]
  exact (hc.2 δ hδ hsmall).2.2.2.1

/-- Blow-up belongs to the same selected nonlinear family, not to an unrelated
explicit function. The valid scale interval was proved strictly positive. -/
theorem branchField_centre_tends_atTop {M δ₀ : ℝ} {s : Parameter domain→State domain}
    (hc : HasDiskCalibration M δ₀ s) :
    Tendsto (fun δ:ℝ=>branchField M δ₀ s δ 0) (𝓝[>] (0:ℝ)) atTop := by
  apply DiskConcentration.centre_tends_atTop.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hc.1).filter_mono nhdsWithin_le_nhds] with δ hδ hsmall
  exact (branchField_eq_projected hc hδ hsmall DiskProjection.zero_mem_closure).symm

theorem branchField_source_tends_zero {M δ₀ : ℝ} {s : Parameter domain→State domain}
    (hc : HasDiskCalibration M δ₀ s) {z : ℂ} (hz : z∈closure domain.region) (hne : z≠0) :
    Tendsto (fun δ:ℝ=>PDELibBubble.Disk.load (δ^2)*Real.exp (branchField M δ₀ s δ z))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (DiskConcentration.source_tends_zero hz hne).congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hc.1).filter_mono nhdsWithin_le_nhds] with δ hδ hsmall
  rw [branchField_eq_projected hc hδ hsmall hz]

/-- The entire previously verified family and all of its quantitative outputs
are preserved, with an exact nonempty unaugmented disk branch added. -/
theorem exists_same_family_disk_branch {M : ℝ} (hM : 0<M) :
    ∃ C₀ K δ₀ C Q R : ℝ, 0<C₀ ∧ 0<K ∧ 0<δ₀ ∧ 0<C ∧ 0≤Q ∧ 0≤R ∧
      ∃s : Parameter domain→State domain,
        HasFamily domain (1/2) M K δ₀ s ∧ ContinuousOn s (AdmissibleSet domain (1/2) M δ₀) ∧
        (∀p∈AdmissibleSet domain (1/2) M δ₀,∀x : State domain,
          IsState domain p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p) ∧
        HasFirstResponse domain (1/2) M δ₀ C₀ s ∧
        HasMovingCentreLeading domain (1/2) M δ₀ s ∧
        HasPDEApproximations domain (1/2) M δ₀ C Q R s ∧ HasDiskCalibration M δ₀ s := by
  obtain ⟨C₀,K,δ₀,C,Q,R,hC₀,hK,hδ₀,hC,hQ,hR,s,hf,hc,hu,hr,hl,ha⟩ :=
    exists_same_family_approximations domain (by norm_num : (0:ℝ)<1/2) hM
  exact ⟨C₀,K,δ₀,C,Q,R,hC₀,hK,hδ₀,hC,hQ,hR,s,hf,hc,hu,hr,hl,ha,
    calibration_of_unique hM hK.le hδ₀ hu⟩

end PDELibNextR58.DiskSelected
