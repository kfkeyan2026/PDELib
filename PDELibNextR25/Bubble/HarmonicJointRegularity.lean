import PDELibNextR25.Bubble.HarmonicSecondRegularity
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Joint regularity of actual harmonic Perron families

Original private PDELib R25 proof by OpenAI Codex /diagonal_r25. Genuine local
uniform bounds for the value, gradient and Hessian evaluators supply joint
continuity. The cached Mathlib partial-derivative theorem (A Tucker) then
assembles actual joint derivatives. Source-family C² is a Banach-valued input,
discharged by the proved original centre family in the diagonal application;
no joint harmonic regularity or diagonal Hessian is postulated.
Preserve all inherited authorship and personal research-use scope.
-/
noncomputable section
open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff
namespace PDELibNextR25.HarmonicJointRegularity
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR24.HarmonicSpatialDerivative
open HarmonicSpatialSecond HarmonicDiagonalC1

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

/-- Joint continuity follows from a true local uniform family estimate and
fixed-field spatial continuity. -/
theorem joint_continuousAt_of_bound {E B : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup B]
    (J : E → ℂ → B) (F : ℂ → E) {p z : ℂ}
    (hc : ContinuousAt F p) (hfixed : ContinuousAt (J (F p)) z)
    {C : ℝ} (hb : ∀ᶠ x in 𝓝 z, ∀u v,‖J u x-J v x‖≤C*‖u-v‖) :
    ContinuousAt (fun q : ℂ × ℂ => J (F q.1) q.2) (p,z) := by
  have hc' : ContinuousAt (fun q : ℂ × ℂ => F q.1) (p,z) := hc.comp continuousAt_fst
  have hs : Tendsto (fun q : ℂ × ℂ => C*‖F q.1-F p‖) (𝓝 (p,z)) (𝓝 0) := by
    simpa only [Pi.sub_apply,sub_self,norm_zero,mul_zero] using
      ((hc'.sub (continuousAt_const (y := F p))).norm.const_mul C).tendsto
  have hd : Tendsto (fun q : ℂ × ℂ => J (F q.1) q.2-J (F p) q.2)
      (𝓝 (p,z)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hs
    filter_upwards [continuousAt_snd.tendsto.eventually hb] with q hq
    exact hq (F q.1) (F p)
  have H := hd.add (hfixed.comp continuousAt_snd).tendsto
  change Tendsto (fun q : ℂ × ℂ => J (F q.1) q.2) (𝓝 (p,z)) (𝓝 (J (F p) z))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using H

/-- True bounded value evaluation of the Perron extension. -/
def valueMap (D : Domain) (z : D.region) : C(closure D.region,ℝ) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨z,subset_closure z.property⟩).comp
    ((operator D).comp (boundaryTrace D))

@[simp] theorem valueMap_apply (D : Domain) (z : D.region) (F : C(closure D.region,ℝ)) :
    valueMap D z F=closureField D F z := rfl

theorem closureField_sub_bound (D : Domain) {z : ℂ} (hz : z∈D.region)
    (F G : C(closure D.region,ℝ)) : |closureField D F z-closureField D G z|≤‖F-G‖ := by
  change ‖(valueMap D ⟨z,hz⟩) F-(valueMap D ⟨z,hz⟩) G‖≤_
  rw [←map_sub]
  change ‖extend D (boundaryTrace D (F-G)) ⟨z,subset_closure hz⟩‖≤_
  exact (ContinuousMap.norm_coe_le_norm _ _).trans ((norm_extend_le D _).trans
    ((boundaryTrace D).le_of_opNorm_le (norm_boundaryTrace_le D) (F-G) |>.trans_eq (one_mul _)))

def value (D : Domain) (F : ℂ → C(closure D.region,ℝ)) (p z : ℂ) : ℝ :=
  closureField D (F p) z

def first (D : Domain) (F : ℂ → C(closure D.region,ℝ)) (p z : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (closureField D (F p)) z

def second (D : Domain) (F : ℂ → C(closure D.region,ℝ)) (p z : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (closureField D (F p))) z

theorem value_joint_continuousAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hc : ContinuousAt F p) (hz : z∈D.region) :
    ContinuousAt (fun q : ℂ × ℂ => value D F q.1 q.2) (p,z) := by
  apply joint_continuousAt_of_bound (closureField D) F hc
    (((closureField_harmonic D (F p)).1 z hz).1.continuousAt) (C := 1)
  filter_upwards [D.isOpen.mem_nhds hz] with x hx
  intro u v
  simpa only [one_mul,Real.norm_eq_abs] using closureField_sub_bound D hx u v

theorem first_joint_continuousAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hc : ContinuousAt F p) (hz : z∈D.region) :
    ContinuousAt (fun q : ℂ × ℂ => first D F q.1 q.2) (p,z) := by
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp D.isOpen z hz
  let r := s/2
  have hr : 0<r := half_pos hs
  have hclosed : closedBall z r⊆D.region :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  apply joint_continuousAt_of_bound (fun u x => fderiv ℝ (closureField D u) x) F hc
    (((closureField_harmonic D (F p)).1 z hz).1.continuousAt_fderiv (by norm_num)) (C := 4/(r/2))
  filter_upwards [ball_mem_nhds z (half_pos hr)] with x hx
  intro u v
  have hb := moving_closedBall_subset hclosed (mem_ball_iff_norm.mp hx).le
  change ‖gradient D (half_pos hr) hb u-gradient D (half_pos hr) hb v‖≤_
  rw [←map_sub]
  exact (gradient D (half_pos hr) hb).le_of_opNorm_le (norm_gradient_le D (half_pos hr) hb) _

theorem second_joint_continuousAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hc : ContinuousAt F p) (hz : z∈D.region) :
    ContinuousAt (fun q : ℂ × ℂ => second D F q.1 q.2) (p,z) := by
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp D.isOpen z hz
  let r := s/2
  have hr : 0<r := half_pos hs
  have hclosed : closedBall z r⊆D.region :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  apply joint_continuousAt_of_bound (fun u x => fderiv ℝ (fderiv ℝ (closureField D u)) x) F hc
    (((closureField_harmonic D (F p)).1 z hz).1.fderiv_right (m := 1) (by norm_num)
      |>.continuousAt_fderiv (by norm_num)) (C := 64/(r/2)^2)
  filter_upwards [ball_mem_nhds z (half_pos hr)] with x hx
  intro u v
  have hb := moving_closedBall_subset hclosed (mem_ball_iff_norm.mp hx).le
  change ‖secondGradient D (half_pos hr) hb u-secondGradient D (half_pos hr) hb v‖≤_
  rw [←map_sub]
  exact (secondGradient D (half_pos hr) hb).le_of_opNorm_le
    (norm_secondGradient_le D (half_pos hr) hb) _

def parameterValue (D : Domain) (F : ℂ → C(closure D.region,ℝ)) (p z : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (fun q => value D F q z) p

def parameterFirst (D : Domain) (F : ℂ → C(closure D.region,ℝ)) (p z : ℂ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := fderiv ℝ (fun q => first D F q z) p

theorem value_parameter_hasFDerivAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hd : DifferentiableAt ℝ F p) (hz : z∈D.region) :
    HasFDerivAt (fun q => value D F q z) (parameterValue D F p z) p :=
  ((valueMap D ⟨z,hz⟩).differentiableAt.comp p hd).hasFDerivAt

theorem parameterValue_apply {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hd : DifferentiableAt ℝ F p) (hz : z∈D.region) (h : ℂ) :
    parameterValue D F p z h=value D (fun q => fderiv ℝ F q h) p z := by
  have H := (valueMap D ⟨z,hz⟩).hasFDerivAt.comp p hd.hasFDerivAt
  change fderiv ℝ (fun q => valueMap D ⟨z,hz⟩ (F q)) p h=_
  simp only [Function.comp_def] at H
  rw [H.fderiv]
  rfl

theorem first_parameter_hasFDerivAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hd : DifferentiableAt ℝ F p) (hz : z∈D.region) :
    HasFDerivAt (fun q => first D F q z) (parameterFirst D F p z) p := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.isOpen z hz
  have hb : closedBall z (r/2)⊆D.region :=
    (closedBall_subset_ball (by linarith)).trans hball
  exact ((gradient D (half_pos hr) hb).differentiableAt.comp p hd).hasFDerivAt

theorem parameterFirst_apply {D : Domain} {F : ℂ → C(closure D.region,ℝ)} {p z : ℂ}
    (hd : DifferentiableAt ℝ F p) (hz : z∈D.region) (h : ℂ) :
    parameterFirst D F p z h=first D (fun q => fderiv ℝ F q h) p z := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.isOpen z hz
  have hb : closedBall z (r/2)⊆D.region :=
    (closedBall_subset_ball (by linarith)).trans hball
  have H := (gradient D (half_pos hr) hb).hasFDerivAt.comp p hd.hasFDerivAt
  change fderiv ℝ (fun q => gradient D (half_pos hr) hb (F q)) p h=_
  simp only [Function.comp_def] at H
  rw [H.fderiv]
  rfl

theorem family_fderiv_continuousAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) {p : ℂ} (hp : p∈Ω) :
    ContinuousAt (fderiv ℝ F) p := by
  have H := (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mp
    (show ContDiffOn ℝ ((0:ℕ∞ω)+1) F Ω from hF)
  exact H.2.2.continuousOn.continuousAt (hΩ.mem_nhds hp)

theorem parameterValue_joint_continuousAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {p z : ℂ} (hp : p∈Ω) (hz : z∈D.region) :
    ContinuousAt (fun q : ℂ × ℂ => parameterValue D F q.1 q.2) (p,z) := by
  apply continuousAt_clm_apply.mpr
  intro h
  have H := value_joint_continuousAt
    ((family_fderiv_continuousAt hΩ hF hp).clm_apply (continuousAt_const (y := h))) hz
  apply H.congr_of_eventuallyEq
  filter_upwards [(hΩ.prod D.isOpen).mem_nhds (show (p,z)∈Ω ×ˢ D.region from ⟨hp,hz⟩)] with q hq
  exact parameterValue_apply
    ((hF.differentiableOn (by norm_num) q.1 hq.1).differentiableAt (hΩ.mem_nhds hq.1)) hq.2 h

theorem parameterFirst_joint_continuousAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {p z : ℂ} (hp : p∈Ω) (hz : z∈D.region) :
    ContinuousAt (fun q : ℂ × ℂ => parameterFirst D F q.1 q.2) (p,z) := by
  apply continuousAt_clm_apply.mpr
  intro h
  have H := first_joint_continuousAt
    ((family_fderiv_continuousAt hΩ hF hp).clm_apply (continuousAt_const (y := h))) hz
  apply H.congr_of_eventuallyEq
  filter_upwards [(hΩ.prod D.isOpen).mem_nhds (show (p,z)∈Ω ×ˢ D.region from ⟨hp,hz⟩)] with q hq
  exact parameterFirst_apply
    ((hF.differentiableOn (by norm_num) q.1 hq.1).differentiableAt (hΩ.mem_nhds hq.1)) hq.2 h

set_option backward.isDefEq.respectTransparency false in
theorem value_joint_hasFDerivAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {p z : ℂ} (hp : p∈Ω) (hz : z∈D.region) :
    HasFDerivAt (fun q : ℂ × ℂ => value D F q.1 q.2)
      ((parameterValue D F p z).coprod (first D F p z)) (p,z) := by
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod (u := (p,z)) (f := value D F)
    (f₁ := parameterValue D F) (f₂ := first D F)
  · filter_upwards [(hΩ.prod D.isOpen).mem_nhds (show (p,z)∈Ω ×ˢ D.region from ⟨hp,hz⟩)] with q hq
    exact value_parameter_hasFDerivAt
      ((hF.differentiableOn (by norm_num) q.1 hq.1).differentiableAt (hΩ.mem_nhds hq.1)) hq.2
  · filter_upwards [(hΩ.prod D.isOpen).mem_nhds (show (p,z)∈Ω ×ˢ D.region from ⟨hp,hz⟩)] with q hq
    exact ((closureField_harmonic D (F q.1)).1 q.2 hq.2).1.differentiableAt (by norm_num) |>.hasFDerivAt
  · exact parameterValue_joint_continuousAt hΩ hF hp hz
  · exact first_joint_continuousAt (hF.continuousOn.continuousAt (hΩ.mem_nhds hp)) hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem first_joint_hasFDerivAt {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {p z : ℂ} (hp : p∈Ω) (hz : z∈D.region) :
    HasFDerivAt (fun q : ℂ × ℂ => first D F q.1 q.2)
      ((parameterFirst D F p z).coprod (second D F p z)) (p,z) := by
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod (u := (p,z)) (f := first D F)
    (f₁ := parameterFirst D F) (f₂ := second D F)
  · filter_upwards [(hΩ.prod D.isOpen).mem_nhds (show (p,z)∈Ω ×ˢ D.region from ⟨hp,hz⟩)] with q hq
    exact first_parameter_hasFDerivAt
      ((hF.differentiableOn (by norm_num) q.1 hq.1).differentiableAt (hΩ.mem_nhds hq.1)) hq.2
  · filter_upwards [(hΩ.prod D.isOpen).mem_nhds (show (p,z)∈Ω ×ˢ D.region from ⟨hp,hz⟩)] with q hq
    exact (closureField_first_differentiable D (F q.1) hq.2).hasFDerivAt
  · exact parameterFirst_joint_continuousAt hΩ hF hp hz
  · exact second_joint_continuousAt (hF.continuousOn.continuousAt (hΩ.mem_nhds hp)) hz

theorem value_joint_contDiffOn_one {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    ContDiffOn ℝ 1 (fun q : ℂ × ℂ => value D F q.1 q.2) (Ω ×ˢ D.region) := by
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (hΩ.prod D.isOpen)).mpr
  refine ⟨fun q hq => (value_joint_hasFDerivAt hΩ hF hq.1 hq.2).differentiableAt.differentiableWithinAt,
    by norm_num,contDiffOn_zero.mpr ?_⟩
  intro q hq
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_clm_apply.mpr
  intro v
  have H := ((parameterValue_joint_continuousAt hΩ hF hq.1 hq.2).clm_apply
    (continuousAt_const (y := v.1))).add
    ((first_joint_continuousAt (hF.continuousOn.continuousAt (hΩ.mem_nhds hq.1)) hq.2).clm_apply
      (continuousAt_const (y := v.2)))
  apply H.congr_of_eventuallyEq
  filter_upwards [(hΩ.prod D.isOpen).mem_nhds hq] with x hx
  rw [(value_joint_hasFDerivAt hΩ hF hx.1 hx.2).fderiv]
  rfl

theorem first_joint_contDiffOn_one {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    ContDiffOn ℝ 1 (fun q : ℂ × ℂ => first D F q.1 q.2) (Ω ×ˢ D.region) := by
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (hΩ.prod D.isOpen)).mpr
  refine ⟨fun q hq => (first_joint_hasFDerivAt hΩ hF hq.1 hq.2).differentiableAt.differentiableWithinAt,
    by norm_num,contDiffOn_zero.mpr ?_⟩
  intro q hq
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_clm_apply.mpr
  intro v
  have H := ((parameterFirst_joint_continuousAt hΩ hF hq.1 hq.2).clm_apply
    (continuousAt_const (y := v.1))).add
    ((second_joint_continuousAt (hF.continuousOn.continuousAt (hΩ.mem_nhds hq.1)) hq.2).clm_apply
      (continuousAt_const (y := v.2)))
  apply H.congr_of_eventuallyEq
  filter_upwards [(hΩ.prod D.isOpen).mem_nhds hq] with x hx
  rw [(first_joint_hasFDerivAt hΩ hF hx.1 hx.2).fderiv]
  rfl

/-- Joint C² of the actual Perron field, from the real Banach-valued C² family. -/
theorem value_joint_contDiffOn_two {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 2 (fun q : ℂ × ℂ => value D F q.1 q.2) (Ω ×ˢ D.region) := by
  have hF1 : ContDiffOn ℝ 1 F Ω := hF.of_le (by norm_num)
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ F) Ω :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mp
      (show ContDiffOn ℝ ((1:ℕ∞ω)+1) F Ω from hF)).2.2
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) (hΩ.prod D.isOpen)).mpr
  refine ⟨(value_joint_contDiffOn_one hΩ hF1).differentiableOn (by norm_num),by norm_num,?_⟩
  apply contDiffOn_clm_apply.mpr
  intro v
  have H := (value_joint_contDiffOn_one hΩ (hD1.clm_apply (contDiffOn_const (c := v.1)))).add
    ((first_joint_contDiffOn_one hΩ hF1).clm_apply (contDiffOn_const (c := v.2)))
  apply H.congr
  intro q hq
  rw [(value_joint_hasFDerivAt hΩ hF1 hq.1 hq.2).fderiv]
  change parameterValue D F q.1 q.2 v.1+first D F q.1 q.2 v.2=_
  rw [parameterValue_apply
    ((hF1.differentiableOn (by norm_num) q.1 hq.1).differentiableAt (hΩ.mem_nhds hq.1)) hq.2]

end PDELibNextR25.HarmonicJointRegularity
