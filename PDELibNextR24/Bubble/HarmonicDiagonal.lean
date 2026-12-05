import PDELibNextR24.Bubble.HarmonicSpatialDerivative

/-!
# Genuine moving-diagonal differentiability of the Perron regular part

Original private PDELib R24 proofs by OpenAI Codex /spatial_r24.
The original field Hξ is evaluated at its moving centre, Hξ(ξ). Its derivative
contains both the actual centre variation and the actual spatial derivative.
The cross error is proved from the Poisson oscillation of the actual harmonic
first centre variation and the accepted uniform quadratic centre remainder.
No diagonal chain rule, mixed derivative, or derivative bound is assumed.
This does not yet identify a normalized Green Robin function or its Hessian.
Retain inherited PDELib/Mathlib authorship and personal research-use scope.
-/
noncomputable section
open Set Metric Real Filter Topology
namespace PDELibNextR24.HarmonicDiagonal
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open HarmonicSpatialDerivative

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The actual centre value used by the original matching-load formula. -/
def diagonal (D : Domain) (ξ : ℂ) : ℝ := regularLift D ξ ξ

theorem linearLift_bound {D : Domain} {d : ℝ} {ξ h z : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hz : z∈closure D.region) :
    |linearLift D ξ h z|≤(4/d)*‖h‖ := by
  rw [←centerDerivative_apply hd hsep h ⟨z,hz⟩]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans
    ((centerDerivative D hd hsep).le_of_opNorm_le (norm_centerDerivative_le hd hsep) h)

/-- The centre-linear harmonic field has quadratic error when its spatial
point moves by the same increment. This is derived from its true boundary norm. -/
theorem linearLift_moving_bound {D : Domain} {d r : ℝ} {ξ h : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hball : closedBall ξ r⊆D.region) (hh : ‖h‖≤r/2) :
    |linearLift D ξ h (ξ+h)-linearLift D ξ h ξ|≤(16/(r*d))*‖h‖^2 := by
  have H := harmonic_near_center hr
    ((lift_spec D (linearData_continuous hd hsep h)).1.mono
      (ball_subset_closedBall.trans hball))
    (fun z hz => linearLift_bound hd hsep (subset_closure (hball (sphere_subset_closedBall hz))))
    (show ‖(ξ+h)-ξ‖≤r/2 by simpa only [add_sub_cancel_left] using hh)
  simp only [add_sub_cancel_left] at H
  change |linearLift D ξ h (ξ+h)-linearLift D ξ h ξ|≤(4*((4/d)*‖h‖)/r)*‖h‖ at H
  convert H using 1; ring

/-- Uniform second-order control of the moving-parameter cross error. -/
theorem diagonal_cross_remainder {D : Domain} {d r : ℝ} {ξ h : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hball : closedBall ξ r⊆D.region) (hdh : ‖h‖≤d/8) (hrh : ‖h‖≤r/2) :
    |diagonal D (ξ+h)-regularLift D ξ (ξ+h)-linearLift D ξ h ξ|≤
      (38/d^2+16/(r*d))*‖h‖^2 := by
  have hx : ξ+h∈closure D.region := subset_closure (hball (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    linarith))
  have H := regularLift_center_remainder hd hsep hdh (ξ+h) hx
  have L := linearLift_moving_bound hd hsep hr hball hrh
  calc
    _ = |(regularLift D (ξ+h) (ξ+h)-regularLift D ξ (ξ+h)-linearLift D ξ h (ξ+h))+
      (linearLift D ξ h (ξ+h)-linearLift D ξ h ξ)| := by congr 1; unfold diagonal; ring
    _ ≤ |regularLift D (ξ+h) (ξ+h)-regularLift D ξ (ξ+h)-linearLift D ξ h (ξ+h)|+
      |linearLift D ξ h (ξ+h)-linearLift D ξ h ξ| := abs_add_le _ _
    _ ≤ (38/d^2)*‖h‖^2+(16/(r*d))*‖h‖^2 := add_le_add H L
    _ = _ := by ring

/-- The complete first diagonal variation: both centre and spatial terms. -/
def diagonalDerivative (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hξ : ξ∈D.region) : ℂ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨ξ,subset_closure hξ⟩).comp (centerDerivative D hd hsep)+
    fderiv ℝ (regularLift D ξ) ξ

theorem diagonalDerivative_apply {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hξ : ξ∈D.region) (h : ℂ) :
    diagonalDerivative D hd hsep hξ h=
      linearLift D ξ h ξ+fderiv ℝ (regularLift D ξ) ξ h := by
  change centerDerivative D hd hsep h ⟨ξ,subset_closure hξ⟩+_= _
  rw [centerDerivative_apply]
  rfl

/-- A genuine Fréchet derivative of the moving diagonal, proved from the
actual Perron remainder rather than postulating joint spatial regularity. -/
theorem diagonal_hasFDerivAt {D : Domain} {d r : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hball : closedBall ξ r⊆D.region) :
    HasFDerivAt (diagonal D)
      (diagonalDerivative D hd hsep (hball (mem_closedBall_self hr.le))) ξ := by
  have hξ := hball (mem_closedBall_self hr.le)
  have Hbase := ((regularLift_harmonic hd hsep).1 ξ hξ).1.differentiableAt (by norm_num)
  have Hbase' := hasFDerivAt_iff_isLittleO_nhds_zero.mp Hbase.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := 38/d^2+16/(r*d)
  have hC : 0≤C := by dsimp [C]; positivity
  have hsmall : 0<min (d/8) (min (r/2) ((ε/2)/(1+C))) := by positivity
  filter_upwards [Asymptotics.isLittleO_iff.mp Hbase' (half_pos hε),
    ball_mem_nhds (0:ℂ) hsmall] with h hb hh
  simp only [mem_ball,dist_zero_right] at hh
  have hdsmall : ‖h‖≤d/8 := (hh.trans_le (min_le_left _ _)).le
  have hrsmall : ‖h‖≤r/2 := (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hesmall : ‖h‖≤(ε/2)/(1+C) :=
    (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hCh : C*‖h‖≤ε/2 := by
    have H := (le_div_iff₀ (by positivity : 0<1+C)).mp hesmall
    nlinarith [norm_nonneg h]
  have hc := diagonal_cross_remainder hd hsep hr hball hdsmall hrsmall
  rw [Real.norm_eq_abs] at hb ⊢
  rw [diagonalDerivative_apply]
  calc
    _ = |(diagonal D (ξ+h)-regularLift D ξ (ξ+h)-linearLift D ξ h ξ)+
      (regularLift D ξ (ξ+h)-regularLift D ξ ξ-fderiv ℝ (regularLift D ξ) ξ h)| := by
        congr 1; unfold diagonal; ring
    _ ≤ |diagonal D (ξ+h)-regularLift D ξ (ξ+h)-linearLift D ξ h ξ|+
      |regularLift D ξ (ξ+h)-regularLift D ξ ξ-fderiv ℝ (regularLift D ξ) ξ h| := abs_add_le _ _
    _ ≤ C*‖h‖^2+(ε/2)*‖h‖ := add_le_add hc hb
    _ ≤ ε*‖h‖ := by nlinarith [mul_le_mul_of_nonneg_right hCh (norm_nonneg h)]

/-- Actual moving-diagonal differentiability on every regular planar domain. -/
theorem diagonal_differentiableOn (D : Domain) : DifferentiableOn ℝ (diagonal D) D.region := by
  intro ξ hξ
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.isOpen ξ hξ
  have hh : closedBall ξ (r/2)⊆D.region := by
    apply subset_trans _ hball
    exact closedBall_subset_ball (by linarith)
  exact (diagonal_hasFDerivAt hd hsep (half_pos hr) hh).differentiableAt.differentiableWithinAt

/-- The full diagonal derivative inherits explicit separation and interior-radius bounds. -/
theorem norm_diagonalDerivative_le {D : Domain} {d r R : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hball : closedBall ξ r⊆D.region)
    (houter : ∀x∈frontier D.region,‖x-ξ‖≤R) :
    ‖diagonalDerivative D hd hsep (hball (mem_closedBall_self hr.le))‖≤
      4/d+4*regularAmplitude d R/r := by
  have H := harmonic_fderiv_norm hr (regularAmplitude_nonneg d R)
    ((regularLift_harmonic hd hsep).mono (ball_subset_closedBall.trans hball))
    (fun x hx => regularLift_bound hd hsep houter x
      (subset_closure (hball (sphere_subset_closedBall hx))))
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have := regularAmplitude_nonneg d R
    positivity)
  intro h
  rw [diagonalDerivative_apply,Real.norm_eq_abs]
  calc
    _ ≤ |linearLift D ξ h ξ|+|fderiv ℝ (regularLift D ξ) ξ h| := abs_add_le _ _
    _ ≤ (4/d)*‖h‖+(4*regularAmplitude d R/r)*‖h‖ := add_le_add
      (linearLift_bound hd hsep (subset_closure (hball (mem_closedBall_self hr.le))))
      ((fderiv ℝ (regularLift D ξ) ξ).le_of_opNorm_le H h)
    _ = _ := by ring

/-- The original matched load varies with the actual moving centre value. -/
theorem matchingLoad_hasFDerivAt {D : Domain} {a d r : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hr : 0<r)
    (hball : closedBall ξ r⊆D.region) :
    HasFDerivAt (fun η => matchingLoad D a η)
      (-(matchingLoad D a ξ •
        diagonalDerivative D hd hsep (hball (mem_closedBall_self hr.le)))) ξ := by
  have H := (Real.hasDerivAt_exp (-diagonal D ξ)).comp_hasFDerivAt ξ
    (diagonal_hasFDerivAt hd hsep hr hball).neg
  have E := H.const_smul (8*a)
  convert E using 1
  · rfl
  · ext h
    simp [matchingLoad,diagonal,smul_eq_mul]
    ring

end PDELibNextR24.HarmonicDiagonal
