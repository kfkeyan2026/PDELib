import PDELibNextR25.Bubble.HarmonicJointRegularity
import PDELibNextR25.Bubble.PlanarGreenRobin

/-!
# Actual moving-diagonal C² and the four-block Hessian

Original private PDELib R25 proofs by OpenAI Codex /diagonal_r25. Joint C² is
proved from the actual harmonic family, then restricted to the moving diagonal.
Both centre and spatial terms are differentiated. The normalized Robin transfer
uses the proved Perron Green bridge, with convention G = Γ-H for -Δ.
Preserve inherited authors and the personal research-use scope.
-/
noncomputable section
open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace PDELibNextR25.HarmonicDiagonalC2
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR23.HarmonicCenterC2
open PDELibNextR24.HarmonicDiagonal PDELibNextR24.HarmonicSpatialDerivative
open HarmonicSpatialSecond HarmonicJointRegularity

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (ℂ →L[ℝ] C(closure D.region,ℝ)) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (ℂ →L[ℝ] C(closure D.region,ℝ)) := inferInstance

/-- The closure-data Perron evaluation reproduces the actual harmonic field. -/
theorem closureField_eq_of_harmonic (D : Domain) {f : ℂ → ℝ}
    (hf : HarmonicContOnCl f D.region) (F : C(closure D.region,ℝ))
    (hF : ∀x : closure D.region,F x=f x) {z : ℂ} (hz : z∈closure D.region) :
    closureField D F z=f z := by
  exact PDELib.Elliptic.DomainPerron.envelope_eq D.isOpen D.compact hf
    (g := boundaryData D (boundaryTrace D F)) (fun x hx => by
      rw [show boundaryData D (boundaryTrace D F) x=
        F ⟨x,frontier_subset_closure hx⟩ from boundaryData_apply D _ ⟨x,hx⟩]
      exact (hF ⟨x,frontier_subset_closure hx⟩).symm) hz

theorem closureField_regularFunction {D : Domain} {ξ z : ℂ}
    (hξ : ξ∈D.region) (hz : z∈closure D.region) :
    closureField D (regularFunction D ξ) z=regularLift D ξ z := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  exact closureField_eq_of_harmonic D (regularLift_harmonic hd hsep)
    (regularFunction D ξ) (regularFunction_apply hd hsep) hz

/-- Genuine C² jointly in the actual pole and spatial point. -/
theorem regularLift_joint_contDiffOn_two (D : Domain) :
    ContDiffOn ℝ 2 (fun q : ℂ × ℂ => regularLift D q.1 q.2) (D.region ×ˢ D.region) := by
  apply (value_joint_contDiffOn_two D.isOpen (regularFunction_contDiffOn_two D)).congr
  intro q hq
  exact (closureField_regularFunction hq.1 (subset_closure hq.2)).symm

/-- Genuine C² of the actual moving diagonal on the original planar domain. -/
theorem diagonal_contDiffOn_two (D : Domain) : ContDiffOn ℝ 2 (diagonal D) D.region := by
  exact (regularLift_joint_contDiffOn_two D).comp (f := fun q : ℂ => (q,q))
    (contDiffOn_id.prodMk contDiffOn_id) (fun _ h => ⟨h,h⟩)

theorem matchingLoad_contDiffOn_two (D : Domain) (a : ℝ) :
    ContDiffOn ℝ 2 (matchingLoad D a) D.region :=
  ((diagonal_contDiffOn_two D).neg.exp).const_smul (8*a)

/-- C² of the normalized Robin function of the actual unit-mass Dirichlet Green field. -/
theorem robin_contDiffOn_two (D : Domain) :
    ContDiffOn ℝ 2 (PlanarGreenRobin.robin D) D.region :=
  (diagonal_contDiffOn_two D).neg.div_const (8*Real.pi)

/-- Restriction of a genuine C² Perron family to the moving diagonal. -/
theorem family_diagonal_contDiffOn_two {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    (hF : ContDiffOn ℝ 2 F D.region) :
    ContDiffOn ℝ 2 (fun p => value D F p p) D.region :=
  (value_joint_contDiffOn_two D.isOpen hF).comp
    (contDiffOn_id.prodMk contDiffOn_id) (fun _ h => ⟨h,h⟩)

theorem family_diagonal_fderiv_apply {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    (hF : ContDiffOn ℝ 1 F D.region) {p : ℂ} (hp : p∈D.region) (h : ℂ) :
    fderiv ℝ (fun q => value D F q q) p h=
      value D (fun q => fderiv ℝ F q h) p p+first D F p p h := by
  have H := (value_joint_hasFDerivAt D.isOpen hF hp hp).comp p (f := fun q : ℂ => (q,q))
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_id p))
  simp only [Function.comp_def] at H
  rw [H.fderiv]
  change parameterValue D F p p h+first D F p p h=_
  rw [parameterValue_apply
    ((hF.differentiableOn (by norm_num) p hp).differentiableAt (D.isOpen.mem_nhds hp)) hp]

/-- Actual second diagonal derivative: centre-centre, space-centre,
centre-space and space-space, each from the true Perron field. -/
theorem family_diagonal_hessian {D : Domain} {F : ℂ → C(closure D.region,ℝ)}
    (hF : ContDiffOn ℝ 2 F D.region) {p : ℂ} (hp : p∈D.region) (k h : ℂ) :
    fderiv ℝ (fderiv ℝ (fun q => value D F q q)) p k h=
      value D (fun q => fderiv ℝ (fun t => fderiv ℝ F t h) q k) p p+
      first D (fun q => fderiv ℝ F q h) p p k+
      first D (fun q => fderiv ℝ F q k) p p h+second D F p p k h := by
  have hF1 : ContDiffOn ℝ 1 F D.region := hF.of_le (by norm_num)
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) D.region :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mp
      (show ContDiffOn ℝ ((1:ℕ∞ω)+1) F D.region from hF)).2.2
  have hFh : ContDiffOn ℝ 1 (fun q => fderiv ℝ F q h) D.region :=
    hDF.clm_apply contDiffOn_const
  have A := (value_joint_hasFDerivAt D.isOpen hFh hp hp).comp p (f := fun q : ℂ => (q,q))
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_id p))
  have B := ((first_joint_hasFDerivAt D.isOpen hF1 hp hp).comp p (f := fun q : ℂ => (q,q))
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_id p))).clm_apply
      (hasFDerivAt_const h p)
  simp only [Function.comp_def] at A B
  have E : (fun q => fderiv ℝ (fun t => value D F t t) q h) =ᶠ[𝓝 p]
      (fun q => value D (fun t => fderiv ℝ F t h) q q+first D F q q h) := by
    filter_upwards [D.isOpen.mem_nhds hp] with q hq
    exact family_diagonal_fderiv_apply hF1 hq h
  have hdd : DifferentiableAt ℝ (fderiv ℝ (fun q => value D F q q)) p :=
    (((contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mp
      (show ContDiffOn ℝ ((1:ℕ∞ω)+1) (fun q => value D F q q) D.region from
        family_diagonal_contDiffOn_two hF)).2.2.differentiableOn (by norm_num) p hp).differentiableAt
      (D.isOpen.mem_nhds hp)
  have C := (hdd.hasFDerivAt.clm_apply (hasFDerivAt_const h p)).fderiv
  have Q := congrArg (fun L : ℂ →L[ℝ] ℝ => L k) (E.fderiv_eq.trans (A.add B).fderiv)
  have Ch := congrArg (fun L : ℂ →L[ℝ] ℝ => L k) C
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coprod_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at Q Ch
  rw [Ch] at Q
  rw [parameterValue_apply
    ((hFh.differentiableOn (by norm_num) p hp).differentiableAt (D.isOpen.mem_nhds hp)) hp,
    parameterFirst_apply
    ((hF1.differentiableOn (by norm_num) p hp).differentiableAt (D.isOpen.mem_nhds hp)) hp] at Q
  simpa only [add_assoc] using Q


/-- Applying the Perron solver twice reproduces its actual harmonic output. -/
theorem closureField_operator (D : Domain) (g : C(frontier D.region,ℝ))
    (z : closure D.region) : closureField D (operator D g) z=(operator D g) z :=
  closureField_eq_of_harmonic D (field_harmonic D g) (operator D g) (fun _ => rfl) z.property

/-- The actual centre derivative is its harmonic directional lift, including space dependence. -/
theorem closureField_actualFirst {D : Domain} {ξ z : ℂ} (hξ : ξ∈D.region)
    (h : ℂ) (hz : z∈closure D.region) :
    closureField D (fderiv ℝ (regularFunction D) ξ h) z=linearLift D ξ h z := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  rw [(regularFunction_hasFDerivAt hd hsep).fderiv]
  exact closureField_eq_of_harmonic D (lift_spec D (linearData_continuous hd hsep h)).1
    (centerDerivative D hd hsep h) (centerDerivative_apply hd hsep h) hz

/-- Full actual Hessian of the original moving diagonal. Both mixed blocks are
present; no symmetry of the Green kernel or conditional Hessian is assumed. -/
theorem diagonal_hessian {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) (k h : ℂ) :
    fderiv ℝ (fderiv ℝ (diagonal D)) ξ k h=
      (fderiv ℝ (fderiv ℝ (regularFunction D)) ξ k h) ⟨ξ,subset_closure hξ⟩+
      fderiv ℝ (linearLift D ξ h) ξ k+
      fderiv ℝ (linearLift D ξ k) ξ h+
      fderiv ℝ (fderiv ℝ (regularLift D ξ)) ξ k h := by
  have H := family_diagonal_hessian (regularFunction_contDiffOn_two D) hξ k h
  have E : (fun q => value D (regularFunction D) q q) =ᶠ[𝓝 ξ] diagonal D := by
    filter_upwards [D.isOpen.mem_nhds hξ] with q hq
    exact closureField_regularFunction hq (subset_closure hq)
  rw [E.fderiv.fderiv_eq] at H
  have DD : fderiv ℝ (fun t => fderiv ℝ (regularFunction D) t h) ξ k=
      fderiv ℝ (fderiv ℝ (regularFunction D)) ξ k h := by
    have A := (((actualFirst_contDiffOn D).differentiableOn (by norm_num) ξ hξ).differentiableAt
      (D.isOpen.mem_nhds hξ)).hasFDerivAt.clm_apply (hasFDerivAt_const h ξ)
    have B := congrArg (fun L : ℂ →L[ℝ] C(closure D.region,ℝ) => L k) A.fderiv
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] using B
  have HH (v : ℂ) : closureField D (fderiv ℝ (regularFunction D) ξ v) =ᶠ[𝓝 ξ]
      linearLift D ξ v := by
    filter_upwards [D.isOpen.mem_nhds hξ] with z hz
    exact closureField_actualFirst hξ v (subset_closure hz)
  have EE : closureField D (regularFunction D ξ) =ᶠ[𝓝 ξ] regularLift D ξ := by
    filter_upwards [D.isOpen.mem_nhds hξ] with z hz
    exact closureField_regularFunction hξ (subset_closure hz)
  change fderiv ℝ (fderiv ℝ (diagonal D)) ξ k h=
    closureField D (fderiv ℝ (fun t => fderiv ℝ (regularFunction D) t h) ξ k) ξ+
    fderiv ℝ (closureField D (fderiv ℝ (regularFunction D) ξ h)) ξ k+
    fderiv ℝ (closureField D (fderiv ℝ (regularFunction D) ξ k)) ξ h+
    fderiv ℝ (fderiv ℝ (closureField D (regularFunction D ξ))) ξ k h at H
  rw [DD,(HH h).fderiv_eq,(HH k).fderiv_eq,EE.fderiv.fderiv_eq] at H
  have CC : closureField D (fderiv ℝ (fderiv ℝ (regularFunction D)) ξ k h) ξ=
      (fderiv ℝ (fderiv ℝ (regularFunction D)) ξ k h) ⟨ξ,subset_closure hξ⟩ := by
    rw [actualSecond_apply D ⟨ξ,hξ⟩]
    exact closureField_operator D _ ⟨ξ,subset_closure hξ⟩
  rwa [CC] at H

/-- Full diagonal Hessian continuity in operator norm. -/
theorem diagonal_hessian_continuousOn (D : Domain) :
    ContinuousOn (fderiv ℝ (fderiv ℝ (diagonal D))) D.region := by
  have H : ContDiffOn ℝ 1 (fderiv ℝ (diagonal D)) D.region :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mp
      (show ContDiffOn ℝ ((1:ℕ∞ω)+1) (diagonal D) D.region from diagonal_contDiffOn_two D)).2.2
  exact ((contDiffOn_succ_iff_fderiv_of_isOpen D.isOpen).mp
    (show ContDiffOn ℝ ((0:ℕ∞ω)+1) (fderiv ℝ (diagonal D)) D.region from H)).2.2.continuousOn

theorem diagonal_hessian_symmetric {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) (k h : ℂ) :
    fderiv ℝ (fderiv ℝ (diagonal D)) ξ k h=fderiv ℝ (fderiv ℝ (diagonal D)) ξ h k :=
  ((diagonal_contDiffOn_two D ξ hξ).contDiffAt (D.isOpen.mem_nhds hξ)).isSymmSndFDerivAt
    (by norm_num) k h

/-- Exact scaling of the true normalized Robin Hessian, with sign and planar mass fixed. -/
theorem robin_hessian_scale (D : Domain) (ξ k h : ℂ) :
    fderiv ℝ (fderiv ℝ (PlanarGreenRobin.robin D)) ξ k h=
      (-(8*Real.pi)⁻¹)*(fderiv ℝ (fderiv ℝ (diagonal D)) ξ k h) := by
  have E : PlanarGreenRobin.robin D=(-(8*Real.pi)⁻¹) • diagonal D := by
    funext x
    rw [PlanarGreenRobin.robin_eq_diagonal]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [E,fderiv_const_smul_field]
  have H := fderiv_const_smul_field (𝕜 := ℝ)
    (f := fderiv ℝ (diagonal D)) (-(8*Real.pi)⁻¹)
  exact congrArg (fun A : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) => A ξ k h) H

/-- Explicit actual four-block Robin Hessian, available on every domain interior. -/
theorem robin_hessian {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) (k h : ℂ) :
    fderiv ℝ (fderiv ℝ (PlanarGreenRobin.robin D)) ξ k h=
      (-(8*Real.pi)⁻¹)*(
      (fderiv ℝ (fderiv ℝ (regularFunction D)) ξ k h) ⟨ξ,subset_closure hξ⟩+
      fderiv ℝ (linearLift D ξ h) ξ k+
      fderiv ℝ (linearLift D ξ k) ξ h+
      fderiv ℝ (fderiv ℝ (regularLift D ξ)) ξ k h) := by
  rw [robin_hessian_scale,diagonal_hessian hξ]

end PDELibNextR25.HarmonicDiagonalC2

