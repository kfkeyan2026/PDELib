import PDELibNextR7.Bubble.ProjectionEquation
import PDELibNextR4.Elliptic.AnnulusGeometry

/-!
# A moving-centre projection on a doubly connected physical domain
Original Lean implementation for private PDELib research. This uses the actual
annulus 1/2<|z|<1 and ALL centres on |ξ|=3/4. These examples exercise the
constructed harmonic solver and full Cartesian Poisson equation, not supplied
PDE solutions or an empty domain. They do not assert nonlinear gluing.
-/
noncomputable section
open Set Metric InnerProductSpace Real
namespace PDELibNextR7.MovingProjection
open PDELib.Elliptic DomainPerron

/-- The ordinary exterior-disk geometry supplies all regularity needed above. -/
def Domain.ofExteriorDisks (Ω : Set ℂ) (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (he : ∀ p ∈ frontier Ω, ∃ c : ℂ, ∃ r : ℝ,
      0<r ∧ Disjoint (ball c r) Ω ∧ ‖p-c‖=r) : Domain where
  region := Ω
  isOpen := ho
  compact := hc
  regular := by
    intro p hp
    obtain ⟨c,r,hr,hdis,ht⟩ := he p hp
    obtain ⟨a,ha,hs,hstrict⟩ := strict_exterior_ball hr hdis ht
    exact ⟨_,exterior_disk_barrier (half_pos hr) hs ha
      (fun z hz hne => hstrict z (frontier_subset_closure hz) hne)⟩

private theorem outer_disjoint {p : ℂ} (hp : ‖p‖=1) :
    Disjoint (ball ((2:ℝ) • p) 1) (ball (0:ℂ) 1) := by
  apply ball_disjoint_ball
  norm_num [dist_zero_right,hp]

private theorem annulus_exterior {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (p : ℂ) (hp : p ∈ frontier (AnnulusDirichlet.domain q)) :
    ∃ c : ℂ, ∃ r : ℝ, 0<r ∧ Disjoint (ball c r) (AnnulusDirichlet.domain q) ∧ ‖p-c‖=r := by
  rw [AnnulusDirichlet.frontier_domain hq hq1] at hp
  rcases hp with hp | hp
  · refine ⟨0,q,hq,?_,by simpa using hp⟩
    apply Set.disjoint_left.mpr
    intro z hz hzA
    exact (mem_ball_zero_iff.mp hz).not_gt hzA.1
  · refine ⟨(2:ℝ) • p,1,by norm_num,(outer_disjoint hp).mono_right ?_,?_⟩
    · exact fun z hz => mem_ball_zero_iff.mpr hz.2
    · rw [show p-(2:ℝ) • p = -p by module,norm_neg,hp]

/-- A genuine non-simply-connected domain with two boundary components. -/
def annulus : Domain := Domain.ofExteriorDisks (AnnulusDirichlet.domain (1/2))
  (AnnulusDirichlet.isOpen_domain _) (AnnulusDirichlet.isCompact_closure (by norm_num) (by norm_num))
  (annulus_exterior (by norm_num) (by norm_num))

theorem annulus_center_inside {ξ : ℂ} (hξ : ‖ξ‖=3/4) : ξ ∈ annulus.region := by
  change 1/2<‖ξ‖ ∧ ‖ξ‖<1
  rw [hξ]; norm_num

theorem annulus_center_separated {ξ : ℂ} (hξ : ‖ξ‖=3/4) :
    Separated annulus (1/4) ξ := by
  intro z hz
  change z ∈ frontier (AnnulusDirichlet.domain (1/2)) at hz
  rw [AnnulusDirichlet.frontier_domain (by norm_num) (by norm_num)] at hz
  have hnorm := abs_norm_sub_norm_le z ξ
  rcases hz with hz | hz
  · rw [hz,hξ] at hnorm
    norm_num at hnorm ⊢
    exact hnorm
  · rw [hz,hξ] at hnorm
    norm_num at hnorm ⊢
    exact hnorm

/-- Nonzero actual source at each moving centre, including its regular point. -/
theorem annulus_projected_center {a : ℝ} (ha : 0<a) {ξ : ℂ} (hξ : ‖ξ‖=3/4) :
    -Laplacian.laplacian (projected annulus a ξ) ξ = 8/a := by
  have H := projected_equation ha (by norm_num : (0:ℝ)<1/4)
    (annulus_center_separated hξ) (annulus_center_inside hξ)
  simpa [sqDist,pow_two,ha.ne',div_mul_eq_div_div] using H

/-- Zero on BOTH circles and uniformly bounded remainder on the whole annulus. -/
theorem annulus_projection_spec {a : ℝ} (ha : 0<a) {ξ : ℂ} (hξ : ‖ξ‖=3/4) :
    (∀ z ∈ frontier annulus.region, projected annulus a ξ z=0) ∧
    (∀ z ∈ closure annulus.region, 0≤error annulus a ξ z ∧ error annulus a ξ z≤32*a) ∧
    (∀ z ∈ annulus.region,
      -Laplacian.laplacian (projected annulus a ξ) z=8*a/(a+sqDist ξ z)^2) := by
  have hs := annulus_center_separated hξ
  refine ⟨projected_boundary ha.le (by norm_num) hs,?_,fun z hz => projected_equation ha (by norm_num) hs hz⟩
  intro z hz
  simpa only [show (2:ℝ)*a/(1/4)^2=32*a by ring] using
    (error_harmonic_bounds ha.le (by norm_num : (0:ℝ)<1/4) hs).2 z hz

/-- Distinct centres on the annulus share one scale-uniform error estimate. -/
theorem annulus_center_movement {a : ℝ} (ha : 0≤a) {ξ η : ℂ}
    (hξ : ‖ξ‖=3/4) (hη : ‖η‖=3/4) :
    ∀ z ∈ closure annulus.region,
      |error annulus a ξ z-error annulus a η z|≤256*a*‖ξ-η‖ := by
  have H := error_center_lipschitz ha (by norm_num : (0:ℝ)<1/4)
    (annulus_center_separated hξ) (annulus_center_separated hη)
  simpa only [show (4:ℝ)*a/(1/4)^3=256*a by ring] using H

end PDELibNextR7.MovingProjection
