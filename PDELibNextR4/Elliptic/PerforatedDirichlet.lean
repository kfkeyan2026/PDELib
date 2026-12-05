module
public import PDELibNextR4.Elliptic.PerronExteriorDirichlet

/-! # Disk domains with multiple circular holes
Finite intersections preserve the ordinary exterior-disk condition. The outer
disk and complements of closed disks both have explicit exterior disks. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace
namespace PDELib.Elliptic.DomainPerron

def ExteriorDiskCondition (Ω : Set ℂ) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Disjoint (ball c r) Ω ∧ ‖p-c‖ = r

theorem ExteriorDiskCondition.inter {A B : Set ℂ} (hA : ExteriorDiskCondition A)
    (hB : ExteriorDiskCondition B) : ExteriorDiskCondition (A ∩ B) := by
  intro p hp
  rcases frontier_inter_subset A B hp with ⟨h,_⟩ | ⟨_,h⟩
  · obtain ⟨c,r,hr,hd,ht⟩ := hA p h
    exact ⟨c,r,hr,hd.mono_right inter_subset_left,ht⟩
  · obtain ⟨c,r,hr,hd,ht⟩ := hB p h
    exact ⟨c,r,hr,hd.mono_right inter_subset_right,ht⟩

theorem exteriorDiskCondition_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ExteriorDiskCondition (ball c r) := by
  intro p hp
  rw [frontier_ball c hr.ne'] at hp
  have hpc : ‖p-c‖ = r := by simpa only [dist_eq_norm] using mem_sphere.mp hp
  let a := p+(p-c)
  have ha : a-c = (2:ℂ)*(p-c) := by dsimp [a]; ring
  have hd : dist a c = 2*r := by rw [dist_eq_norm,ha,norm_mul,hpc]; norm_num
  refine ⟨a,r,hr,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    have ht := dist_triangle a z c
    have h₁ : dist a z < r := by simpa only [dist_comm] using mem_ball.mp hz₁
    have h₂ := mem_ball.mp hz₂
    linarith
  · have he : p-a = -(p-c) := by dsimp [a]; ring
    rw [he,norm_neg,hpc]

theorem exteriorDiskCondition_compl_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ExteriorDiskCondition (closedBall c r)ᶜ := by
  intro p hp
  rw [frontier_compl,frontier_closedBall c hr.ne'] at hp
  exact ⟨c,r,hr,Set.disjoint_left.mpr (fun _ hz hn => hn (ball_subset_closedBall hz)),
    by simpa only [dist_eq_norm] using mem_sphere.mp hp⟩

/-- All positive-radius circular holes may be placed independently. The concrete
choice c=0, R=4, a=-1, b=1 and both hole radii 1/4 has three disjoint boundary
circles. -/
theorem solve_disk_two_holes (c a b : ℂ) {R r s : ℝ} (hR : 0 < R) (hr : 0 < r) (hs : 0 < s)
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier ((ball c R ∩ (closedBall a r)ᶜ) ∩ (closedBall b s)ᶜ))) :
    let Ω := (ball c R ∩ (closedBall a r)ᶜ) ∩ (closedBall b s)ᶜ
    ∃ u : ℂ → ℝ, HarmonicContOnCl u Ω ∧ EqOn u g (frontier Ω) ∧
      EqOn (envelope Ω g) u (closure Ω) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v Ω → EqOn v g (frontier Ω) → EqOn v u (closure Ω) := by
  dsimp only
  apply solve_exterior_disk_domain ((isOpen_ball.inter isClosed_closedBall.isOpen_compl).inter
    isClosed_closedBall.isOpen_compl) _ (((exteriorDiskCondition_ball c hR).inter
    (exteriorDiskCondition_compl_closedBall a hr)).inter (exteriorDiskCondition_compl_closedBall b hs)) hg
  exact (isCompact_closedBall c R).of_isClosed_subset isClosed_closure
    ((closure_mono (inter_subset_left.trans inter_subset_left)).trans (closure_ball c hR.ne').le)

end PDELib.Elliptic.DomainPerron
