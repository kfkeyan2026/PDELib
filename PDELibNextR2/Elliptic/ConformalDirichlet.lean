module
public import PDELib.Elliptic.DiskDirichlet
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Planar Dirichlet problem in conformal coordinates
Continuous boundary traces extend harmonically to the image of the disk under an
open partial homeomorphism analytic in both directions in the interior. The
closed disk must lie in the coordinate neighborhood. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace Filter
open scoped Topology
namespace PDELib.Elliptic.ConformalDirichlet
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- Conformal invariance of planar scalar harmonicity, by local analytic primitives. -/
theorem harmonic_comp {u : ℂ → ℝ} {a : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (a z)) (ha : AnalyticAt ℂ a z) : HarmonicAt (u ∘ a) z := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f := u)) (a z) hu
  obtain ⟨F,hF,heq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy => hs hy)
  have he : (fun x => (F (a x)).re) =ᶠ[𝓝 z] u ∘ a :=
    (ha.continuousAt.tendsto.eventually (ball_mem_nhds (a z) hr)).mono fun _ hx => heq hx
  exact (harmonicAt_congr_nhds he).mp (((hF _ (mem_ball_self hr)).comp ha).harmonicAt_re)

variable (e : OpenPartialHomeomorph ℂ ℂ)
abbrev domain : Set ℂ := e '' D

theorem isOpen_domain (hK : K ⊆ e.source) : IsOpen (domain e) :=
  e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hK)

theorem closure_domain (hK : K ⊆ e.source) : closure (domain e) = e '' K := by
  have h : ContinuousOn e K := e.continuousOn.mono hK
  apply le_antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn h).isClosed)
  have hc : ContinuousOn e (closure D) := by rwa [closure_ball _ one_ne_zero]
  simpa only [closure_ball _ one_ne_zero] using hc.image_closure

theorem frontier_domain (hK : K ⊆ e.source) : frontier (domain e) = e '' S := by
  rw [(isOpen_domain e hK).frontier_eq,closure_domain e hK]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,?_,rfl⟩
    rw [← closedBall_sdiff_ball]
    exact ⟨hx, fun hi => hy ⟨x,hi,rfl⟩⟩
  · rintro ⟨x,hx,rfl⟩
    have hxc := sphere_subset_closedBall hx
    refine ⟨⟨x,hxc,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    have he' : y = x := e.injOn (hK (ball_subset_closedBall hy)) (hK hxc) he
    exact sphere_disjoint_ball.le_bot ⟨hx,he' ▸ hy⟩

private theorem inverse_maps {A : Set ℂ} (h : A ⊆ e.source) : MapsTo e.symm (e '' A) A := by
  rintro _ ⟨x,hx,rfl⟩
  simpa only [e.left_inv (h hx)] using hx

/-- Construct the solution by the Poisson integral of the pulled-back trace. -/
def extension (g : ℂ → ℝ) : ℂ → ℝ := DiskDirichlet.solution (g ∘ e) ∘ e.symm

/-- Every continuous boundary datum on the curved domain has a unique
classical harmonic solution continuous up to its actual topological frontier. -/
theorem solve (hK : K ⊆ e.source) (he : AnalyticOnNhd ℂ e D)
    (hinv : AnalyticOnNhd ℂ e.symm (domain e)) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier (domain e))) :
    HarmonicContOnCl (extension e g) (domain e) ∧ EqOn (extension e g) g (frontier (domain e)) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v (domain e) → EqOn v g (frontier (domain e)) →
        EqOn v (extension e g) (closure (domain e)) := by
  have hB (x : ℂ) (hx : x ∈ S) : e x ∈ frontier (domain e) := (frontier_domain e hK).symm ▸ mem_image_of_mem _ hx
  have hb : ContinuousOn (g ∘ e) S := hg.comp (e.continuousOn.mono (sphere_subset_closedBall.trans hK)) hB
  have hsol := DiskDirichlet.classical_solution hb
  have htarget : e '' K ⊆ e.target := image_subset_iff.mpr fun x hx => e.map_source (hK hx)
  have hback := inverse_maps e hK
  refine ⟨⟨fun x hx => harmonic_comp (hsol.1 _ (inverse_maps e (ball_subset_closedBall.trans hK) hx)) (hinv x hx),?_⟩,?_,?_⟩
  · rw [closure_domain e hK]
    exact hsol.continuousOn_ball.comp (e.symm.continuousOn.mono htarget) hback
  · rw [frontier_domain e hK]
    rintro _ ⟨x,hx,rfl⟩
    unfold extension
    rw [Function.comp_apply,e.left_inv (hK (sphere_subset_closedBall hx))]
    exact DiskDirichlet.solution_boundary _ hx
  · intro v hv hvb
    have hV : HarmonicContOnCl (v ∘ e) D := by
      refine ⟨fun x hx => harmonic_comp (hv.1 _ (mem_image_of_mem _ hx)) (he x hx),?_⟩
      rw [closure_ball _ one_ne_zero]
      apply hv.continuousOn.comp (e.continuousOn.mono hK)
      intro x hx
      rw [closure_domain e hK]
      exact mem_image_of_mem _ hx
    have hEq := DiskDirichlet.eqOn_solution (g := g ∘ e) hV (fun x hx => hvb (hB x hx))
    rw [closure_domain e hK]
    rintro _ ⟨x,hx,rfl⟩
    unfold extension
    rw [Function.comp_apply,e.left_inv (hK hx)]
    exact hEq hx

end PDELib.Elliptic.ConformalDirichlet
