module
public import PDELibNextR2.Elliptic.ConformalDirichlet
public import PDELibNextR4.Elliptic.DomainPerron

/-! # Dirichlet solution via a Riemann coordinate continuous on the closure
The coordinate map needs to be holomorphic only in the open domain. A separate
closure homeomorphism agrees with it there and determines the boundary trace. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace Filter
open scoped Topology
namespace PDELib.Elliptic.ClosureDiskCoordinate
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

private def fromSet {s : Set ℂ} (a : s → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ s then a ⟨z,h⟩ else 0

private theorem fromSet_mem {s : Set ℂ} (a : s → ℂ) {z : ℂ} (h : z ∈ s) :
    fromSet a z = a ⟨z,h⟩ := by simp [fromSet,h]

private theorem continuousOn_fromSet {s : Set ℂ} {a : s → ℂ} (ha : Continuous a) :
    ContinuousOn (fromSet a) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert ha using 1
  funext z
  exact fromSet_mem a z.property

/-- A Riemann coordinate on the open domain with a closure homeomorphism
matching it in the interior gives the classical solution by Poisson transport. -/
theorem solve_coordinate (f : OpenPartialHomeomorph ℂ ℂ) (ht : f.target = D)
    (hf : DifferentiableOn ℂ f f.source) (F : closure f.source ≃ₜ K)
    (he : ∀ z (hz : z ∈ f.source), (F ⟨z,subset_closure hz⟩ : ℂ) = f z)
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier f.source)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u f.source ∧ EqOn u g (frontier f.source) ∧
      EqOn (DomainPerron.envelope f.source g) u (closure f.source) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v f.source → EqOn v g (frontier f.source) →
        EqOn v u (closure f.source) := by
  let A := fromSet (fun z => (F z : ℂ))
  let B := fromSet (fun z => (F.symm z : ℂ))
  have hA : ContinuousOn A (closure f.source) := continuousOn_fromSet (continuous_subtype_val.comp F.continuous)
  have hB : ContinuousOn B K := continuousOn_fromSet (continuous_subtype_val.comp F.symm.continuous)
  have ha {z : ℂ} (hz : z ∈ closure f.source) : A z = (F ⟨z,hz⟩ : ℂ) := fromSet_mem _ hz
  have hb {z : ℂ} (hz : z ∈ K) : B z = (F.symm ⟨z,hz⟩ : ℂ) := fromSet_mem _ hz
  have hmapsA {z : ℂ} (hz : z ∈ closure f.source) : A z ∈ K := ha hz ▸ (F ⟨z,hz⟩).property
  have hmapsB {z : ℂ} (hz : z ∈ K) : B z ∈ closure f.source := hb hz ▸ (F.symm ⟨z,hz⟩).property
  have hAB {z : ℂ} (hz : z ∈ K) : A (B z) = z := by
    rw [hb hz,ha (F.symm ⟨z,hz⟩).property]
    exact congrArg Subtype.val (F.apply_symm_apply ⟨z,hz⟩)
  have hBA {z : ℂ} (hz : z ∈ closure f.source) : B (A z) = z := by
    rw [ha hz,hb (F ⟨z,hz⟩).property]
    exact congrArg Subtype.val (F.symm_apply_apply ⟨z,hz⟩)
  have heq {z : ℂ} (hz : z ∈ f.source) : A z = f z := (ha (subset_closure hz)).trans (he z hz)
  have hin {z : ℂ} (hz : z ∈ f.source) : A z ∈ D := by rw [heq hz,← ht]; exact f.map_source hz
  have hback {z : ℂ} (hz : z ∈ D) : B z ∈ f.source := by
    have hy : f.symm z ∈ f.source := f.map_target (ht ▸ hz)
    have hr : A (f.symm z) = z := (heq hy).trans (f.right_inv (ht ▸ hz))
    rw [← hr,hBA (subset_closure hy)]
    exact hy
  have hbdy {z : ℂ} (hz : z ∈ S) : B z ∈ frontier f.source := by
    rw [f.open_source.frontier_eq]
    refine ⟨hmapsB (sphere_subset_closedBall hz),fun hi => ?_⟩
    exact sphere_disjoint_ball.le_bot ⟨hz,hAB (sphere_subset_closedBall hz) ▸ hin hi⟩
  have hfwd {z : ℂ} (hz : z ∈ frontier f.source) : A z ∈ S := by
    rw [f.open_source.frontier_eq] at hz
    have hK := hmapsA hz.1
    have hn : A z ∉ D := fun hi => hz.2 (hBA hz.1 ▸ hback hi)
    exact mem_sphere.mpr ((mem_closedBall.mp hK).antisymm (not_lt.mp hn))
  let H := DiskDirichlet.solution (g ∘ B)
  have hH : HarmonicContOnCl H D := DiskDirichlet.classical_solution
    (hg.comp (hB.mono sphere_subset_closedBall) (fun _ hz => hbdy hz))
  have hsol : HarmonicContOnCl (H ∘ A) f.source := by
    refine ⟨?_,?_⟩
    · intro z hz
      have hlocal : (H ∘ f) =ᶠ[𝓝 z] (H ∘ A) := by
        filter_upwards [f.open_source.mem_nhds hz] with x hx
        exact congrArg H (heq hx).symm
      exact (harmonicAt_congr_nhds hlocal).mp (ConformalDirichlet.harmonic_comp
        (hH.1 _ (heq hz ▸ hin hz)) (hf.analyticAt (f.open_source.mem_nhds hz)))
    · exact hH.continuousOn_ball.comp hA (fun _ hx => hmapsA hx)
  have htrace : EqOn (H ∘ A) g (frontier f.source) := by
    intro z hz
    exact (DiskDirichlet.solution_boundary (g ∘ B) (hfwd hz)).trans
      (congrArg g (hBA (frontier_subset_closure hz)))
  have hc : IsCompact (closure f.source) := by
    have hj : B '' K = closure f.source := Subset.antisymm
      (image_subset_iff.mpr (fun _ hz => hmapsB hz)) (fun z hz => ⟨A z,hmapsA hz,hBA hz⟩)
    exact hj ▸ (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hB
  have henv := DomainPerron.envelope_eq f.open_source hc hsol htrace
  exact ⟨_,hsol,htrace,henv,fun _ hv hvt => (DomainPerron.envelope_eq f.open_source hc hv hvt).symm.trans henv⟩

end PDELib.Elliptic.ClosureDiskCoordinate
