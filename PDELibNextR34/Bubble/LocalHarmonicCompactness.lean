import PDELibNextR7.Bubble.ProjectionResidualBounds
import PDELibNextR26.Bubble.PoissonPotentialCompact

/-!
# Interior compactness of genuinely harmonic bounded families

Original private PDELib R34 proofs by OpenAI Codex /compactness_recon_r34.
The local modulus is derived from the accepted Poisson-kernel oscillation
estimate, not assumed. Arzelà–Ascoli then gives compactness on every compact
subset of the open domain. Mathlib authors of harmonic and Ascoli theory,
and the inherited PDELib/DifferentialGeometry authors, retain their credits.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction Topology
namespace PDELibNextR34.LocalHarmonicCompactness
open PDELibNextR7.MovingProjection

/-- Restriction of a continuous-on-closure physical field to an interior set. -/
def onSet (D : Domain) {K : Set ℂ} (hKD : K ⊆ D.region) (u : ℂ → ℝ)
    (hu : ContinuousOn u (closure D.region)) : C(K,ℝ) :=
  ⟨fun x => u x, (hu.mono (hKD.trans subset_closure)).domRestrict⟩

@[simp] theorem onSet_apply (D : Domain) {K : Set ℂ} (hKD : K ⊆ D.region)
    (u : ℂ → ℝ) (hu : ContinuousOn u (closure D.region)) (x : K) :
    onSet D hKD u hu x = u x := rfl

/-- Interior equicontinuity follows from harmonicity and a state bound. -/
theorem equicontinuous (D : Domain) {K : Set ℂ} (hKD : K ⊆ D.region)
    {ι : Type*} (u : ι → ℂ → ℝ) (hu : ∀ i, HarmonicContOnCl (u i) D.region)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i x, x ∈ closure D.region → |u i x| ≤ M) :
    Equicontinuous (fun i (x : K) => u i x) := by
  intro y
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.isOpen y (hKD y.property)
  have hs : closedBall (y : ℂ) (r/2) ⊆ D.region :=
    (closedBall_subset_ball (by linarith : r/2 < r)).trans hball
  let C : ℝ := 4*M/(r/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨min (r/4) (ε/(C+1)), lt_min (by positivity) (by positivity), ?_⟩
  intro x hx i
  have hdist : ‖(x : ℂ)-(y : ℂ)‖ < min (r/4) (ε/(C+1)) := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using hx
  have hn := harmonic_near_center (by positivity : 0 < r/2)
    ((hu i).mono (ball_subset_closedBall.trans hs))
    (fun z hz => hb i z (subset_closure (hs (sphere_subset_closedBall hz))))
    (show ‖(x : ℂ)-(y : ℂ)‖ ≤ (r/2)/2 by
      have := (lt_min_iff.mp hdist).1; linarith)
  have hsmall : (C+1)*‖(x : ℂ)-(y : ℂ)‖ < ε := by
    have := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (lt_min_iff.mp hdist).2
    nlinarith
  calc
    dist (u i y) (u i x) = |u i x-u i y| := by rw [Real.dist_eq,abs_sub_comm]
    _ ≤ C*‖(x : ℂ)-(y : ℂ)‖ := hn
    _ ≤ (C+1)*‖(x : ℂ)-(y : ℂ)‖ := by nlinarith [norm_nonneg ((x : ℂ)-(y : ℂ))]
    _ < ε := hsmall

/-- No common modulus is an input: the harmonic PDE yields a compact closure
of the restricted family in the uniform topology. -/
theorem compact_closure_range (D : Domain) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D.region) {ι : Type*} (u : ι → ℂ → ℝ)
    (hu : ∀ i, HarmonicContOnCl (u i) D.region)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i x, x ∈ closure D.region → |u i x| ≤ M) :
    IsCompact (closure (range (fun i => onSet D hKD (u i) (hu i).2))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P : ι → C(K,ℝ) := fun i => onSet D hKD (u i) (hu i).2
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℝ
  let B := range (fun i => e (P i))
  have heq : Equicontinuous ((↑) : B → K → ℝ) := by
    have H := equicontinuous D hKD u hu hM hb
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (H x) ε hε] with y hy
    rintro ⟨g,i,rfl⟩
    exact hy i
  have hpoint : ∀ (g : K →ᵇ ℝ) (x : K), g ∈ B → g x ∈ closedBall (0 : ℝ) M := by
    rintro g x ⟨i,rfl⟩
    change dist (u i x) 0 ≤ M
    rw [Real.dist_eq,sub_zero]
    exact hb i x (subset_closure (hKD x.property))
  have hc := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℝ) M) (isCompact_closedBall _ _) B hpoint heq
  apply e.toHomeomorph.isCompact_image.mp
  rw [e.toHomeomorph.image_closure]
  convert hc using 1
  congr 1
  ext g
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨P i,⟨i,rfl⟩,rfl⟩

end PDELibNextR34.LocalHarmonicCompactness
