module

public import PDELib.Elliptic.MaximumPrinciple
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Tactic

/-! # Local harmonic comparison on bounded Euclidean domains

An upper semicontinuous function dominated by harmonic majorants on every
interior ball obeys comparison up to the boundary of every relatively compact
open set. An affine harmonic comparison function excludes interior maxima after
adding a small strictly convex quadratic perturbation. 
由局部调和比较推出有限维欧氏空间有界相对紧区域上的上界。
-/

@[expose] public noncomputable section
open Metric Set InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.HarmonicComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Comparison against arbitrary harmonic majorants on compactly contained balls. -/
def OnBalls (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ c : E, ∀ r : ℝ, 0 < r → closedBall c r ⊆ Ω →
    ∀ v : E → ℝ, HarmonicContOnCl v (ball c r) →
      (∀ z ∈ sphere c r, u z ≤ v z) → ∀ z ∈ closedBall c r, u z ≤ v z

private theorem linear_harmonic (L : E →L[ℝ] ℝ) (s : Set E) : HarmonicContOnCl L s := by
  refine ⟨fun x _ => ⟨L.contDiff.contDiffAt, ?_⟩, L.continuous.continuousOn⟩
  filter_upwards with y
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext fun _ => L.fderiv
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply, hL]

/-- Local harmonic comparison and a boundary bound entail domination on the
closed domain. No differentiability of the competitor is required. -/
theorem le_harmonic {Ω : Set E} (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    {u h : E → ℝ} (hu : UpperSemicontinuousOn u (closure Ω)) (hcmp : OnBalls Ω u)
    (hh : HarmonicContOnCl h Ω) (hb : ∀ x ∈ frontier Ω, u x ≤ h x) :
    ∀ x ∈ closure Ω, u x ≤ h x := by
  obtain ⟨R, hR, hbound⟩ := hc.isBounded.exists_pos_norm_le
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (R ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let F := fun y : E => u y - h y + δ * ‖y‖ ^ 2
  have hF : UpperSemicontinuousOn F (closure Ω) :=
    (hu.add hh.continuousOn.neg.upperSemicontinuousOn).add
      (continuousOn_const.mul (continuous_norm.pow 2).continuousOn).upperSemicontinuousOn
  obtain ⟨c, hc', hmax⟩ := hF.exists_isMaxOn ⟨x,hx⟩ hc
  have hfront : c ∈ frontier Ω := by
    refine ⟨hc', ?_⟩
    intro hi
    obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds (interior_subset hi))
    let r := t/2
    have hr : 0 < r := half_pos ht
    have hs : closedBall c r ⊆ Ω := (closedBall_subset_ball (half_lt_self ht)).trans hball
    let L := innerSL ℝ c
    let A : E → ℝ := fun z => (-2*δ) * L z + (F c + δ * (‖c‖^2-r^2))
    have hA : HarmonicContOnCl A (ball c r) :=
      ((linear_harmonic L _).const_smul (-2*δ)).add_const _
    have hcenter := hcmp c r hr hs (h+A) ((hh.mono (ball_subset_closedBall.trans hs)).add hA)
      (fun z hz => by
        have hmax' := hmax (subset_closure (hs (sphere_subset_closedBall hz)))
        have hn : ‖z-c‖ = r := by simpa only [dist_eq_norm] using mem_sphere.mp hz
        have he := norm_sub_sq_real z c
        rw [hn, real_inner_comm c z] at he
        change u z - h z + δ * ‖z‖^2 ≤ F c at hmax'
        change u z ≤ h z + ((-2*δ)*inner ℝ c z + (F c + δ*(‖c‖^2 - r^2)))
        nlinarith [congrArg (fun a : ℝ => δ*a) he])
      c (mem_closedBall_self hr.le)
    change u c ≤ h c + ((-2*δ)*inner ℝ c c + (F c + δ*(‖c‖^2-r^2))) at hcenter
    rw [real_inner_self_eq_norm_sq] at hcenter
    dsimp [F] at hcenter
    nlinarith [mul_pos hδ (sq_pos_of_pos hr)]
  have hcr : ‖c‖^2 ≤ R^2 := (sq_le_sq₀ (norm_nonneg c) hR.le).mpr (hbound c hc')
  have hpert : δ*‖c‖^2 ≤ ε := by
    have he : δ*(R^2+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hcr hδ.le]
  have hm := hmax hx
  change u x - h x + δ*‖x‖^2 ≤ u c - h c + δ*‖c‖^2 at hm
  linarith [hb c hfront, mul_nonneg hδ.le (sq_nonneg ‖x‖)]

variable [Nontrivial E]

/-- Classical subsolutions give local harmonic comparison on arbitrary domains. -/
theorem OnBalls.of_laplacian_nonneg {Ω : Set E} {u : E → ℝ}
    (hu : UpperSemicontinuousOn u Ω) (hd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hΔ : ∀ x ∈ Ω, 0 ≤ Laplacian.laplacian u x) : OnBalls Ω u := by
  intro c r hr hs h hh hb z hz
  have hcl := closure_ball c hr.ne'
  have hcmp := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
    (s := ball c r) (f := u-h) (C := 0) (hcl ▸ isCompact_closedBall c r)
    (by rw [hcl]; exact (hu.mono hs).add hh.continuousOn_ball.neg.upperSemicontinuousOn)
    (fun x hx => by
      rw [isOpen_ball.interior_eq] at hx
      exact (hd x (hs (ball_subset_closedBall hx))).sub (hh.1 x hx).1)
    (fun x hx => by
      rw [isOpen_ball.interior_eq] at hx
      have hΩ := hs (ball_subset_closedBall hx)
      rw [(hd x hΩ).laplacian_sub (hh.1 x hx).1, (hh.1 x hx).2.self_of_nhds, Pi.zero_apply, sub_zero]
      exact hΔ x hΩ)
    (fun x hx => sub_nonpos.mpr (hb x (by simpa [frontier_ball c hr.ne'] using hx)))
  exact sub_nonpos.mp (hcmp z (by rwa [hcl]))

end PDELib.Elliptic.HarmonicComparison
