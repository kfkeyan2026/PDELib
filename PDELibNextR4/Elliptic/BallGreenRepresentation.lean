module
public import PDELibNextR4.Elliptic.BallGreenIntegral
public import PDELibNextR4.Elliptic.LaplacianParameterIntegral
public import PDELib.Elliptic.MaximumPrinciple

/-! # The unit-ball Green solution operator

For compactly supported C² densities, the actual Lebesgue integral of the
physical Kelvin kernel is the unique interior classical solution, continuous
up to the unit sphere, of the zero-Dirichlet Poisson problem. -/
@[expose] public noncomputable section
open Set Metric MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.BallGreenRepresentation
open NewtonPotential BallGreenKernel BallGreenRegularPart
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- A compactly supported C² density produces a C² potential at every point of
the closed ball and solves the classical Poisson equation at each interior point. -/
theorem classical_solution (hd : 3 ≤ d) {f : X → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) :
    (∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 (potential f) x) ∧
      ∀ x ∈ ball (0:X) 1, -Laplacian.laplacian (potential f) x = f x := by
  let K := tsupport f
  let F := reflectionDensity f
  let H := reflectionPotential f
  have hK : IsCompact K := hc
  obtain ⟨U,hU,hcl,hF,hH,eqU⟩ := decomposition (by omega : 1 ≤ d) hf hc hs
  have he (x : X) (hx : x ∈ U) : potential f =ᶠ[𝓝 x] solution f - H := by
    filter_upwards [hU.mem_nhds hx] with y hy using eqU hy
  have hn := contDiff_solution (by omega : 1 ≤ d) hf hc
  have hr (x : X) (hx : x ∈ U) : ContDiffAt ℝ 2 H x := hH.contDiffAt (hU.mem_nhds hx)
  refine ⟨fun _ hx => smooth_closedBall (by omega) hf hc hs hx,?_⟩
  intro x hx
  have hcX := ball_subset_closedBall hx
  have hxU := hcl hcX
  have hzero : Laplacian.laplacian H x = 0 := by
    rw [show Laplacian.laplacian H x = _ from laplacian_setIntegral (μ := volume) hU hK hF hxU]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    have hh := harmonic_correction (mem_ball_zero_iff.mp (hs ha)) (mem_closedBall_zero_iff.mp hcX)
    have hfun : (fun y => F y a) = f a • correction a := by
      funext y
      simp only [F,reflectionDensity,regular_eq_correction,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [hfun,laplacian_smul _ hh.1,hh.2.self_of_nhds,Pi.zero_apply,smul_zero]
  rw [(laplacian_congr_nhds (he x hxU)).self_of_nhds,
    hn.contDiffAt.laplacian_sub (hr x hxU), hzero, sub_zero]
  exact neg_laplacian_solution hd hf hc x

/-- The represented classical solution also solves the distributional Dirichlet
problem against compactly supported interior C² tests. -/
theorem test_pairing (hd : 3 ≤ d) {f φ : X → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ ball 0 1) :
    (∫ x, potential f x * (-Laplacian.laplacian φ x)) = ∫ x, φ x * f x := by
  obtain ⟨hu,he⟩ := classical_solution hd hf hc hs
  have hIBP := PDELib.External.DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
    (μ := volume) hφ hcφ (fun x hx => hu x (ball_subset_closedBall (hsφ hx)))
  calc
    _ = -(∫ x, Laplacian.laplacian φ x • potential f x) := by
      simp only [smul_eq_mul,mul_neg,integral_neg,mul_comm]
    _ = -(∫ x, φ x • Laplacian.laplacian (potential f) x) := congrArg Neg.neg hIBP.symm
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport φ
      · simp only [smul_eq_mul,← mul_neg,he x (hsφ hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]

/-- A classical solution continuous on the closed ball and vanishing on the
sphere agrees everywhere on the closed ball with the explicit Green integral. -/
theorem unique (hd : 3 ≤ d) {f : X → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) {u : X → ℝ} (hu : ContinuousOn u (closedBall 0 1))
    (hi : ∀ x ∈ ball (0:X) 1, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ ball (0:X) 1, -Laplacian.laplacian u x = f x)
    (hb : ∀ x : X, ‖x‖ = 1 → u x = 0) :
    EqOn u (potential f) (closedBall 0 1) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hg,he⟩ := classical_solution hd hf hc hs
  have hgc : ContinuousOn (potential f) (closedBall 0 1) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  let w := u - potential f
  have hw : ContinuousOn w (closedBall 0 1) := hu.sub hgc
  have hwD (x : X) (hx : x ∈ ball (0:X) 1) : ContDiffAt ℝ 2 w x :=
    (hi x hx).sub (hg x (ball_subset_closedBall hx))
  have hwL (x : X) (hx : x ∈ ball (0:X) 1) : Laplacian.laplacian w x = 0 := by
    rw [show Laplacian.laplacian w x = _ from (hi x hx).laplacian_sub (hg x (ball_subset_closedBall hx))]
    linarith [hp x hx,he x hx]
  have hwB (x : X) (hx : x ∈ sphere (0:X) 1) : w x = 0 := by
    have hn : ‖x‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx
    simp only [w,Pi.sub_apply,hb x hn,boundary f hn,sub_self]
  have bound {v : X → ℝ} (hv : ContinuousOn v (closedBall 0 1))
      (hD : ∀ x ∈ ball (0:X) 1, ContDiffAt ℝ 2 v x)
      (hL : ∀ x ∈ ball (0:X) 1, Laplacian.laplacian v x = 0)
      (hB : ∀ x ∈ sphere (0:X) 1, v x = 0) : ∀ x ∈ closedBall (0:X) 1, v x ≤ 0 := by
    have heq := closure_ball (0:X) (by norm_num : (1:ℝ) ≠ 0)
    have hfr := frontier_ball (0:X) (by norm_num : (1:ℝ) ≠ 0)
    have hm := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
      (s := ball (0:X) 1) (C := 0) (by rw [heq]; exact isCompact_closedBall _ _)
      (by rw [heq]; exact hv.upperSemicontinuousOn)
      (by rw [isOpen_ball.interior_eq]; exact hD)
      (by rw [isOpen_ball.interior_eq]; exact fun x hx => (hL x hx).symm.le)
      (by rw [hfr]; exact fun x hx => (hB x hx).le)
    simpa only [heq] using hm
  have h₁ := bound hw hwD hwL hwB
  have h₂ := bound hw.neg (fun x hx => (hwD x hx).neg)
    (fun x hx => by simp only [laplacian_neg,Pi.neg_apply,hwL x hx,neg_zero])
    (fun x hx => by simp only [Pi.neg_apply,hwB x hx,neg_zero])
  intro x hx
  exact sub_eq_zero.mp (le_antisymm (h₁ x hx) (neg_nonpos.mp (h₂ x hx)))

end PDELib.Elliptic.BallGreenRepresentation
