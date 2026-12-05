import PDELibNextR59.Coupled.Synchronization
import PDELibNextR24.Bubble.GeneralDomainPoissonBounds

/-!
# Uniform transverse control from the two original equations

Original private PDELib research proof, prepared with OpenAI Codex. The
quadratic barrier and its constant planar Laplacian are reused from the
attributed PDELib R24 Poisson module. The sign estimate below comes from
subtracting the nonlinear equations. It requires only a monotone reaction
and does not require a Lipschitz constant or a bound on the peak height.
-/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PDELibNextR59.Coupled.TransverseBarrier
open Synchronization
open PDELibNextR24.GeneralDomainPoisson (barrier barrier_smooth barrier_laplacian)

/-- Strict forcing margin used before passing to the endpoint. -/
private theorem upper_strict {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ R K : ℝ}
    {u v f h : ℂ → ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hgeo : ∀ x ∈ closure Ω, ‖x‖ ≤ R)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f h) (hg : Monotone g) (hℓ : 0 ≤ ℓ)
    (hab : 1 ≤ a+b) (hf : ∀ x ∈ Ω, f x-h x < K)
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x-v x ≤ barrier R K x := by
  have hbar (x : ℂ) (hx : x ∈ closure Ω) : 0 ≤ barrier R K x := by
    have hs := (sq_le_sq₀ (norm_nonneg x) hR).mpr (hgeo x hx)
    exact mul_nonneg (div_nonneg hK (by norm_num)) (sub_nonneg.mpr hs)
  let w : ℂ → ℝ := (u-v)-barrier R K
  have hb := barrier_smooth R K
  have hw : ContinuousOn w (closure Ω) := (hu.sub hv).sub hb.continuous.continuousOn
  intro x hx
  by_contra hbad
  have hxpos : 0 < w x := sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨y, hy, hm⟩ := hw.upperSemicontinuousOn.exists_isMaxOn ⟨x, hx⟩ hc
  have hyp : 0 < w y := hxpos.trans_le (hm hx)
  have hyΩ : y ∈ Ω := by
    by_contra hnot
    have hyf : y ∈ frontier Ω := ⟨hy, by simpa only [ho.interior_eq] using hnot⟩
    change 0 < u y-v y-barrier R K y at hyp
    linarith only [hyp, hbd y hyf, hbar y hy]
  have hm' : IsLocalMax w y := by
    filter_upwards [ho.mem_nhds hyΩ] with z hz
    exact hm (subset_closure hz)
  have d : ContDiffAt ℝ 2 (u-v) y := (du y hyΩ).sub (dv y hyΩ)
  have hmax := PDELib.Elliptic.MaximumPrinciple.laplacian_nonpos_of_localMax
    (d.sub hb.contDiffAt) hm'
  change Laplacian.laplacian ((u-v)-barrier R K) y ≤ 0 at hmax
  rw [d.laplacian_sub hb.contDiffAt, barrier_laplacian,
    difference_equation H hyΩ (du y hyΩ) (dv y hyΩ)] at hmax
  change 0 < u y-v y-barrier R K y at hyp
  have hvu : v y ≤ u y := by linarith only [hyp, hbar y hy]
  have hr := mul_nonneg (mul_nonneg hℓ (sub_nonneg.mpr hab)) (sub_nonneg.mpr (hg hvu))
  linarith only [hmax, hr, hf y hyΩ]

/-- Pointwise transverse control with a constant independent of the load,
nonlinearity slope, solution amplitude and concentration scale. -/
theorem transverse_bound {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ R M : ℝ}
    {u v f h : ℂ → ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hgeo : ∀ x ∈ closure Ω, ‖x‖ ≤ R)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f h) (hg : Monotone g) (hℓ : 0 ≤ ℓ)
    (hab : 1 ≤ a+b) (hres : ∀ x ∈ Ω, |f x-h x| ≤ M)
    (hbd : ∀ x ∈ frontier Ω, u x = v x) :
    ∀ x ∈ closure Ω, |u x-v x| ≤ M/4*(R^2-‖x‖^2) := by
  have Hswap : RowsOn Ω g b a ℓ v u h f := ⟨H.2, H.1⟩
  intro x hx
  have hlim : Tendsto (fun t : ℝ => barrier R (M+t) x) (𝓝[>] (0:ℝ))
      (𝓝 (barrier R M x)) := by
    have hcont : ContinuousAt (fun t : ℝ => barrier R (M+t) x) 0 := by
      unfold barrier
      fun_prop
    simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hp := upper_strict ho hc hR (add_nonneg hM ht'.le) hgeo hu hv du dv H hg hℓ hab
    (fun y hy => lt_of_le_of_lt ((abs_le.mp (hres y hy)).2) (by linarith : M < M+t))
    (fun y hy => (hbd y hy).le) x hx
  have hn := upper_strict ho hc hR (add_nonneg hM ht'.le) hgeo hv hu dv du Hswap hg hℓ
    (by linarith : 1 ≤ b+a)
    (fun y hy => by linarith only [(abs_le.mp (hres y hy)).1, ht'])
    (fun y hy => (hbd y hy).symm.le) x hx
  exact abs_le.mpr ⟨by linarith only [hn], hp⟩

/-- The absolute estimate at zero residual also forces synchronization for
nondifferentiable monotone reactions, without requiring a positive load. -/
theorem synchronized_of_monotone {Ω : Set ℂ} {g : ℝ → ℝ} {a b ℓ : ℝ}
    {u v f : ℂ → ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (du : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (dv : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (H : RowsOn Ω g a b ℓ u v f f) (hg : Monotone g) (hℓ : 0 ≤ ℓ)
    (hab : 1 ≤ a+b) (hbd : ∀ x ∈ frontier Ω, u x = v x) :
    EqOn u v (closure Ω) := by
  obtain ⟨R, hR, hgeo⟩ := hc.isBounded.exists_pos_norm_le
  have h := transverse_bound (M := 0) ho hc hR.le le_rfl hgeo hu hv du dv H hg hℓ hab
    (fun _ _ => by simp) hbd
  intro x hx
  have hz : |u x-v x| ≤ 0 := by simpa only [zero_div, zero_mul] using h x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end PDELibNextR59.Coupled.TransverseBarrier
