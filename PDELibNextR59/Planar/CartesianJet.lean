import PDELibNextR59.Planar.RobinDerivative

/-! Private PDELib supplement to the planar Green calculation of Qing Guo and
Yixing Pu, arXiv:2612.03324. A Cartesian regular remainder differentiable near
the pole with a continuous derivative there produces its polar first jet.
Coordinates are relative to the centre, represented by the origin.
Original PDELib proof using Mathlib's derivative and real supremum. -/
noncomputable section
open Filter
open scoped Topology
open PDELibNextR59.Planar.LogPoleFlux
namespace PDELibNextR59.Planar.TranslationFlux

def polarPoint (r t : ℝ) : ℝ × ℝ := (r*Real.cos t, r*Real.sin t)

def Coordinate.basis (s : Coordinate) : ℝ × ℝ := if s then (0,1) else (1,0)

private theorem polar_dist (r t : ℝ) (hr : 0 < r) : dist (polarPoint r t) 0 ≤ r := by
  rw [dist_zero_right, polarPoint, Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  apply max_le
  · simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) hr.le
  · simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hr.le

/-- The rotated polar derivatives recover precisely the Cartesian derivative,
at each point of every circle of positive radius. -/
theorem jet_cartesian (s : Coordinate) (F : ℝ × ℝ → ℝ) (r t : ℝ) (hr : 0 < r)
    (hF : DifferentiableAt ℝ F (polarPoint r t)) :
    jet s.frame (fun x y => F (polarPoint x y)) r t = fderiv ℝ F (polarPoint r t) s.basis := by
  let D := fderiv ℝ F (polarPoint r t)
  let N : ℝ × ℝ := (Real.cos t,Real.sin t)
  let T : ℝ × ℝ := (-Real.sin t,Real.cos t)
  have dr : HasDerivAt (fun x => polarPoint x t) N r := by
    simpa [N, polarPoint, id_eq] using (((hasDerivAt_id r).mul_const (Real.cos t)).prodMk
      ((hasDerivAt_id r).mul_const (Real.sin t)))
  have dt : HasDerivAt (polarPoint r) (r • T) t := by
    change HasDerivAt (fun x => (r*Real.cos x,r*Real.sin x)) (r • T) t
    simpa [T] using (((Real.hasDerivAt_cos t).const_mul r).prodMk
      ((Real.hasDerivAt_sin t).const_mul r))
  have rd : radial (fun x y => F (polarPoint x y)) r t = D N :=
    (hF.hasFDerivAt.comp_hasDerivAt (f := fun x => polarPoint x t) r dr).deriv
  have ad : angular (fun x y => F (polarPoint x y)) r t = D (r • T) :=
    (hF.hasFDerivAt.comp_hasDerivAt (f := polarPoint r) t dt).deriv
  have basis : s.frame.normal t • N + s.frame.tangent t • T = s.basis := by
    cases s <;> ext <;> simp [Coordinate.frame, Coordinate.basis, xDir, yDir, N, T]
    all_goals first | linear_combination Real.cos_sq_add_sin_sq t | ring
  rw [jet, tangential, rd, ad, map_smul, smul_eq_mul,
    mul_div_cancel_left₀ _ hr.ne', ← basis, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Local Cartesian C¹ regularity suffices for the uniform jet used in the
translation flux limit, even when no quantitative modulus was supplied. -/
theorem hasJet_of_cartesian (s : Coordinate) (F : ℝ × ℝ → ℝ)
    (hD : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ F z)
    (hC : ContinuousAt (fderiv ℝ F) (0 : ℝ × ℝ)) :
    HasJet s.frame (fun r t => F (polarPoint r t)) (fderiv ℝ F 0 s.basis) := by
  let f (z : ℝ × ℝ) := fderiv ℝ F z s.basis
  have hc : ContinuousAt f 0 := hC.clm_apply continuousAt_const
  let e (r : ℝ) := ⨆ t : ℝ, |f (polarPoint r t) - f 0|
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, |f (polarPoint r t) - f 0| ≤ ε := by
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε he
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono inf_le_left] with r hr hs
    intro t
    simpa only [Real.dist_eq] using (hd ((polar_dist r t hr).trans_lt hs)).le
  have bound : ∀ᶠ r in 𝓝[>] (0:ℝ), BddAbove (Set.range (fun t => |f (polarPoint r t) - f 0|)) := by
    filter_upwards [small 1 zero_lt_one] with r hb
    exact ⟨1, Set.forall_mem_range.mpr hb⟩
  refine ⟨e, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [small (ε/2) (by positivity), bound] with r he hb
    have pos : 0 ≤ e r := (abs_nonneg _).trans (le_ciSup hb (0 : ℝ))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg pos]
    exact (ciSup_le he).trans_lt (by linarith)
  · obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hD
    filter_upwards [bound, self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono inf_le_left]
      with r hb hr hs
    intro t
    rw [jet_cartesian s F r t hr (hd ((polar_dist r t hr).trans_lt hs))]
    exact le_ciSup hb t

theorem hasJet_of_contDiffAt (s : Coordinate) (F : ℝ × ℝ → ℝ)
    (hF : ContDiffAt ℝ 1 F 0) :
    HasJet s.frame (fun r t => F (polarPoint r t)) (fderiv ℝ F 0 s.basis) :=
  hasJet_of_cartesian s F ((hF.eventually (by norm_num)).mono fun _ hz =>
    hz.differentiableAt (by norm_num)) (hF.continuousAt_fderiv (by norm_num))

end PDELibNextR59.Planar.TranslationFlux
