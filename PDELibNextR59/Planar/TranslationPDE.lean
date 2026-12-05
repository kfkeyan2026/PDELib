import PDELibNextR59.Planar.TranslationFlux
import PDELibNextR59.Planar.GreenMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Private PDELib supplement to Proposition 2.8 of Qing Guo and Yixing Pu,
arXiv:2612.03324. The actual two finite-exponent PDE translation identities
are passed to their Green limits on an arbitrary fixed interior circle.
Credit for the divergence theorem is recorded in CenteredGreenDisk.
Mathlib supplies dominated convergence and real calculus. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
open PlanarLE.LocalDisk PlanarLE.Prop28 PlanarLE.Prop28.DiskEnergy
open PDELibNextR59.Planar.LogPoleFlux
open PDELibNextR59.Planar.PohozaevMass
namespace PDELibNextR59.Planar.TranslationFlux

/-- False and true choose the first and second Cartesian axes respectively. -/
abbrev Coordinate := Bool
abbrev Coordinate.x : Coordinate := false
abbrev Coordinate.y : Coordinate := true

def Coordinate.frame : Coordinate → Direction
  | false => xDir
  | true => yDir

def Coordinate.physical (s : Coordinate) (a : ℂ) (p q : ℝ) (u v : ℂ → ℝ) (r t : ℝ) : ℝ :=
  EnergyWeight.scale p q ^ 2 * match s with
    | false => normalFlux a (PowerStress.xx p q u v) (PowerStress.xy u v) r t
    | true => normalFlux a (PowerStress.xy u v) (PowerStress.yy p q u v) r t

def framedStress (d : Direction) (r t nu nv tu tv pot : ℝ) : ℝ :=
  ((nu*nv-tu*tv)*d.normal t + (nu*tv+tu*nv)*d.tangent t + pot*d.normal t)/r

theorem physical_eq_framed {r : ℝ} (hr : 0 < r) (s : Coordinate)
    (a : ℂ) (p q : ℝ) (u v : ℂ → ℝ) (t : ℝ) :
    let P := EnergyWeight.scale p q
    s.physical a p q u v r t = framedStress s.frame r t
      (normalComponent a r P u t) (normalComponent a r P v t)
      (tangentComponent a r P u t) (tangentComponent a r P v t)
      (P^2*r^2*PowerStress.potential p q u v (circlePoint a r t)) := by
  let ux := PowerStress.directional u 1 (circlePoint a r t)
  let uy := PowerStress.directional u Complex.I (circlePoint a r t)
  let vx := PowerStress.directional v 1 (circlePoint a r t)
  let vy := PowerStress.directional v Complex.I (circlePoint a r t)
  let P := EnergyWeight.scale p q
  cases s <;> dsimp only [Coordinate.physical, Coordinate.frame, xDir, yDir,
    normalFlux, normalComponent, tangentComponent, framedStress,
    PowerStress.xx, PowerStress.yy, PowerStress.xy, PowerStress.diagonal]
  · field_simp [hr.ne']
    linear_combination -(P^2*((ux*vx-uy*vy)*Real.cos t+(ux*vy+uy*vx)*Real.sin t)) *
      (Real.cos_sq_add_sin_sq t)
  · field_simp [hr.ne']
    linear_combination -(P^2*((ux*vy+uy*vx)*Real.cos t+(uy*vy-ux*vx)*Real.sin t)) *
      (Real.cos_sq_add_sin_sq t)

/-- Fixed-circle convergence of the first derivatives. An eventual uniform bound
and four pointwise limits suffice, so no stress-convergence hypothesis is used. -/
structure CircleJets (a : ℂ) (r : ℝ) (P : ℕ → ℝ)
    (u v : ℕ → ℂ → ℝ) (U V : PolarField) : Prop where
  bounded : ∃ B : ℝ, ∀ᶠ j in atTop, ∀ t,
    |normalComponent a r (P j) (u j) t| ≤ B ∧ |normalComponent a r (P j) (v j) t| ≤ B ∧
    |tangentComponent a r (P j) (u j) t| ≤ B ∧ |tangentComponent a r (P j) (v j) t| ≤ B
  normalU : ∀ t, Tendsto (fun j => normalComponent a r (P j) (u j) t) atTop (𝓝 (r*radial U r t))
  normalV : ∀ t, Tendsto (fun j => normalComponent a r (P j) (v j) t) atTop (𝓝 (r*radial V r t))
  tangentU : ∀ t, Tendsto (fun j => tangentComponent a r (P j) (u j) t) atTop (𝓝 (angular U r t))
  tangentV : ∀ t, Tendsto (fun j => tangentComponent a r (P j) (v j) t) atTop (𝓝 (angular V r t))

private theorem framed_bound {r t nu nv tu tv pot B : ℝ} (d : Direction) (hr : 0 < r)
    (hu : |nu| ≤ B) (hv : |nv| ≤ B) (ht : |tu| ≤ B) (hs : |tv| ≤ B) (hp : |pot| ≤ 1) :
    |framedStress d r t nu nv tu tv pot| ≤ (4*B^2+1)/r := by
  have hB := (abs_nonneg _).trans hu
  have prod {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |a*b| ≤ B^2 := by
    rw [abs_mul, pow_two]; exact mul_le_mul ha hb (abs_nonneg _) hB
  rw [framedStress, abs_div, abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ ((B^2 + B^2)*1+(B^2 + B^2)*1)+1*1 := by
      exact add_le_add (add_le_add
        (mul_le_mul ((abs_sub _ _).trans (add_le_add (prod hu hv) (prod ht hs))) (d.bn t)
          (abs_nonneg _) (by positivity))
        (mul_le_mul ((abs_add_le _ _).trans (add_le_add (prod hu hs) (prod ht hv))) (d.bt t)
          (abs_nonneg _) (by positivity)))
        (mul_le_mul hp (d.bn t) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem physical_cont {a : ℂ} {r p q : ℝ} {u v : ℂ → ℝ} (s : Coordinate)
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (pair : ClassicalPair a r p q u v) :
    Continuous (s.physical a p q u v r) := by
  have cc : Continuous (circlePoint a r) := by
    unfold circlePoint; simp only [Complex.polarCoord_symm_apply]; fun_prop
  have D (t : ℝ) := PowerStress.entries_contDiffAt
    (pair.u_reg _ (circlePoint_mem_closedBall hr.le le_rfl t))
    (pair.v_reg _ (circlePoint_mem_closedBall hr.le le_rfl t)) hp hq
  have xx : Continuous (fun t => PowerStress.xx p q u v (circlePoint a r t)) :=
    continuous_iff_continuousAt.mpr fun t => (D t).1.continuousAt.comp cc.continuousAt
  have xy : Continuous (fun t => PowerStress.xy u v (circlePoint a r t)) :=
    continuous_iff_continuousAt.mpr fun t => (D t).2.1.continuousAt.comp cc.continuousAt
  have yy : Continuous (fun t => PowerStress.yy p q u v (circlePoint a r t)) :=
    continuous_iff_continuousAt.mpr fun t => (D t).2.2.continuousAt.comp cc.continuousAt
  cases s
  · exact continuous_const.mul (continuous_const.mul ((xx.mul Real.continuous_cos).add
      (xy.mul Real.continuous_sin)))
  · exact continuous_const.mul (continuous_const.mul ((xy.mul Real.continuous_cos).add
      (yy.mul Real.continuous_sin)))

/-- The vanishing translation flux on this circle is a consequence of the
two PDEs and convergence of their first derivatives. -/
theorem green_translation_zero {a : ℂ} {r C : ℝ} {U V : PolarField}
    {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ} (s : Coordinate) (hr : 0 < r)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (pair : ∀ᶠ j in atTop, ClassicalPair a r (p j) (q j) (u j) (v j))
    (tr : ∀ᶠ j in atTop, TraceBound a r (C/EnergyWeight.scale (p j) (q j)) (u j) ∧
      TraceBound a r (C/EnergyWeight.scale (p j) (q j)) (v j))
    (jets : CircleJets a r (fun j => EnergyWeight.scale (p j) (q j)) u v U V) :
    integral s.frame U V r = 0 := by
  let P (j : ℕ) := EnergyWeight.scale (p j) (q j)
  let pot (j : ℕ) (t : ℝ) := (P j)^2*r^2*PowerStress.potential (p j) (q j) (u j) (v j)
    (circlePoint a r t)
  let F (j : ℕ) := s.physical a (p j) (q j) (u j) (v j) r
  obtain ⟨e, he, eb⟩ := potential_uniform_null hr hp hq pair tr
  obtain ⟨B, hB⟩ := jets.bounded
  have hp0 := hp.eventually (eventually_ge_atTop 0)
  have hq0 := hq.eventually (eventually_ge_atTop 0)
  have lim : Tendsto (fun j => ∫ t in -Real.pi..Real.pi, F j t) atTop (𝓝 (integral s.frame U V r)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (4*B^2+1)/r)
    · filter_upwards [hp0, hq0, pair] with j pj qj hj
      exact (physical_cont s hr pj qj hj).aestronglyMeasurable
    · filter_upwards [hB, eb, (tendsto_order.1 he).2 1 zero_lt_one] with j Bj Ej ej
      apply Filter.Eventually.of_forall
      intro t _
      obtain ⟨b1,b2,b3,b4⟩ := Bj t
      dsimp only [F]
      rw [Real.norm_eq_abs, physical_eq_framed hr]
      exact framed_bound s.frame hr b1 b2 b3 b4 ((Ej t).trans ej.le)
    · exact continuous_const.intervalIntegrable _ _
    · apply Filter.Eventually.of_forall
      intro t _
      have pv : Tendsto (fun j => pot j t) atTop (𝓝 0) := by
        apply squeeze_zero_norm' _ he
        exact eb.mono fun j Ej => by simpa only [Real.norm_eq_abs] using Ej t
      have nj := jets.normalU t
      have nk := jets.normalV t
      have tj := jets.tangentU t
      have tk := jets.tangentV t
      have l := (((((nj.mul nk).sub (tj.mul tk)).mul_const (s.frame.normal t)).add
        (((nj.mul tk).add (tj.mul nk)).mul_const (s.frame.tangent t))).add
        (pv.mul_const (s.frame.normal t))).div_const r
      simpa only [F, physical_eq_framed hr, framedStress, pot, P, zero_mul, add_zero, density] using l
  have z : Tendsto (fun j => ∫ t in -Real.pi..Real.pi, F j t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hp0, hq0, pair] with j pj qj hj
    have h := integrated_pohozaev hr pj qj hj
    cases s <;> simp only [F, Coordinate.physical, intervalIntegral.integral_const_mul,
      h.1, h.2.1, mul_zero]
  exact tendsto_nhds_unique lim z

theorem force_balance_from_classical_disks {a : ℂ} {R M m n H₀ K₀ : ℝ} {h k : PolarField}
    {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ} (s : Coordinate) (hR : 0 < R) (hM : 0 ≤ M)
    (H : RegularTrace h R M) (K : RegularTrace k R M)
    (jh : HasJet s.frame h H₀) (jk : HasJet s.frame k K₀)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (pair : ∀ r, 0 < r → r < R → ∀ᶠ j in atTop, ClassicalPair a r (p j) (q j) (u j) (v j))
    (tr : ∀ r, 0 < r → r < R → ∃ C, ∀ᶠ j in atTop,
      TraceBound a r (C/EnergyWeight.scale (p j) (q j)) (u j) ∧
      TraceBound a r (C/EnergyWeight.scale (p j) (q j)) (v j))
    (jets : ∀ r, 0 < r → r < R → CircleJets a r (fun j => EnergyWeight.scale (p j) (q j))
      u v (withPole m h) (withPole n k)) : m*K₀+n*H₀ = 0 := by
  apply force_balance hR hM H K s.frame jh jk
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono inf_le_left] with r hr hs
  obtain ⟨C, hC⟩ := tr r hr hs
  exact green_translation_zero s hr hp hq (pair r hr hs) hC (jets r hr hs)

/-- Convert the two Green regular-part expansions and the symmetric diagonal
Robin derivative into the positional balance at an individual centre.
The set indexes the other poles. -/
theorem robin_interaction {ι : Type*} (others : Finset ι) (γ η g : ι → ℝ)
    {m n L J H₀ K₀ : ℝ} (hR : J = 2*L)
    (hh : H₀ = -m*L + ∑ i ∈ others, γ i*g i)
    (hk : K₀ = -n*L + ∑ i ∈ others, η i*g i)
    (balance : m*K₀+n*H₀ = 0) :
    m*n*J = ∑ i ∈ others, (m*η i+n*γ i)*g i := by
  rw [hR]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hk, hh] at balance
  linarith

end PDELibNextR59.Planar.TranslationFlux
