import PDELibNextR59.Planar.PohozaevMass

/-!
# Normal and tangential traces in the planar mass product

Original PDELib private research supplement following Proposition 2.8 of
arXiv:2612.03324. The physical Cartesian stress from the December 2 supplement
is rotated into the circle frame. The remaining inputs concern first
derivatives and potentials of the fields on a fixed positive-radius circle.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff
open PlanarLE.LocalDisk PlanarLE.Prop28 PlanarLE.Prop28.DiskEnergy
open PDELibNextR59.Planar.LogPoleFlux

namespace PDELibNextR59.Planar.PohozaevMass

def normalComponent (a : ℂ) (r P : ℝ) (w : ℂ → ℝ) (t : ℝ) : ℝ :=
  let z := circlePoint a r t
  P*r*(PowerStress.directional w 1 z * Real.cos t +
    PowerStress.directional w Complex.I z * Real.sin t)

def tangentComponent (a : ℂ) (r P : ℝ) (w : ℂ → ℝ) (t : ℝ) : ℝ :=
  let z := circlePoint a r t
  P*r*(-PowerStress.directional w 1 z * Real.sin t +
    PowerStress.directional w Complex.I z * Real.cos t)

theorem boundaryDensity_components (a : ℂ) (p q : ℝ) (u v : ℂ → ℝ) (r t : ℝ) :
    let P := EnergyWeight.scale p q
    boundaryDensity a p q u v r t =
      normalComponent a r P u t * normalComponent a r P v t -
      tangentComponent a r P u t * tangentComponent a r P v t +
      P^2 * r^2 * PowerStress.potential p q u v (circlePoint a r t) := by
  let z := circlePoint a r t
  have hx : (circlePoint a r t).re - a.re = r * Real.cos t := by simp [circlePoint, Complex.polarCoord_symm_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  have hy : (circlePoint a r t).im - a.im = r * Real.sin t := by simp [circlePoint, Complex.polarCoord_symm_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  dsimp only
  unfold boundaryDensity normalFlux PowerStress.dilationX PowerStress.dilationY PowerStress.moment
    normalComponent tangentComponent PowerStress.xx PowerStress.yy PowerStress.xy PowerStress.diagonal
  rw [hx, hy]
  linear_combination (EnergyWeight.scale p q ^ 2 * r^2 * PowerStress.potential p q u v z) *
    (Real.cos_sq_add_sin_sq t)

theorem boundaryDensity_continuous {a : ℂ} {r p q : ℝ} {u v : ℂ → ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (pair : ClassicalPair a r p q u v) :
    Continuous (boundaryDensity a p q u v r) := by
  have cc : Continuous (circlePoint a r) := by
    unfold circlePoint
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have DD (t : ℝ) := PowerStress.dilations_contDiffAt a
    (pair.u_reg _ (circlePoint_mem_closedBall hr.le le_rfl t))
    (pair.v_reg _ (circlePoint_mem_closedBall hr.le le_rfl t)) hp hq
  have cx : Continuous (fun t => PowerStress.dilationX a p q u v (circlePoint a r t)) :=
    continuous_iff_continuousAt.mpr fun t => (DD t).1.continuousAt.comp cc.continuousAt
  have cy : Continuous (fun t => PowerStress.dilationY a p q u v (circlePoint a r t)) :=
    continuous_iff_continuousAt.mpr fun t => (DD t).2.continuousAt.comp cc.continuousAt
  exact continuous_const.mul (continuous_const.mul
    ((cx.mul Real.continuous_cos).add (cy.mul Real.continuous_sin)))

private theorem product_difference_bound {x y X Y B e : ℝ}
    (hX : |X| ≤ B) (hY : |Y| ≤ B) (he : e ≤ 1)
    (hx : |x-X| ≤ e) (hy : |y-Y| ≤ e) :
    |x*y-X*Y| ≤ e*(2*B+1) := by
  have hB := (abs_nonneg X).trans hX
  have he0 := (abs_nonneg (x-X)).trans hx
  have hby : |y| ≤ B+1 := by
    calc
      |y| = |(y-Y)+Y| := by rw [sub_add_cancel]
      _ ≤ |y-Y|+|Y| := abs_add_le _ _
      _ ≤ B+1 := by linarith
  rw [show x*y-X*Y = (x-X)*y+X*(y-Y) by ring]
  calc
    _ ≤ |(x-X)*y|+|X*(y-Y)| := abs_add_le _ _
    _ = |x-X| *|y|+|X| *|y-Y| := by rw [abs_mul, abs_mul]
    _ ≤ e*(B+1)+B*e := add_le_add (mul_le_mul hx hby (abs_nonneg _) he0)
      (mul_le_mul hX hy (abs_nonneg _) hB)
    _ = _ := by ring

/-- Derive the uniform stress estimate required by the PDE mass theorem from
uniform convergence of the four individual scaled first derivative components
and uniform decay of the normalized potential on the same circle. -/
theorem stress_approx_of_components {a : ℂ} {r R M m n : ℝ}
    {h k : PolarField} {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ} {e : ℕ → ℝ}
    (hr : 0 < r) (hs : r < R) (hM : 0 ≤ M)
    (H : RegularTrace h R M) (K : RegularTrace k R M)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hpair : ∀ᶠ j in atTop, ClassicalPair a r (p j) (q j) (u j) (v j))
    (he : Tendsto e atTop (𝓝 0))
    (hjets : ∀ᶠ j in atTop, ∀ t : ℝ,
      let P := EnergyWeight.scale (p j) (q j)
      |normalComponent a r P (u j) t - r * radial (withPole m h) r t| ≤ e j ∧
      |normalComponent a r P (v j) t - r * radial (withPole n k) r t| ≤ e j ∧
      |tangentComponent a r P (u j) t - angular (withPole m h) r t| ≤ e j ∧
      |tangentComponent a r P (v j) t - angular (withPole n k) r t| ≤ e j ∧
      |P^2*r^2*PowerStress.potential (p j) (q j) (u j) (v j) (circlePoint a r t)| ≤ e j) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ j in atTop,
        IntervalIntegrable (boundaryDensity a (p j) (q j) (u j) (v j) r)
          volume (-Real.pi) Real.pi ∧
        ∀ t : ℝ, |boundaryDensity a (p j) (q j) (u j) (v j) r t -
          density (withPole m h) (withPole n k) r t| ≤ d j := by
  let B := |coefficient m| + |coefficient n| + r*M
  have hrt : 0 ≤ r*M := mul_nonneg hr.le hM
  have rad {c : ℝ} {g : PolarField} (G : RegularTrace g R M) (t : ℝ) :
      |r*radial (withPole c g) r t| ≤ |coefficient c|+r*M := by
    rw [scaled_radial_withPole hr (G.dr r hr hs t)]
    calc
      _ ≤ |-coefficient c| + |r*radial g r t| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg, abs_mul, abs_of_pos hr]; gcongr; exact G.radial_bound r hr hs t
  refine ⟨fun j => e j * (4*B+3), by simpa using he.mul_const (4*B+3), ?_⟩
  filter_upwards [hjets, hpair, (tendsto_order.1 he).2 1 zero_lt_one,
    hp.eventually (eventually_ge_atTop 0), hq.eventually (eventually_ge_atTop 0)]
    with j hj pair ej hp0 hq0
  refine ⟨(boundaryDensity_continuous hr hp0 hq0 pair).intervalIntegrable _ _, ?_⟩
  intro t
  obtain ⟨xu, xv, yu, yv, pot⟩ := hj t
  have bu : |r*radial (withPole m h) r t| ≤ B := by
    dsimp [B]; linarith [rad (c:=m) H t,abs_nonneg (coefficient n)]
  have bv : |r*radial (withPole n k) r t| ≤ B := by
    dsimp [B]; linarith [rad (c:=n) K t,abs_nonneg (coefficient m)]
  have tu : |angular (withPole m h) r t| ≤ B := by
    rw [angular_withPole (H.dt r hr hs t)]; dsimp [B]
    linarith [H.angular_bound r hr hs t, abs_nonneg (coefficient m),abs_nonneg (coefficient n)]
  have tv : |angular (withPole n k) r t| ≤ B := by
    rw [angular_withPole (K.dt r hr hs t)]; dsimp [B]
    linarith [K.angular_bound r hr hs t, abs_nonneg (coefficient m),abs_nonneg (coefficient n)]
  have nx := product_difference_bound bu bv ej.le xu xv
  have tx := product_difference_bound tu tv ej.le yu yv
  rw [boundaryDensity_components, density]
  have tri (a b c A B : ℝ) :
      |a-b+c-(A-B)| ≤ |a-A|+|b-B|+|c| := by
    rw [show a-b+c-(A-B) = ((a-A)-(b-B))+c by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  exact (tri _ _ _ _ _).trans (by linarith)

end PDELibNextR59.Planar.PohozaevMass
