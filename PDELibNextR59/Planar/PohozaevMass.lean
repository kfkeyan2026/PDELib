import PDELibNextR59.Planar.LogPoleFlux
import DiskEnergyFlux

/-! Original private PDELib supplement to Proposition 2.8 of arXiv:2612.03324.
This file consumes the December 2 disk integration supplement. Credit for its
annulus divergence theorem belongs to the DifferentialGeometry contributors,
as recorded in that supplement. The elementary uniform integral bound uses
Mathlib. The inputs below are fixed-radius estimates throughout. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
open PlanarLE.LocalDisk
open PlanarLE.Prop28
open PlanarLE.Prop28.DiskEnergy
open PDELibNextR59.Planar.LogPoleFlux

namespace PDELibNextR59.Planar.PohozaevMass

/-- Uniform convergence of boundary densities suffices on a fixed circle. -/
theorem angular_integrals_tendsto {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {e : ℕ → ℝ}
    (hf : Continuous f) (he : Tendsto e atTop (𝓝 0))
    (hF : ∀ᶠ j in atTop, IntervalIntegrable (F j) volume (-Real.pi) Real.pi ∧
      ∀ t : ℝ, |F j t - f t| ≤ e j) :
    Tendsto (fun j => ∫ t in -Real.pi..Real.pi, F j t) atTop
      (𝓝 (∫ t in -Real.pi..Real.pi, f t)) := by
  let L := ∫ t in -Real.pi..Real.pi, f t
  have z : Tendsto (fun j => e j * |Real.pi - (-Real.pi)|) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const |Real.pi - (-Real.pi)|
  have hd : Tendsto (fun j => (∫ t in -Real.pi..Real.pi, F j t) - L) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [hF] with j hj
    dsimp only [L]
    rw [← intervalIntegral.integral_sub hj.1 (hf.intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    simpa only [Real.norm_eq_abs] using hj.2 t
  simpa only [sub_add_cancel, zero_add] using hd.add_const L

/-- A finite-exponent physical density, with the harmonic scale and r dθ
already included. Its integral is the one in the disk PDE identity. -/
def boundaryDensity (a : ℂ) (p q : ℝ) (u v : ℂ → ℝ) (r t : ℝ) : ℝ :=
  EnergyWeight.scale p q ^ 2 * normalFlux a (PowerStress.dilationX a p q u v)
    (PowerStress.dilationY a p q u v) r t

/-- The fixed-circle PDE identities and convergence of the normalized
boundary stresses identify the product of the two *individual* source
masses. No uniformity as r tends to zero is required in these PDE inputs. -/
theorem mass_product_from_classical_disks {a : ℂ} {R M m n A B : ℝ}
    {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ} {h k : PolarField}
    (hR : 0 < R) (hM : 0 ≤ M) (hm : 0 ≤ m) (hn : 0 ≤ n) (hApos : 0 < A)
    (H : RegularTrace h R M) (K : RegularTrace k R M)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hpair : ∀ r, 0 < r → r < R → ∀ᶠ j in atTop,
      ClassicalPair a r (p j) (q j) (u j) (v j))
    (htr : ∀ r, 0 < r → r < R → ∃ C : ℝ, ∀ᶠ j in atTop,
      TraceBound a r (C / EnergyWeight.scale (p j) (q j)) (u j) ∧
      TraceBound a r (C / EnergyWeight.scale (p j) (q j)) (v j))
    (hEA : ∀ r, 0 < r → r < R → Tendsto (fun j =>
      EnergyWeight.scale (p j) (q j) * energy a r (q j) (u j)) atTop (𝓝 A))
    (hEB : ∀ r, 0 < r → r < R → Tendsto (fun j =>
      EnergyWeight.scale (p j) (q j) * energy a r (p j) (v j)) atTop (𝓝 B))
    (happrox : ∀ r, 0 < r → r < R → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ j in atTop,
        IntervalIntegrable (boundaryDensity a (p j) (q j) (u j) (v j) r)
          volume (-Real.pi) Real.pi ∧
        ∀ t : ℝ, |boundaryDensity a (p j) (q j) (u j) (v j) r t -
          density (withPole m h) (withPole n k) r t| ≤ e j) :
    A = B ∧ m * n = 8 * Real.pi * A ∧ 0 < m ∧ 0 < n := by
  have identify (r : ℝ) (hr : 0 < r) (hs : r < R) :
      A = B ∧ flux (withPole m h) (withPole n k) r = 4*A := by
    obtain ⟨C, hC⟩ := htr r hr hs
    obtain ⟨hAB, hphysics⟩ := scaled_dilation_flux_limit (M := C) hr hp hq
      (hpair r hr hs) hC (hEA r hr hs) (hEB r hr hs)
    obtain ⟨e, he, hbound⟩ := happrox r hr hs
    have hkernel := angular_integrals_tendsto (density_continuous H K hr hs) he hbound
    have hphysical : Tendsto (fun j => ∫ t in -Real.pi..Real.pi,
        boundaryDensity a (p j) (q j) (u j) (v j) r t) atTop (𝓝 (4*A)) := by
      simpa only [boundaryDensity, intervalIntegral.integral_const_mul] using hphysics
    exact ⟨hAB, tendsto_nhds_unique hkernel hphysical⟩
  refine ⟨(identify (R/2) (by linarith) (by linarith)).1,
    mass_product_of_disk_flux hR hM H K hApos hm hn ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono inf_le_left]
    with r hr hs
  exact (identify r hr hs).2

end PDELibNextR59.Planar.PohozaevMass
