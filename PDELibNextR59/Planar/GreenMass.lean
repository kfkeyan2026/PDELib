import PDELibNextR59.Planar.BoundaryTrace

/-! Original private PDELib research supplement to Proposition 2.8 of arXiv:2612.03324.
The zero-order potential on a fixed circle is estimated directly using the original
Lane–Emden powers and the values of the PDE solutions. No limit on p/q is used. -/

noncomputable section
open Filter
open scoped Topology
open PlanarLE.LocalDisk PlanarLE.Prop28 PlanarLE.Prop28.DiskEnergy
open PDELibNextR59.Planar.LogPoleFlux

namespace PDELibNextR59.Planar.PohozaevMass

private theorem primitive_bound {s w D : ℝ} (hs : 2 ≤ s)
    (hw : 0 < w) (hd : w ≤ D) (hD : D ≤ 1) :
    0 ≤ (s+1)⁻¹*w^(s+1) ∧ (s+1)⁻¹*w^(s+1) ≤ D^3 := by
  have ha : 0 ≤ w^(s+1) := Real.rpow_nonneg hw.le _
  refine ⟨mul_nonneg (inv_nonneg.mpr (by linarith)) ha, ?_⟩
  calc
    _ ≤ w^(s+1) := mul_le_of_le_one_left ha (inv_le_one_of_one_le₀ (by linarith))
    _ ≤ w^((3:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hw (hd.trans hD) (by norm_num; linarith)
    _ = w^(3:ℕ) := Real.rpow_natCast _ _
    _ ≤ D^3 := by gcongr

theorem potential_uniform_null {a : ℂ} {r C : ℝ} {p q : ℕ → ℝ}
    {u v : ℕ → ℂ → ℝ} (hr : 0 < r) (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop)
    (hpair : ∀ᶠ j in atTop, ClassicalPair a r (p j) (q j) (u j) (v j))
    (htr : ∀ᶠ j in atTop,
      TraceBound a r (C / EnergyWeight.scale (p j) (q j)) (u j) ∧
      TraceBound a r (C / EnergyWeight.scale (p j) (q j)) (v j)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ t : ℝ,
       |EnergyWeight.scale (p j) (q j)^2*r^2*
          PowerStress.potential (p j) (q j) (u j) (v j) (circlePoint a r t)| ≤ d j := by
  let P (j : ℕ) := EnergyWeight.scale (p j) (q j)
  have hP : Tendsto P atTop atTop := EnergyWeight.scale_tendsto_atTop hp hq
  refine ⟨fun j => (2*r^2*C^3)*(P j)⁻¹, ?_, ?_⟩
  · simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hP).const_mul (2*r^2*C^3)
  filter_upwards [hpair, htr, hp.eventually (eventually_ge_atTop 2),
    hq.eventually (eventually_ge_atTop 2), hP.eventually (eventually_gt_atTop 0),
    hP.eventually (eventually_ge_atTop C)] with j pair tr hp2 hq2 hPos hPC
  intro t
  let z := circlePoint a r t
  have hz := circlePoint_mem_closedBall (a := a) hr.le (show r ≤ r from le_rfl) t
  have hsmall : C / P j ≤ 1 := (div_le_one hPos).mpr hPC
  have hu := primitive_bound hq2 (pair.u_pos _ hz)
    ((le_abs_self _).trans ((tr.1 t).1)) hsmall
  have hv := primitive_bound hp2 (pair.v_pos _ hz)
    ((le_abs_self _).trans ((tr.2 t).1)) hsmall
  have hscale : 0 ≤ (P j)^2*r^2 := by positivity
  change |(P j)^2*r^2*((q j+1)⁻¹*(u j z)^(q j+1) + (p j+1)⁻¹*(v j z)^(p j+1))| ≤ _
  rw [abs_of_nonneg (mul_nonneg hscale (add_nonneg hu.1 hv.1))]
  calc
    _ ≤ (P j)^2*r^2*((C/P j)^3+(C/P j)^3) :=
      mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2) hscale
    _ = _ := by field_simp [hPos.ne']; ring

/-- Masses from the PDE with only fixed-circle convergence of the four
normalized first-derivative traces. The PDE supplies the fixed-radius flux.
The scalar potential decays by the previous theorem. The radius can then
shrink with no uniform estimates for the original sequences on shrinking circles. -/
theorem mass_product_of_green_traces {a : ℂ} {R M m n A B : ℝ}
    {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ} {h k : PolarField}
    (hR : 0 < R) (hM : 0 ≤ M) (hm : 0 ≤ m) (hn : 0 ≤ n) (hApos : 0 < A)
    (H : RegularTrace h R M) (K : RegularTrace k R M)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hpair : ∀ r, 0 < r → r < R → ∀ᶠ j in atTop, ClassicalPair a r (p j) (q j) (u j) (v j))
    (htr : ∀ r, 0 < r → r < R → ∃ C : ℝ, ∀ᶠ j in atTop,
      TraceBound a r (C / EnergyWeight.scale (p j) (q j)) (u j) ∧
      TraceBound a r (C / EnergyWeight.scale (p j) (q j)) (v j))
    (hEA : ∀ r, 0 < r → r < R → Tendsto (fun j =>
      EnergyWeight.scale (p j) (q j) * energy a r (q j) (u j)) atTop (𝓝 A))
    (hEB : ∀ r, 0 < r → r < R → Tendsto (fun j =>
      EnergyWeight.scale (p j) (q j) * energy a r (p j) (v j)) atTop (𝓝 B))
    (hjets : ∀ r, 0 < r → r < R → ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ t : ℝ,
        let P := EnergyWeight.scale (p j) (q j)
        |normalComponent a r P (u j) t - r * radial (withPole m h) r t| ≤ d j ∧
        |normalComponent a r P (v j) t - r * radial (withPole n k) r t| ≤ d j ∧
        |tangentComponent a r P (u j) t - angular (withPole m h) r t| ≤ d j ∧
        |tangentComponent a r P (v j) t - angular (withPole n k) r t| ≤ d j) :
    A = B ∧ m*n = 8*Real.pi*A ∧ 0 < m ∧ 0 < n := by
  refine mass_product_from_classical_disks hR hM hm hn hApos H K hp hq hpair htr hEA hEB ?_
  intro r hr hs
  obtain ⟨C, ht⟩ := htr r hr hs
  obtain ⟨d, hd, hd0⟩ := hjets r hr hs
  obtain ⟨f, hf, hf0⟩ := potential_uniform_null hr hp hq (hpair r hr hs) ht
  have sumlim : Tendsto (fun j => d j + f j) atTop (𝓝 0) := by simpa using hd.add hf
  apply stress_approx_of_components hr hs hM H K hp hq (hpair r hr hs) sumlim
  filter_upwards [hd0, hf0] with j hj fj
  intro t
  obtain ⟨h1,h2,h3,h4⟩ := hj t
  have f0 := (abs_nonneg _).trans (fj t)
  have d0 := (abs_nonneg _).trans h1
  exact ⟨h1.trans (le_add_of_nonneg_right f0), h2.trans (le_add_of_nonneg_right f0),
    h3.trans (le_add_of_nonneg_right f0), h4.trans (le_add_of_nonneg_right f0),
    (fj t).trans (le_add_of_nonneg_left d0)⟩

end PDELibNextR59.Planar.PohozaevMass
