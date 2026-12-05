module

public import PDELibNextR3.Elliptic.DirichletEnergyDomain
public import PDELibNextR3.Operators.SpectralScaleEquiv

/-! # Algebraic and physical applications of real spectral powers
The same spectral calculus recovers all scalar powers for a finite-dimensional multiple
mode and the weak Dirichlet load form for arbitrary bounded open sets in dimension ≥ 2.
从有限维重特征值计算到任意有界开集的零迹 Poisson 弱形式。 -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
open PDELib.Operators.SpectralPowers
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.FractionalDirichlet
namespace PDELib.Examples.SpectralPowersApplications

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A positive multiple of the identity on an arbitrary finite-dimensional real Hilbert space. -/
def scalarInverse (c : ℝ) (hc : 0 < c) : PositiveInverse V where
  op := c • ContinuousLinearMap.id ℝ V
  compact := isCompactOperator_of_locallyCompactSpace_dom _
  symmetric := by
    intro x y
    change inner ℝ (c • x) y = inner ℝ x (c • y)
    rw [real_inner_smul_left,real_inner_smul_right]
  positive := by
    intro x hx
    change 0 < inner ℝ (c • x) x
    rw [real_inner_smul_left]
    exact mul_pos hc (real_inner_self_pos.mpr hx)

/-- For every real Sobolev order the whole multivariate eigenspace scales by c^(-s/2). -/
theorem scalar_all_orders (c : ℝ) (hc : 0 < c) (s : ℝ) (u : V) :
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    ∃ hu : (scalarInverse V c hc).InDomain s u,
      (scalarInverse V c hc).power s u hu = c^(-s/2) • u := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let t : Index := ⟨c,hc⟩
  let y : (scalarInverse V c hc).block t := ⟨u,Module.End.mem_eigenspace_iff.mpr rfl⟩
  exact (scalarInverse V c hc).power_block s t y

/-- The L² pair of half-Laplacians of a Poisson solution and an arbitrary zero-trace
energy test is exactly the original weak load pairing. No boundary regularity is assumed. -/
theorem weak_load_from_square_roots {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d) (f : DomainL2 Ω) (v : H10 h) :
    ∃ hu : Hs h hb hd 1 (H10.toL2 h (solve h hb hd f)),
    ∃ hv : Hs h hb hd 1 (H10.toL2 h v),
      inner ℝ ((poisson h hb hd).power 1 (H10.toL2 h (solve h hb hd f)) hu)
        ((poisson h hb hd).power 1 (H10.toL2 h v) hv) = ∫ x in Ω, f x * H10.toL2 h v x := by
  obtain ⟨hu,_⟩ := norm_Hs_one_sq h hb hd (solve h hb hd f)
  obtain ⟨hv,_⟩ := norm_Hs_one_sq h hb hd v
  exact ⟨hu,hv,(inner_Hs_one_eq_form h hb hd (solve h hb hd f) v hu hv).trans (weak_solve h hb hd f v)⟩

end PDELib.Examples.SpectralPowersApplications
