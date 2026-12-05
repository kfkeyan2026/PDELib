import PDELibNextR59.Planar.TranslationPDE

/-! Private PDELib work on Proposition 2.8 of Qing Guo and Yixing Pu,
arXiv:2612.03324. Differentiate the regular Green kernel on the diagonal and
the finite sum over other poles along an actual Cartesian coordinate line.
Mathlib supplies the chain rule for Fréchet derivatives and finite sums. -/
noncomputable section
open PDELibNextR59.Planar.LogPoleFlux
open PlanarLE.Prop28 PlanarLE.Prop28.DiskEnergy
open Filter
open scoped Topology
namespace PDELibNextR59.Planar.TranslationFlux

/-- Restrict the two arguments of the regular kernel to the same line through
the pole. Symmetry near the diagonal identifies the two partial derivatives. -/
theorem symmetric_diagonal_deriv (H : ℝ × ℝ → ℝ) (hd : DifferentiableAt ℝ H (0, 0))
    (symm : (fun t : ℝ => H (0, t)) =ᶠ[𝓝 0] (fun t => H (t, 0))) :
    deriv (fun t : ℝ => H (t, t)) 0 = 2 * deriv (fun t : ℝ => H (t, 0)) 0 := by
  let D := fderiv ℝ H (0,0)
  have dx : HasDerivAt (fun t : ℝ => H (t,0)) (D (1,0)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,0)) 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ)))
  have dy : HasDerivAt (fun t : ℝ => H (0,t)) (D (0,1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))
  have dg : HasDerivAt (fun t : ℝ => H (t,t)) (D (1,1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,t)) 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))
  have e : D (0,1) = D (1,0) := by rw [← dy.deriv, ← dx.deriv]; exact symm.deriv_eq
  have split : ((1,1) : ℝ × ℝ) = (1,0)+(0,1) := by ext <;> norm_num
  rw [dg.deriv, dx.deriv, split, map_add, e, two_mul]

def regularLine {ι : Type*} (others : Finset ι) (m : ℝ) (mass : ι → ℝ)
    (H : ℝ × ℝ → ℝ) (G : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  -m * H (t,0) + ∑ i ∈ others, mass i * G i t

theorem regularLine_deriv {ι : Type*} (others : Finset ι) (m : ℝ) (mass : ι → ℝ)
    (H : ℝ × ℝ → ℝ) (G : ι → ℝ → ℝ)
    (hH : DifferentiableAt ℝ H (0,0)) (hG : ∀ i ∈ others, DifferentiableAt ℝ (G i) 0) :
    deriv (regularLine others m mass H G) 0 =
      -m * deriv (fun t => H (t,0)) 0 + ∑ i ∈ others, mass i * deriv (G i) 0 := by
  have D : HasDerivAt (fun t : ℝ => H (t,0)) (fderiv ℝ H (0,0) (1,0)) 0 :=
    hH.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,0)) 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ)))
  rw [D.deriv]
  exact ((D.const_mul (-m)).add (HasDerivAt.fun_sum fun i hi =>
    ((hG i hi).hasDerivAt.const_mul (mass i)))).deriv

/-- The PDE gives the Robin gradient balance once its regular limits are
identified with the Green superpositions. All spatial derivatives in the
conclusion are taken along the chosen Cartesian line at the pole. -/
theorem robin_balance_from_classical_disks {ι : Type*} (others : Finset ι) (γ η : ι → ℝ)
    (H : ℝ × ℝ → ℝ) (G : ι → ℝ → ℝ) (hH : DifferentiableAt ℝ H (0,0))
    (symm : (fun t : ℝ => H (0,t)) =ᶠ[𝓝 0] (fun t => H (t,0)))
    (hG : ∀ i ∈ others, DifferentiableAt ℝ (G i) 0)
    {a : ℂ} {R M m n : ℝ} {h k : PolarField} {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ}
    (s : Coordinate) (hR : 0 < R) (hM : 0 ≤ M) (rh : RegularTrace h R M) (rk : RegularTrace k R M)
    (jh : HasJet s.frame h (deriv (regularLine others m γ H G) 0))
    (jk : HasJet s.frame k (deriv (regularLine others n η H G) 0))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (pair : ∀ r, 0 < r → r < R → ∀ᶠ j in atTop, ClassicalPair a r (p j) (q j) (u j) (v j))
    (tr : ∀ r, 0 < r → r < R → ∃ C, ∀ᶠ j in atTop,
      TraceBound a r (C/EnergyWeight.scale (p j) (q j)) (u j) ∧
      TraceBound a r (C/EnergyWeight.scale (p j) (q j)) (v j))
    (jets : ∀ r, 0 < r → r < R → CircleJets a r (fun j => EnergyWeight.scale (p j) (q j)) u v
      (withPole m h) (withPole n k)) :
    m*n * deriv (fun t : ℝ => H (t,t)) 0 = ∑ i ∈ others, (m*η i+n*γ i)*deriv (G i) 0 := by
  exact robin_interaction others γ η (fun i => deriv (G i) 0) (symmetric_diagonal_deriv H hH symm)
    (regularLine_deriv others m γ H G hH hG) (regularLine_deriv others n η H G hH hG)
    (force_balance_from_classical_disks s hR hM rh rk jh jk hp hq pair tr jets)

end PDELibNextR59.Planar.TranslationFlux
