import PDELibNextR29.Bubble.CompactEnergy
import PDELibNextR29.Bubble.SmoothBubbleBasis

/-!
# Positive physical source Gram matrix for actual smooth bubble modes

Original private PDELib R29 proofs by OpenAI Codex /compact_energy_r29.
The modes are SmoothBubbleBasis's actual smooth compact functions. Their
independence is proved using R28's evaluated physical moment integrals.
Strict positivity is then derived from the actual Laplacian energy identity,
not assumed in a coercivity structure. Mathlib's finite sums, integrals and
matrix APIs and all inherited PDELib/DifferentialGeometry credits apply.
This finite-dimensional result asserts no uniform full-complement inverse.
Personal research use only; retain all inherited author/license notices.
-/
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace PDELibNextR29.CompactEnergyBubble
open SmoothBubbleBasis
open PDELibNextR28.BubbleMomentModes (weight gram gram_pos)
open PDELibNextR28.EnergyLocal (energyDensity)

/-- The actual full-plane smooth bubble field associated to three coefficients. -/
def combination {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) (x : ℂ) : ℝ :=
  ∑ i : Fin 3, a i * basis hδ ξ i x

theorem combination_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ)
    (n : ℕ∞) : ContDiff ℝ n (combination hδ ξ a) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (basis_smooth hδ ξ i n))

theorem combination_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    HasCompactSupport (combination hδ ξ a) := by
  have hc := HasCompactSupport.finset_sum (s := Finset.univ)
    (f := fun i : Fin 3 => fun x : ℂ => a i*basis hδ ξ i x)
    (fun i _ => (basis_compact hδ ξ i).mul_left)
  have he : (∑ i : Fin 3, fun x : ℂ => a i*basis hδ ξ i x) =
      combination hδ ξ a := by
    funext x
    simp only [Finset.sum_apply,combination]
  rw [he] at hc
  exact hc

/-- Recovery of each actual coefficient by an explicitly evaluated moment. -/
theorem moment_combination {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ)
    (i : Fin 3) :
    (∫ x, weight δ ξ i x * combination hδ ξ a x)=gram i*a i := by
  have he : (fun x => weight δ ξ i x * combination hδ ξ a x) =
      fun x => ∑ j : Fin 3, a j*(weight δ ξ i x*basis hδ ξ j x) := by
    funext x
    simp only [combination,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · simp only [integral_const_mul,basis_gram]
    simp [mul_comm]
  · intro j _
    exact (product_integrable hδ ξ i j).const_mul (a j)

theorem combination_eq_zero_iff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    combination hδ ξ a=0 ↔ a=0 := by
  constructor
  · intro hz
    funext i
    have h := moment_combination hδ ξ a i
    rw [hz] at h
    simp only [Pi.zero_apply,mul_zero,integral_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (gram_pos i))
  · rintro rfl
    funext x
    simp [combination]

theorem combination_energy_pos {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {a : Fin 3 → ℝ} (ha : a≠0) :
    0 < ∫ x, energyDensity (combination hδ ξ a) x :=
  CompactEnergy.energy_pos (combination_smooth hδ ξ a 2) (combination_compact hδ ξ a)
    (fun h => ha ((combination_eq_zero_iff hδ ξ a).mp h))

/-- Actual finite sums commute with the Laplacian under proved smoothness. -/
theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : ℂ) :
    Laplacian.laplacian (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change Laplacian.laplacian (f i + fun y => ∑ j ∈ s, f j y) x = _
    rw [(hf i).contDiffAt.laplacian_add
      (ContDiff.sum (fun j _ => hf j)).contDiffAt,ih]

theorem combination_laplacian {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) (x : ℂ) :
    Laplacian.laplacian (combination hδ ξ a) x =
      ∑ i : Fin 3, a i*Laplacian.laplacian (basis hδ ξ i) x := by
  change Laplacian.laplacian (fun y => ∑ i : Fin 3, a i*basis hδ ξ i y) x = _
  rw [laplacian_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact laplacian_smul (a i) (basis_smooth hδ ξ i 2).contDiffAt
  · intro i
    exact contDiff_const.mul (basis_smooth hδ ξ i 2)

/-- Gram entries are actual source/test pairings, not prescribed numbers. -/
def sourceGram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ x, -Laplacian.laplacian (basis hδ ξ i) x*basis hδ ξ j x

theorem sourceGram_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun x => -Laplacian.laplacian (basis hδ ξ i) x*basis hδ ξ j x) :=
  CompactEnergy.source_pair_integrable (basis_smooth hδ ξ i 2)
    (basis_continuous hδ ξ j) (basis_compact hδ ξ j)

theorem sourceGram_symmetric {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    sourceGram hδ ξ i j=sourceGram hδ ξ j i :=
  CompactEnergy.source_pair_symmetric (basis_smooth hδ ξ i 2) (basis_smooth hδ ξ j 2)
    (basis_compact hδ ξ i) (basis_compact hδ ξ j)

/-- Exact equality between the genuine source energy and its finite matrix form. -/
theorem sourceGram_quadratic {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∫ x, -Laplacian.laplacian (combination hδ ξ a) x*combination hδ ξ a x)=
      ∑ i : Fin 3, ∑ j : Fin 3, a i*a j*sourceGram hδ ξ i j := by
  have he : (fun x => -Laplacian.laplacian (combination hδ ξ a) x*combination hδ ξ a x)=
      fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        (a i*a j)*(-Laplacian.laplacian (basis hδ ξ i) x*basis hδ ξ j x) := by
    funext x
    rw [combination_laplacian,combination,← Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,sourceGram]
    · intro j _
      exact (sourceGram_integrable hδ ξ i j).const_mul (a i*a j)
  · intro i _
    exact integrable_finsetSum _ (fun j _ =>
      (sourceGram_integrable hδ ξ i j).const_mul (a i*a j))

theorem sourceGram_quadratic_pos {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {a : Fin 3 → ℝ} (ha : a≠0) :
    0 < ∑ i : Fin 3, ∑ j : Fin 3, a i*a j*sourceGram hδ ξ i j := by
  rw [← sourceGram_quadratic hδ ξ a]
  exact CompactEnergy.source_energy_pos (combination_smooth hδ ξ a 2)
    (combination_compact hδ ξ a) (fun h => ha ((combination_eq_zero_iff hδ ξ a).mp h))

/-- Positive definiteness of the actual three-by-three source Gram matrix. -/
theorem sourceGram_posDef {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (sourceGram hδ ξ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact sourceGram_symmetric hδ ξ j i
  · intro a ha
    convert sourceGram_quadratic_pos hδ ξ ha using 1
    simp only [dotProduct,Matrix.mulVec,star_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem sourceGram_det_pos {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    0 < (sourceGram hδ ξ).det := (sourceGram_posDef hδ ξ).det_pos

/-- Invertibility is derived for the actual finite Gram matrix only. -/
theorem sourceGram_isUnit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    IsUnit (sourceGram hδ ξ) := (sourceGram_posDef hδ ξ).isUnit

end PDELibNextR29.CompactEnergyBubble
