import PDELibNextR11.Bubble.HighWeakTensor
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Actual compact C² tests on the logarithmic cylinder

Original private PDELib R12 proofs, 2026. Coordinate derivatives are the actual
Fréchet derivative applied to the two coordinate vectors. Their relation to
one-dimensional slice derivatives, joint continuity, compact support and the
adjoint cylinder operator are proved, not supplied as opaque test axioms.
Inherited PDELib and Mathlib authors and source notices remain in force.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR12.GeneralWeakTest
open PDELibBubble.Jacobi (p cz)

/-- true is the radial coordinate, false the angular coordinate. -/
def direction (b : Bool) : ℝ × ℝ := if b then (1,0) else (0,1)

def first (b : Bool) (Φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ Φ z (direction b)

def second (b : Bool) (Φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := first b (first b Φ)

theorem first_contDiff (b : Bool) {m n : ℕ∞ω} {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ n Φ) (hmn : m+1≤n) : ContDiff ℝ m (first b Φ) :=
  (hΦ.fderiv_right hmn).clm_apply contDiff_const

theorem second_continuous (b : Bool) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) : Continuous (second b Φ) := by
  have H : ContDiff ℝ 1 (first b Φ) := first_contDiff b hΦ (by norm_num)
  exact (first_contDiff b H (m:=0) (by norm_num)).continuous

theorem first_tsupport_subset (b : Bool) (Φ : ℝ × ℝ → ℝ) :
    tsupport (first b Φ) ⊆ tsupport Φ := tsupport_fderiv_apply_subset ℝ (direction b)

theorem second_tsupport_subset (b : Bool) (Φ : ℝ × ℝ → ℝ) :
    tsupport (second b Φ) ⊆ tsupport Φ :=
  (first_tsupport_subset b (first b Φ)).trans (first_tsupport_subset b Φ)

theorem first_compact (b : Bool) {Φ : ℝ × ℝ → ℝ} (hs : HasCompactSupport Φ) :
    HasCompactSupport (first b Φ) := hs.fderiv_apply ℝ (direction b)

theorem second_compact (b : Bool) {Φ : ℝ × ℝ → ℝ} (hs : HasCompactSupport Φ) :
    HasCompactSupport (second b Φ) := first_compact b (first_compact b hs)

theorem radial_contDiff {n : ℕ∞ω} {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ n Φ) (θ : ℝ) :
    ContDiff ℝ n (fun t => Φ (t,θ)) := hΦ.comp (contDiff_id.prodMk contDiff_const)

theorem angular_contDiff {n : ℕ∞ω} {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ n Φ) (t : ℝ) :
    ContDiff ℝ n (fun θ => Φ (t,θ)) := hΦ.comp (contDiff_const.prodMk contDiff_id)

theorem radial_compact {Φ : ℝ × ℝ → ℝ} (hs : HasCompactSupport Φ) (θ : ℝ) :
    HasCompactSupport (fun t => Φ (t,θ)) :=
  hs.comp_isClosedEmbedding ⟨isEmbedding_prodMkLeft θ,(isClosedMap_prodMk_right θ).isClosed_range⟩

theorem angular_compact {Φ : ℝ × ℝ → ℝ} (hs : HasCompactSupport Φ) (t : ℝ) :
    HasCompactSupport (fun θ => Φ (t,θ)) :=
  hs.comp_isClosedEmbedding ⟨isEmbedding_prodMkRight t,(isClosedMap_prodMk_left t).isClosed_range⟩

/-- Slice supports map into the genuine joint support. -/
theorem radial_tsupport (Φ : ℝ × ℝ → ℝ) (θ : ℝ) {t : ℝ}
    (ht : t∈tsupport (fun s => Φ (s,θ))) : (t,θ)∈tsupport Φ :=
  tsupport_comp_subset_preimage Φ (continuous_id.prodMk continuous_const) ht

theorem angular_tsupport (Φ : ℝ × ℝ → ℝ) (t : ℝ) {θ : ℝ}
    (hθ : θ∈tsupport (fun s => Φ (t,s))) : (t,θ)∈tsupport Φ :=
  tsupport_comp_subset_preimage Φ (continuous_const.prodMk continuous_id) hθ

theorem first_true {Φ : ℝ × ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (t θ : ℝ) :
    deriv (fun s => Φ (s,θ)) t=first true Φ (t,θ) := by
  exact ((hΦ (t,θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))).deriv

theorem first_false {Φ : ℝ × ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (t θ : ℝ) :
    deriv (fun s => Φ (t,s)) θ=first false Φ (t,θ) := by
  exact ((hΦ (t,θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))).deriv

theorem second_true {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t θ : ℝ) :
    second true Φ (t,θ)=deriv (deriv (fun s => Φ (s,θ))) t := by
  have E : deriv (fun s => Φ (s,θ))=fun s => first true Φ (s,θ) :=
    funext fun s => first_true (hΦ.differentiable (by norm_num)) s θ
  rw [E]
  exact (first_true ((first_contDiff true hΦ (m:=1) (by norm_num)).differentiable (by norm_num)) t θ).symm

theorem second_false {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t θ : ℝ) :
    second false Φ (t,θ)=deriv (deriv (fun s => Φ (t,s))) θ := by
  have E : deriv (fun s => Φ (t,s))=fun s => first false Φ (t,s) :=
    funext fun s => first_false (hΦ.differentiable (by norm_num)) t s
  rw [E]
  exact (first_false ((first_contDiff false hΦ (m:=1) (by norm_num)).differentiable (by norm_num)) t θ).symm

/-- The actual adjoint cylinder operator on an arbitrary two-variable test. -/
def test (Φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  second true Φ z+2*p z.1*Φ z+second false Φ z

theorem test_continuous {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (test Φ) := by
  have cp : Continuous p := by unfold p;exact continuous_const.sub (cz.pow 2)
  exact ((second_continuous true hΦ).add
    ((continuous_const.mul (cp.comp continuous_fst)).mul hΦ.continuous)).add
    (second_continuous false hΦ)

theorem test_compact {Φ : ℝ × ℝ → ℝ} (hs : HasCompactSupport Φ) :
    HasCompactSupport (test Φ) :=
  ((second_compact true hs).add hs.mul_left).add (second_compact false hs)

theorem test_tsupport_subset (Φ : ℝ × ℝ → ℝ) : tsupport (test Φ) ⊆ tsupport Φ := by
  apply closure_minimal _ (isClosed_tsupport Φ)
  intro z hz
  by_contra H
  have A := image_eq_zero_of_notMem_tsupport H
  have B := image_eq_zero_of_notMem_tsupport (fun h => H (second_tsupport_subset true Φ h))
  have C := image_eq_zero_of_notMem_tsupport (fun h => H (second_tsupport_subset false Φ h))
  exact hz (by simp [test,A,B,C])

end PDELibNextR12.GeneralWeakTest
