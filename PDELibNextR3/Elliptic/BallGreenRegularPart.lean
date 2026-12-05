module
public import PDELibNextR3.Elliptic.BallInversion
public import PDELibNextR3.Elliptic.EuclideanGreenPole
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Regular two-variable formula for the Kelvin correction

The square of the reflected distance is a smooth polynomial even at a central
source. It stays strictly positive on the product of the closed physical ball
and every compact set of interior sources, and on a common open neighborhood. -/
@[expose] public noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped ContDiff
namespace PDELib.Elliptic.BallGreenRegularPart
open BallInversion NewtonPotential
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def denominator (p : X × X) : ℝ :=
  ‖p.1-p.2‖^2 + (1-‖p.2‖^2)*(1-‖p.1‖^2)

theorem denominator_smooth {n : ℕ∞ω} : ContDiff ℝ n (denominator (d := d)) :=
  ((contDiff_fst.sub contDiff_snd).norm_sq ℝ).add
    ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).mul (contDiff_const.sub (contDiff_fst.norm_sq ℝ)))

theorem denominator_pos {x a : X} (hx : ‖x‖ ≤ 1) (ha : ‖a‖ < 1) :
    0 < denominator (x,a) := by
  change 0 < ‖x-a‖^2 + (1-‖a‖^2)*(1-‖x‖^2)
  have h₁ : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  rcases lt_or_eq_of_le hx with hx | hx
  · have h₂ : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h₁ h₂)
  · have hxa : x ≠ a := fun h => by subst a; linarith
    simpa [hx] using (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxa)))

theorem denominator_reflected {a : X} (ha : a ≠ 0) (x : X) :
    denominator (x,a) = imageDistance a x ^ 2 := by
  unfold denominator
  linarith [square_gap ha x]

def regular (x a : X) : ℝ :=
  coefficient d * denominator (x,a) ^ ((2-(d:ℝ))/2)

theorem regular_zero (x : X) : regular x 0 = coefficient d := by
  have h : denominator (x,0) = 1 := by simp [denominator]
  simp [regular,h]

theorem regular_reflected {a : X} (ha : a ≠ 0) (x : X) :
    regular x a = ‖a‖ ^ (2-(d:ℝ)) * pole (image a) x := by
  have hnonneg : 0 ≤ imageDistance a x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [regular,denominator_reflected ha,← Real.rpow_natCast (imageDistance a x) 2,
    ← Real.rpow_mul hnonneg]
  simp only [Nat.cast_ofNat, show (2:ℝ)*((2-(d:ℝ))/2)=2-(d:ℝ) by ring, imageDistance,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), pole]
  ring

theorem regular_smoothAt {x a : X} {n : ℕ∞ω} (h : 0 < denominator (x,a)) :
    ContDiffAt ℝ n (regular (d := d)).uncurry (x,a) :=
  contDiffAt_const.mul (denominator_smooth.contDiffAt.rpow_const_of_ne h.ne')

theorem exists_neighborhood {K : Set X} (hK : IsCompact K) (hs : K ⊆ ball 0 1) :
    ∃ U : Set X, IsOpen U ∧ closedBall 0 1 ⊆ U ∧
      ∀ x ∈ U, ∀ a ∈ K, 0 < denominator (x,a) := by
  let V := {p : X × X | 0 < denominator p}
  have hV : IsOpen V := isOpen_lt continuous_const (denominator_smooth (n := 0)).continuous
  have hsub : closedBall (0:X) 1 ×ˢ K ⊆ V :=
    fun p hp => denominator_pos (mem_closedBall_zero_iff.mp hp.1) (mem_ball_zero_iff.mp (hs hp.2))
  obtain ⟨U,W,hU,_,hKU,hKW,hUW⟩ := generalized_tube_lemma (isCompact_closedBall _ _) hK hV hsub
  exact ⟨U,hU,hKU,fun _ hx _ ha => hUW ⟨hx,hKW ha⟩⟩

end PDELib.Elliptic.BallGreenRegularPart
