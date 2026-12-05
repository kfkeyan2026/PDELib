module

public import PDELibNextR2.Variational.MountainPassPeak

/-! # The mountain-pass theorem for a C¹ functional on a real Hilbert space

A quantitative deformation at near-minimax paths yields a Palais–Smale
sequence. Compactness at its energy gives a critical point at the exact
minimax level of the fixed-endpoint path class. -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology
namespace PDELib.Variational.MountainPassPaths

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every C¹ Hilbert functional with a strict endpoint gap has a
Palais–Smale sequence at its exact fixed-endpoint mountain-pass level. -/
theorem palaisSmale_sequence (J : H → ℝ) (hJ : ContDiff ℝ 1 J) (a b : H)
    (hgap : max (J a) (J b) < level J a b) :
    ∃ x : ℕ → H, Tendsto (fun n => J (x n)) atTop (𝓝 (level J a b)) ∧
      Tendsto (fun n => ‖fderiv ℝ J (x n)‖) atTop (𝓝 0) :=
  ps_sequence_of_peak J hJ.continuous a b 2 hgap
    (fun γ _ hs hg he => peak_small J hJ γ hs hg he)

/-- The mountain-pass level is a critical value whenever Palais–Smale
compactness holds there. -/
theorem mountain_pass (J : H → ℝ) (hJ : ContDiff ℝ 1 J) (a b : H)
    (hgap : max (J a) (J b) < level J a b) (hps : PalaisSmaleAt J (level J a b)) :
    ∃ z : H, J z = level J a b ∧ fderiv ℝ J z = 0 := by
  obtain ⟨x,he,hd⟩ := palaisSmale_sequence J hJ a b hgap
  exact critical_of_ps J hJ hps x he hd

/-- A spherical energy barrier supplies the required strict gap. The critical
point is distinct from both endpoints and has energy at least the barrier. -/
theorem mountain_pass_barrier (J : H → ℝ) (hJ : ContDiff ℝ 1 J) (a b : H) {r m : ℝ}
    (hr : 0 < r) (hb : r ≤ ‖b-a‖) (hbar : ∀ x, ‖x-a‖ = r → m ≤ J x)
    (hgap : max (J a) (J b) < m) (hps : PalaisSmaleAt J (level J a b)) :
    ∃ z : H, J z = level J a b ∧ fderiv ℝ J z = 0 ∧ m ≤ J z ∧ z ≠ a ∧ z ≠ b := by
  have hlow := barrier_le_level J hJ.continuous a b hr.le hb hbar
  obtain ⟨z,he,hd⟩ := mountain_pass J hJ a b (hgap.trans_le hlow) hps
  have hza := (le_max_left (J a) (J b)).trans_lt (hgap.trans_le hlow)
  have hzb := (le_max_right (J a) (J b)).trans_lt (hgap.trans_le hlow)
  refine ⟨z,he,hd,he ▸ hlow,fun h => hza.ne ?_,fun h => hzb.ne ?_⟩ <;> simpa only [← h] using he

end PDELib.Variational.MountainPassPaths
