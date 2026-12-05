import PDELibNextR6.Coupled.Dirichlet

/-! Semantic audit bridge: the solved H¹₀ block equations are exactly the
usual physical gradient and spatial multiplication integrals. Original R6
proofs; bounded multiplication reuses the attributed OpenAI/math adaptation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace PDELibNextR6.Coupled.Dirichlet
open PDELib.FunctionSpaces.Sobolev DirichletGradient
open PDELib.External.OpenAI.Analysis.PDE.Weak
set_option maxHeartbeats 1000000
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem pairing_integral (f w : DomainL2 Ω) :
    inner ℝ f w = ∫ x in Ω, f x * w x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => mul_comm _ _)

theorem coefficient_pairing_integral (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (hc : Continuous c) {B : ℝ} (hB : ∀ x, |c x| ≤ B) (u w : DomainL2 Ω) :
    inner ℝ (cutoffL2 c hc hB u) w = ∫ x in Ω, c x * u x * w x := by
  rw [pairing_integral]
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae c hc hB u] with x hx
  rw [hx]
  rfl

/-- The first sign is elliptic and the second is anti-elliptic. Both
components obey the same actual variable coefficient, with Dirichlet traces. -/
theorem weakSystem_iff_integrals (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous c)
    {B : ℝ} (hB : ∀ x, |c x| ≤ B) (f g : DomainL2 Ω) (u v : H10 hΩ) :
    WeakSystem hΩ (cutoffL2 c hc hB) f g u v ↔
      (∀ w : H10 hΩ,
        (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i w.val x) +
        (∫ x in Ω, c x * H10.toL2 hΩ v x * H10.toL2 hΩ w x) =
        ∫ x in Ω, f x * H10.toL2 hΩ w x) ∧
      (∀ w : H10 hΩ,
        (∫ x in Ω, c x * H10.toL2 hΩ u x * H10.toL2 hΩ w x) -
        (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i v.val x * H1.partialL2 i w.val x) =
        ∫ x in Ω, g x * H10.toL2 hΩ w x) := by
  have he (a b : H10 hΩ) : inner ℝ (gradient hΩ a) (gradient hΩ b) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i a.val x * H1.partialL2 i b.val x :=
    dirichlet_form hΩ hb hd a b
  simp only [WeakSystem,he,coefficient_pairing_integral]
  simp only [pairing_integral]

end PDELibNextR6.Coupled.Dirichlet
