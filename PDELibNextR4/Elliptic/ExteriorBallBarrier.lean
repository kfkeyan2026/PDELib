module
public import PDELibNextR4.Elliptic.PerronBarrier
public import PDELibNextR4.Elliptic.ExteriorBallGeometry
public import PDELibNextR3.Elliptic.EuclideanGreenPole

/-! # Exterior-ball regularity for Euclidean Perron boundary traces
The translated Newton pole supplies the harmonic barrier in dimension at least
three. An exterior ball can always be shrunk to touch only the chosen point. -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace Filter MeasureTheory
open scoped Topology
namespace PDELib.Elliptic.DomainPerron

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- The Newton potential centered outside the domain gives a strictly positive
barrier, after subtracting it from its contact value. -/
theorem exterior_newton_barrier (hd : 3 ≤ d) {Ω : Set X} {c p : X} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ closure Ω, r ≤ ‖x-c‖) (ht : ‖p-c‖ = r)
    (hstrict : ∀ x ∈ frontier Ω, x ≠ p → r < ‖x-c‖) :
    Barrier Ω p (fun x => NewtonPotential.pole c p - NewtonPotential.pole c x) := by
  have hn (x : X) (hx : x ∈ closure Ω) : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (hsep x hx)))
  have hR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hV : 0 < volume.real (ball (0:X) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hcoef : 0 < NewtonPotential.coefficient d := by
    unfold NewtonPotential.coefficient
    exact inv_pos.mpr (mul_pos (mul_pos (by linarith) hV) (by linarith))
  refine ⟨⟨fun x hx => (harmonicAt_const _).sub (NewtonPotential.pole_harmonic (hn x (subset_closure hx))),
    fun x hx => continuousWithinAt_const.sub (NewtonPotential.pole_harmonic (hn x hx)).1.continuousAt.continuousWithinAt⟩,
    sub_self _,?_⟩
  intro x hx hne
  apply sub_pos.mpr
  unfold NewtonPotential.pole
  rw [ht]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hr (hstrict x hx hne) (by linarith)) hcoef

/-- In dimension at least three, a single exterior tangent ball ensures that the
lower Perron envelope tends to the continuous boundary datum at the contact
point. No assumed global classical solution or preconstructed barrier is needed. -/
theorem tendsto_envelope_of_exterior_ball (hd : 3 ≤ d) {Ω : Set X}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) {p c : X} (hp : p ∈ frontier Ω)
    {r : ℝ} (hr : 0 < r) (hdis : Disjoint (ball c r) Ω) (ht : ‖p-c‖ = r) {g : X → ℝ}
    (hg : ContinuousOn g (frontier Ω)) : Tendsto (envelope Ω g) (𝓝[closure Ω] p) (𝓝 (g p)) := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,ha,hs,ht'⟩ := strict_exterior_ball hr hdis ht
  exact tendsto_envelope_at_barrier hΩ hK hp hg (exterior_newton_barrier hd (half_pos hr) hs ha
    (fun x hx hne => ht' x (frontier_subset_closure hx) hne))

end PDELib.Elliptic.DomainPerron
