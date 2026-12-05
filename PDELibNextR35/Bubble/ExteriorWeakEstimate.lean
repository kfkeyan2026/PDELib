import PDELibNextR35.Bubble.WeakBarrierComparison
import PDELibNextR35.Bubble.ExteriorBarrier
import PDELibNextR35.Bubble.ExteriorGeometry

/-!
# An actual cubic-source far-field estimate for the continuous weak Jacobi PDE

Original private PDELib R35 proofs by OpenAI Codex /root, 2026.
The exterior comparison domain and both boundary pieces are constructed from
the physical domain. The bound uses the actual strict radial supersolution and
the proved continuous-weak comparison principle. No right inverse, derivative
bound on u, or far-field estimate is supplied as data. All inherited author
and license notices are retained. Personal research use only; no external use.
-/
noncomputable section
open Set
namespace PDELibNextR35.ExteriorWeakEstimate
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open ExteriorGeometry ExteriorBarrier

theorem exterior_bound {Ω : Set ℂ} {u F : ℂ → ℝ} {R A S : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hR : 8≤R)
    (hA : 0≤A) (hS : 0≤S) (hu : Continuous u) (hF : Continuous F)
    (hw : C2WeakOn Ω u (coefficient 1 0) F)
    (hs : ∀x∈exterior Ω R 0,|F x|≤S/‖x‖^3)
    (hb : ∀x∈frontier Ω,u x=0)
    (hi : ∀x∈closure Ω,‖x‖≤R→|u x|≤A) :
    ∀x∈closure (exterior Ω R 0),|u x|≤2*A+4*S/R := by
  have hR0 : 0<R := by linarith
  let C := A+2*S/R
  have hC : 0≤C := by dsimp [C]; positivity
  have hAC : A≤C := le_add_of_nonneg_right (by positivity)
  have hSC : 2*S/R≤C := by dsimp [C]; linarith
  have hr (x : ℂ) (hx : x∈closure (exterior Ω R 0)) : R≤‖x‖ := by
    simpa only [Set.mem_ofPred_eq,sub_zero] using (closure_subset Ω R 0 hx).2
  have hn (x : ℂ) (hx : x∈closure (exterior Ω R 0)) : x≠0 :=
    norm_pos_iff.mp (hR0.trans_le (hr x hx))
  have hLb (x : ℂ) (hx : x∈exterior Ω R 0) :
      ClassicalBarrierComparison.operator (coefficient 1 0) (barrier R) x<0 := by
    have H := strict_supersolution hR (hr x (subset_closure hx))
    have hnx : 0<‖x‖ := hR0.trans_le (hr x (subset_closure hx))
    have hp : 0<(R/2)/‖x‖^3 := by positivity
    change _≤-ClassicalBarrierComparison.operator (coefficient 1 0) (barrier R) x at H
    linarith
  have H := WeakBarrierComparison.abs_le_multiple
    (isOpen_exterior ho R 0) (compact_closure hc R 0) hu
    (coefficient_continuous (by norm_num) 0) hF
    (fun x hx => (barrier_smooth (hn x hx) R 2).continuousAt.continuousWithinAt)
    (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (barrier_bounds hR0 (hr x hx)).1)
    (fun x hx => barrier_smooth (hn x (subset_closure hx)) R 2) hLb
    (fun φ hφ hcp hsub => hw φ hφ hcp (fun x hx => (hsub hx).1))
    (B:=C) (fun x hx => by
      apply (hs x hx).trans
      have H := strict_supersolution hR (hr x (subset_closure hx))
      change (R/2)/‖x‖^3≤-ClassicalBarrierComparison.operator
        (coefficient 1 0) (barrier R) x at H
      calc
        S/‖x‖^3 = (2*S/R)*((R/2)/‖x‖^3) := by field_simp
        _ ≤ C*(-ClassicalBarrierComparison.operator (coefficient 1 0) (barrier R) x) :=
          mul_le_mul hSC H (by positivity) hC)
    (fun x hx => by
      have hwb := (barrier_bounds hR0 (hr x hx.1)).1
      rcases frontier_cases Ω R 0 hx with hxo|hxi
      · rw [hb x hxo,abs_zero]
        positivity
      · have hix : |u x|≤A := hi x (closure_subset Ω R 0 hx.1).1
          (by simpa only [sub_zero] using hxi.le)
        have hCb : A≤C*barrier R x := by nlinarith
        exact hix.trans hCb)
  intro x hx
  have hwb := (barrier_bounds hR0 (hr x hx)).2
  have Hx := (H x hx).trans (mul_le_mul_of_nonneg_left hwb hC)
  dsimp [C] at Hx
  convert Hx using 1; ring

/-- Near-field control on one fixed ball and the actual cubic source bound
control the full physical closure, including its outer zero Dirichlet trace. -/
theorem global_bound {Ω : Set ℂ} {u F : ℂ → ℝ} {R A S : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hR : 8≤R)
    (hA : 0≤A) (hS : 0≤S) (hu : Continuous u) (hF : Continuous F)
    (hw : C2WeakOn Ω u (coefficient 1 0) F)
    (hs : ∀x∈exterior Ω R 0,|F x|≤S/‖x‖^3)
    (hb : ∀x∈frontier Ω,u x=0)
    (hi : ∀x∈closure Ω,‖x‖≤R→|u x|≤A) :
    ∀x∈closure Ω,|u x|≤2*A+4*S/R := by
  have hR0 : 0<R := by linarith
  intro x hx
  by_cases hnorm : ‖x‖≤R
  · have H := hi x hx hnorm
    have hp : 0≤4*S/R := by positivity
    linarith
  · by_cases hxΩ : x∈Ω
    · exact exterior_bound ho hc hR hA hS hu hF hw hs hb hi x
        (subset_closure ⟨hxΩ,by simpa only [Set.mem_ofPred_eq,sub_zero] using lt_of_not_ge hnorm⟩)
    · have hxf : x∈frontier Ω := ⟨hx,by simpa only [ho.interior_eq] using hxΩ⟩
      rw [hb x hxf,abs_zero]
      positivity

end PDELibNextR35.ExteriorWeakEstimate
