module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! Ekeland's variational principle for a real-valued lower semicontinuous
functional on a complete metric space. -/
public section
open Set Filter
open scoped Topology
namespace PDELib.Variational.Ekeland
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Starting at an ε-minimizer and choosing slope c>0 gives a strict perturbed
minimizer within ε/c, with a decrease paying for the distance traveled. -/
theorem exists_variational_point (J : X → ℝ) (hlsc : LowerSemicontinuous J)
    (x₀ : X) {ε c : ℝ} (hc : 0 < c) (hε : ∀ y, J x₀ ≤ J y + ε) :
    ∃ z : X, J z + c * dist x₀ z ≤ J x₀ ∧ dist x₀ z ≤ ε/c ∧
      ∀ y, y ≠ z → J z < J y + c * dist z y := by
  classical
  let S (x : X) : Set X := {y | J y + c*dist x y ≤ J x}
  have refl (x : X) : x ∈ S x := by simp [S]
  have trans {x y z : X} (hy : y ∈ S x) (hz : z ∈ S y) : z ∈ S x := by
    change J y + c*dist x y ≤ J x at hy
    change J z + c*dist y z ≤ J y at hz
    change J z + c*dist x z ≤ J x
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le]
  have closed (x : X) : IsClosed (S x) :=
    (hlsc.add ((continuous_const.mul (continuous_const.dist continuous_id)).lowerSemicontinuous :
      LowerSemicontinuous (fun y => c*dist x y))).isClosed_preimage (J x)
  have bounded (x : X) : BddBelow (J '' S x) := by
    refine ⟨J x₀-ε, ?_⟩
    rintro _ ⟨y,_,rfl⟩
    linarith [hε y]
  have choose (x : X) (n : ℕ) : ∃ y ∈ S x, J y < sInf (J '' S x) + 1/(n+1:ℝ) := by
    have hh : sInf (J '' S x) < sInf (J '' S x) + 1/(n+1:ℝ) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨y,hy,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
      ((show (S x).Nonempty from ⟨x,refl x⟩).image J) hh
    exact ⟨y,hy,hlt⟩
  choose nextX hnxt hgap using choose
  let u : ℕ → X := fun n => Nat.rec x₀ (fun m x => nextX x m) n
  have succ (n : ℕ) : u (n+1) ∈ S (u n) := hnxt _ _
  have chain {n m : ℕ} (hm : n ≤ m) : u m ∈ S (u n) := by
    induction hm with
    | refl => exact refl _
    | step _ ih => exact trans ih (succ _)
  have decreasing {x y : X} (h : y ∈ S x) : J y ≤ J x := by
    change J y + c*dist x y ≤ J x at h
    linarith [mul_nonneg hc.le (dist_nonneg (x:=x) (y:=y))]
  have henergy := tendsto_atTop_ciInf (f := fun n => J (u n)) (fun _ _ h => decreasing (chain h))
    (show BddBelow (range (fun n => J (u n))) from
      ⟨J x₀-ε, fun _ ⟨n,hn⟩ => hn ▸ (by linarith [hε (u n)])⟩)
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro δ hδ
    obtain ⟨n,hn⟩ := (Metric.cauchySeq_iff'.mp henergy.cauchySeq) (c*δ) (mul_pos hc hδ)
    refine ⟨n,fun m hm => ?_⟩
    have h₁ := chain hm
    change J (u m) + c*dist (u n) (u m) ≤ J (u n) at h₁
    have h₂ := hn m hm
    rw [Real.dist_eq, abs_sub_comm] at h₂
    have h₃ := (abs_lt.mp h₂).2
    rw [dist_comm]
    exact (mul_lt_mul_iff_right₀ hc).mp (by linarith)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have hmem (n : ℕ) : z ∈ S (u n) := (closed _).mem_of_tendsto hz
    (eventually_atTop.2 ⟨n,fun _ hm => chain hm⟩)
  have h₀ : J z + c*dist x₀ z ≤ J x₀ := hmem 0
  refine ⟨z,h₀,(le_div_iff₀ hc).mpr (by linarith [hε z,mul_comm c (dist x₀ z)]),?_⟩
  intro y hy
  by_contra! hh
  have hyz : y ∈ S z := hh
  have hlim : c * dist z y ≤ 0 := by
    apply ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hlow := csInf_le (bounded (u n)) (mem_image_of_mem J (trans (hmem n) hyz))
    have hup : J (u (n+1)) < sInf (J '' S (u n)) + 1/(n+1:ℝ) := hgap _ _
    linarith [decreasing (hmem (n+1))]
  exact hy (dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hlim hc) dist_nonneg)).symm
end PDELib.Variational.Ekeland
