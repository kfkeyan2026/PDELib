module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sequences
public import Mathlib.Dynamics.FixedPoints.Basic

/-! ## Monotone iteration between lower and upper solutions

在序关系闭的拓扑空间中，以紧性取子列，得到给定序区间内的极小、极大不动点。
An application to an elliptic equation must supply its order-preserving solution map. -/
public section
namespace PDELib.Variational.OrderIteration
open Set Function Filter
open scoped Topology

/-- An order-preserving continuous map has a least fixed point in a sequentially
compact order interval bounded by a subsolution and a supersolution. -/
theorem least {X : Type*} [PartialOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    {a b : X} (hab : a ≤ b) (hc : IsSeqCompact (Icc a b)) (T : X → X)
    (hm : MonotoneOn T (Icc a b)) (ht : ContinuousOn T (Icc a b))
    (ha : a ≤ T a) (hb : T b ≤ b) :
    ∃ z ∈ Icc a b, T z = z ∧ ∀ v ∈ Icc a b, T v = v → z ≤ v := by
  have hmaps : MapsTo T (Icc a b) (Icc a b) := fun x hx =>
    ⟨ha.trans (hm ⟨le_rfl,hab⟩ hx hx.1), (hm hx ⟨hab,le_rfl⟩ hx.2).trans hb⟩
  let u (n : ℕ) := T^[n] a
  have hstep (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' T n a
  have hu (n : ℕ) : u n ∈ Icc a b := hmaps.iterate n ⟨le_rfl,hab⟩
  have hinc (n : ℕ) : u n ≤ u (n+1) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
        calc u (n+1) = T (u n) := hstep n
             _ ≤ T (u (n+1)) := hm (hu n) (hu (n+1)) ih
             _ = u (n+1+1) := (hstep _).symm
  have hmono := monotone_nat_of_le_succ hinc
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hc hu
  have hub (n : ℕ) : u n ≤ z :=
    ge_of_tendsto hlim (((hφ.tendsto_atTop.eventually (eventually_ge_atTop n))).mono
      (fun k hk => hmono hk))
  have hlimT := (ht z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, Eventually.of_forall (fun k => hu (φ k))⟩)
  refine ⟨z,hz,le_antisymm ?_ ?_,?_⟩
  · exact le_of_tendsto' hlimT (fun k => by simpa only [comp_apply, ← hstep] using hub (φ k+1))
  · exact le_of_tendsto_of_tendsto' hlim hlimT (fun k => by simpa only [comp_apply, ← hstep] using hinc (φ k))
  · intro v hv hfix
    have hall (n : ℕ) : u n ≤ v := by
      induction n with
      | zero => exact hv.1
      | succ n ih => rw [hstep, ← hfix]; exact hm (hu n) hv ih
    exact le_of_tendsto' hlim (fun k => hall (φ k))

/-- Descending iteration starting at the supersolution produces the greatest fixed point. -/
theorem greatest {X : Type*} [PartialOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    {a b : X} (hab : a ≤ b) (hc : IsSeqCompact (Icc a b)) (T : X → X)
    (hm : MonotoneOn T (Icc a b)) (ht : ContinuousOn T (Icc a b))
    (ha : a ≤ T a) (hb : T b ≤ b) :
    ∃ z ∈ Icc a b, T z = z ∧ ∀ v ∈ Icc a b, T v = v → v ≤ z := by
  have he : @Icc Xᵒᵈ _ b a = @Icc X _ a b := by
    ext x
    exact and_comm
  have hd := @least Xᵒᵈ _ _ _ b a hab (he ▸ hc) T
    (he ▸ hm.dual) (he ▸ ht) hb ha
  rwa [he] at hd
end PDELib.Variational.OrderIteration
