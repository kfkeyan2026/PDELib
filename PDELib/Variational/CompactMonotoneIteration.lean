module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Sequences
public import Mathlib.Dynamics.FixedPoints.Basic

/-! Monotone iteration in a normed lattice under compactness of the image.
Order-bounded monotone iterates converge in norm to the least fixed point. 
对具有相对紧像的单调映射证明序区间迭代的范数收敛和极小不动点性质。
-/
public section
namespace PDELib.Variational.CompactMonotoneIteration
open Set Function Filter
open scoped Topology

theorem least {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [HasSolidNorm X] {a b : X} (hab : a ≤ b) (T : X → X)
    (hm : MonotoneOn T (Icc a b)) (ht : ContinuousOn T (Icc a b))
    (ha : a ≤ T a) (hb : T b ≤ b) {K : Set X} (hK : IsCompact K) (hmapsK : MapsTo T (Icc a b) K) :
    ∃ z ∈ Icc a b, T z = z ∧ Monotone (fun n : ℕ => T^[n] a) ∧
      Tendsto (fun n : ℕ => T^[n] a) atTop (𝓝 z) ∧ ∀ v ∈ Icc a b, T v = v → z ≤ v := by
  let u (n : ℕ) := T^[n] a
  have step (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' T n a
  have hmap : MapsTo T (Icc a b) (Icc a b) := fun x hx =>
    ⟨ha.trans (hm ⟨le_rfl,hab⟩ hx hx.1), (hm hx ⟨hab,le_rfl⟩ hx.2).trans hb⟩
  have hu (n : ℕ) : u n ∈ Icc a b := hmap.iterate n ⟨le_rfl,hab⟩
  have inc (n : ℕ) : u n ≤ u (n+1) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      calc u (n+1) = T (u n) := step n
           _ ≤ T (u (n+1)) := hm (hu n) (hu (n+1)) ih
           _ = u (n+2) := (step (n+1)).symm
  have mono := monotone_nat_of_le_succ inc
  obtain ⟨z,_,φ,hφ,hs⟩ := (hK.insert a).tendsto_subseq (x := u) (fun n => by
    cases n with
    | zero => exact mem_insert _ _
    | succ k => exact mem_insert_of_mem _ (step k ▸ hmapsK (hu k)))
  have hz : z ∈ Icc a b := isClosed_Icc.mem_of_tendsto hs (Eventually.of_forall fun n => hu _)
  have ub (n : ℕ) : u n ≤ z :=
    ge_of_tendsto hs ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).mono fun k hk => mono hk)
  have all : Tendsto u atTop (𝓝 z) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hs ε hε
    refine ⟨φ N,fun n hn => lt_of_le_of_lt ?_ (hN N le_rfl)⟩
    simp only [comp_apply,dist_eq_norm'] 
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (sub_nonneg.mpr (ub n)),abs_of_nonneg (sub_nonneg.mpr (ub _))]
    exact sub_le_sub_left (mono hn) _
  have hlimT := (ht z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨all, Eventually.of_forall hu⟩)
  have htail : Tendsto (fun n : ℕ => T (u n)) atTop (𝓝 z) := by
    simpa only [Function.comp_def,← step] using (all.comp (tendsto_add_atTop_nat 1))
  refine ⟨z,hz,tendsto_nhds_unique hlimT htail,mono,all,?_⟩
  intro v hv hfix
  have hall (n : ℕ) : u n ≤ v := by
    induction n with
    | zero => exact hv.1
    | succ n ih => rw [step,← hfix]; exact hm (hu n) hv ih
  exact le_of_tendsto' all hall

end PDELib.Variational.CompactMonotoneIteration
