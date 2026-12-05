module

public import PDELibNext.Variational.ReflexiveWeakCompactness
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sequences

/-! # 弱序列下半连续泛函的直接法 / Sequential direct method
One bounded nonempty sublevel suffices. Pick one competitor below each rational
level attained by that sublevel, then minimize on the metrizable weak closure
of those countably many competitors. No separability hypothesis on the given
real reflexive space, convexity of the energy, or known minimizing sequence. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter Metric Bornology
namespace PDELib.Variational.Reflexive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued functional is weakly sequentially lower semicontinuous if each
of its real sublevel sets is closed under weakly convergent sequences. -/
def WeakSeqLowerSemicontinuous (J : E → ℝ) : Prop :=
  ∀ t : ℝ, IsSeqClosed {x : WeakSpace ℝ E | J ((toWeakSpace ℝ E).symm x) ≤ t}

/-- The direct method on any real reflexive space with one bounded sublevel.
The hypothesis on the energy only concerns weakly convergent sequences. -/
theorem exists_minimizer (hE : IsReflexive E) {J : E → ℝ} (hJ : WeakSeqLowerSemicontinuous J)
    (a : E) {R : ℝ} (hb : ∀ x, J x ≤ J a → ‖x‖ ≤ R) :
    ∃ u, ‖u‖ ≤ R ∧ ∀ x, J u ≤ J x := by
  classical
  let Q := {q : ℚ // ∃ x : E, J x ≤ J a ∧ J x < (q:ℝ)}
  let pick (q : Q) : E := q.2.choose
  have hp (q : Q) : J (pick q) ≤ J a ∧ J (pick q) < (q.1:ℝ) := q.2.choose_spec
  let S := insert a (range pick)
  have hc : S.Countable := (countable_range pick).insert _
  have hbS : IsBounded S := (isBounded_closedBall (x := (0:E)) (r := R)).subset (by
    rintro x (rfl|⟨q,rfl⟩)
    · simpa using hb _ le_rfl
    · simpa using hb _ (hp q).1)
  let K := closure (toWeakSpace ℝ E '' S)
  obtain ⟨hcK, hm⟩ := countable_weakClosure hE hbS hc
  let : MetrizableSpace K := hm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hcK
  have mem (x : E) (hx : x ∈ S) : toWeakSpace ℝ E x ∈ K :=
    subset_closure (mem_image_of_mem _ hx)
  let test (x : E) (hx : x ∈ S) : K := ⟨_, mem x hx⟩
  let F (p : K) := J ((toWeakSpace ℝ E).symm p.val)
  have hF : LowerSemicontinuous F := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro t
    apply isSeqClosed_iff_isClosed.mp
    intro seq p hu hv
    exact hJ t (x := fun n => (seq n).val) (p := p.val) hu
      (continuous_subtype_val.continuousAt.tendsto.comp hv)
  have aS : a ∈ S := mem_insert _ _
  obtain ⟨u, _, hu⟩ := (hF.lowerSemicontinuousOn univ).exists_isMinOn
    ⟨test a aS, mem_univ _⟩ isCompact_univ
  have best (x : E) (hx : x ∈ S) : F u ≤ J x := hu (mem_univ (test x hx))
  have hmin : ∀ y : E, F u ≤ J y := by
    intro y
    by_contra! hy
    obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hy
    let index : Q := ⟨q,y,hy.le.trans (best a aS),hyq⟩
    have h₁ := (hp index).2
    have h₂ := best (pick index) (mem_insert_of_mem _ (mem_range_self index))
    exact hqu.not_ge (h₂.trans h₁.le)
  exact ⟨(toWeakSpace ℝ E).symm u.val, hb _ (hmin a), hmin⟩

end PDELib.Variational.Reflexive
