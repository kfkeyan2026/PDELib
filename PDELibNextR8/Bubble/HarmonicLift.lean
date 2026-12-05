import PDELibNextR7.Bubble.MovingProjection
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The actual Perron extension as a bounded linear map

Original proofs for the private PDELib project, 2026. We reuse the R4 Perron
construction, its comparison theorem, and R7's geometric domain interface.
The continuous linear map below is the constructed harmonic extension, not an
assumed Poisson solution operator. Its norm bound is the maximum principle.
It transports derivatives of boundary families in the boundary supremum norm
into the closed-domain supremum norm. Parameter differentiability of particular
bubble boundary data still has to be checked separately.
-/
noncomputable section
open Set InnerProductSpace
namespace PDELibNextR8.HarmonicLift
open PDELibNextR7.MovingProjection PDELib.Elliptic.DomainPerron

instance compactClosure (D : Domain) : CompactSpace (closure D.region) :=
  isCompact_iff_compactSpace.mp D.compact

instance compactBoundary (D : Domain) : CompactSpace (frontier D.region) :=
  isCompact_iff_compactSpace.mp (D.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure)

/-- Extend only for feeding the ambient Perron definition. Off-boundary values
are irrelevant by uniqueness; the returned extension is used only on the closure. -/
def boundaryData (D : Domain) (g : C(frontier D.region, ℝ)) (z : ℂ) : ℝ := by
  classical
  exact if hz : z ∈ frontier D.region then g ⟨z,hz⟩ else 0

@[simp] theorem boundaryData_apply (D : Domain) (g : C(frontier D.region, ℝ))
    (z : frontier D.region) : boundaryData D g z = g z := by
  simp [boundaryData, z.property]

theorem boundaryData_continuous (D : Domain) (g : C(frontier D.region, ℝ)) :
    ContinuousOn (boundaryData D g) (frontier D.region) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  ext z
  exact boundaryData_apply D g z

/-- Actual Perron extension, regarded as a continuous function on the closure. -/
def extend (D : Domain) (g : C(frontier D.region, ℝ)) : C(closure D.region, ℝ) where
  toFun z := lift D (boundaryData D g) z
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (lift_spec D (boundaryData_continuous D g)).1.2

@[simp] theorem extend_apply (D : Domain) (g : C(frontier D.region, ℝ))
    (z : closure D.region) : extend D g z = lift D (boundaryData D g) z := rfl

/-- Exact boundary trace for every continuous datum. -/
theorem extend_trace (D : Domain) (g : C(frontier D.region, ℝ))
    (z : frontier D.region) :
    extend D g ⟨z,frontier_subset_closure z.property⟩ = g z := by
  rw [extend_apply, (lift_spec D (boundaryData_continuous D g)).2 z.property]
  exact boundaryData_apply D g z

theorem extend_add (D : Domain) (g h : C(frontier D.region, ℝ)) :
    extend D (g+h) = extend D g+extend D h := by
  apply ContinuousMap.ext
  intro z
  have hg := lift_spec D (boundaryData_continuous D g)
  have hh := lift_spec D (boundaryData_continuous D h)
  have he := envelope_eq D.isOpen D.compact (hg.1.add hh.1)
    (g := boundaryData D (g+h)) (fun x hx => by
      simp only [Pi.add_apply, hg.2 hx, hh.2 hx]
      simp [boundaryData, hx])
  exact he z.property

theorem extend_smul (D : Domain) (c : ℝ) (g : C(frontier D.region, ℝ)) :
    extend D (c • g) = c • extend D g := by
  apply ContinuousMap.ext
  intro z
  have hg := lift_spec D (boundaryData_continuous D g)
  have he := envelope_eq D.isOpen D.compact (hg.1.const_smul c)
    (g := boundaryData D (c • g)) (fun x hx => by
      simp only [Pi.smul_apply, hg.2 hx]
      simp [boundaryData, hx])
  exact he z.property

/-- The maximum principle supplies the operator bound, with no solvability input. -/
theorem norm_extend_le (D : Domain) (g : C(frontier D.region, ℝ)) :
    ‖extend D g‖ ≤ ‖g‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  have H := lift_bounds D (boundaryData_continuous D g)
    (m := -‖g‖) (M := ‖g‖) (fun x hx => by
      rw [show boundaryData D g x = g ⟨x,hx⟩ from boundaryData_apply D g ⟨x,hx⟩]
      exact ⟨g.neg_norm_le_apply _,g.apply_le_norm _⟩) z z.property
  exact abs_le.mpr H

/-- Canonical real bounded linear harmonic-extension operator. -/
def operator (D : Domain) : C(frontier D.region, ℝ) →L[ℝ] C(closure D.region, ℝ) :=
  LinearMap.mkContinuous
    { toFun := extend D
      map_add' := extend_add D
      map_smul' := fun c g => extend_smul D c g }
    1 (fun g => by
      change ‖extend D g‖ ≤ 1 * ‖g‖
      simpa only [one_mul] using norm_extend_le D g)

@[simp] theorem operator_apply (D : Domain) (g : C(frontier D.region, ℝ)) :
    operator D g = extend D g := rfl

theorem norm_operator_le (D : Domain) : ‖operator D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro g
  simpa only [one_mul, operator_apply] using norm_extend_le D g

/-- A genuine Banach-space derivative is transported by the constructed solver.
The input derivative is in the uniform norm on the whole boundary. -/
theorem hasFDerivAt_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Domain) {g : E → C(frontier D.region, ℝ)}
    {g' : E →L[ℝ] C(frontier D.region, ℝ)} {x : E}
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => extend D (g y)) ((operator D).comp g') x :=
  (operator D).hasFDerivAt.comp x hg

/-- Differentiability of all orders also transports without loss. -/
theorem contDiff_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Domain) {g : E → C(frontier D.region, ℝ)} {n : ℕ∞}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun x => extend D (g x)) :=
  (operator D).contDiff.comp hg

end PDELibNextR8.HarmonicLift
