module

public import PDELibNextR6.Boundary.AffineDirichlet
public import PDELibNextR6.Boundary.SmoothLiftRegularity
public import PDELib.FunctionSpaces.Sobolev.OpenAIBridgeEquivalence
public import PDELib.Examples.PublicH10Ball

/-! Transport of the constructed affine Poisson solver into the inherited
coordinate weak equation, with source zero extension proved by the concrete
volume-preserving L² map. Original R6 private research code; reuses the credited
PDELib/OpenAI bridge and mathlib L² inner products. -/

@[expose] public noncomputable section
set_option maxHeartbeats 1000000

namespace PDELibNextR6.Boundary.SolverRegularity
open Set Filter MeasureTheory InnerProductSpace
open PDELib.FunctionSpaces.Sobolev OpenAIBridge
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PDELib.Elliptic.Boundary
open AffineDirichlet SmoothLiftRegularity
open scoped ContDiff

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

theorem scalarL2_inner (hΩ : MeasurableSet Ω) (f g : DomainL2 Ω) :
    inner ℝ (scalarL2 hΩ f) (scalarL2 hΩ g) = inner ℝ f g := by
  let e : DomainL2 Ω →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (CellCoordinates m)) :=
    { (scalarL2 hΩ).toLinearMap with norm_map' := norm_scalarL2 hΩ }
  exact e.inner_map_map f g

theorem vectorL2_inner_components
    (u v : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m))) :
    inner ℝ u v = ∑ i : Fin (m + 1), inner ℝ (projectL2 i u) (projectL2 i v) := by
  have hi (i : Fin (m + 1)) : Integrable (fun x => inner ℝ ((projectL2 i u) x)
      ((projectL2 i v) x)) := by
    apply ((Lp.memLp (projectL2 i v)).integrable_mul (Lp.memLp (projectL2 i u))).congr
    exact Eventually.of_forall fun _ => rfl
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  have hu := ae_all_iff.mpr (fun i => projectL2_ae i u)
  have hv := ae_all_iff.mpr (fun i => projectL2_ae i v)
  filter_upwards [hu, hv] with x hx hy
  simp only [PiLp.inner_apply, hx, hy]

theorem graph_gradient_inner (hΩ : IsOpen Ω) (u v : H1 Ω) :
    inner ℝ (graph hΩ.measurableSet u).2 (graph hΩ.measurableSet v).2 =
      inner ℝ (fullGradient u) (fullGradient v) := by
  rw [vectorL2_inner_components, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (projectL2 i (gradientL2 hΩ.measurableSet (fun j => H1.partialL2 j u)))
      (projectL2 i (gradientL2 hΩ.measurableSet (fun j => H1.partialL2 j v))) = _
  rw [project_gradientL2, project_gradientL2, scalarL2_inner]
  rfl

/-- An all-H¹₀-test physical weak solution supplies the actual coordinate
distributional equation. The forcing is explicitly zero-extended and transported. -/
theorem solves_to_weakEquation (hΩ : IsOpen Ω) (u : H1 Ω) (f : DomainL2 Ω)
    (hu : AffineDirichlet.Solves hΩ u f) :
    WeakDivergenceEquation (coordinateDomain Ω) (graph hΩ.measurableSet u).2
      (scalarL2 hΩ.measurableSet f) := by
  intro φ hφ hs hsub
  let t := inverseTest φ hφ hs hsub
  let v : H10 hΩ := ⟨t.toH1 hΩ, (smoothH1Submodule hΩ).le_topologicalClosure ⟨t, rfl⟩⟩
  have ht : graph hΩ.measurableSet (H10.toH1 hΩ v) = smoothH1Pair φ hφ hs := by
    change graph hΩ.measurableSet (t.toH1 hΩ) = _
    have h := graph_test hΩ t
    have he : testFunction t = φ := testFunction_inverseTest φ hφ hs hsub
    simpa only [he] using h
  have hi : inner ℝ (graph hΩ.measurableSet u).2 (smoothH1Pair φ hφ hs).2 =
      inner ℝ (scalarL2 hΩ.measurableSet f) (smoothH1Pair φ hφ hs).1 := by
    rw [← ht, graph_gradient_inner hΩ]
    change inner ℝ (fullGradient u) (DirichletGradient.gradient hΩ v) =
      inner ℝ (scalarL2 hΩ.measurableSet f) (scalarL2 hΩ.measurableSet (H10.toL2 hΩ v))
    rw [scalarL2_inner]
    exact hu v
  have hl : inner ℝ (graph hΩ.measurableSet u).2 (smoothH1Pair φ hφ hs).2 =
      ∫ x, inner ℝ ((graph hΩ.measurableSet u).2 x) (cellGradient φ x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothH1Pair_gradient_ae φ hφ hs] with x hx
    rw [hx]
  have hr : inner ℝ (scalarL2 hΩ.measurableSet f) (smoothH1Pair φ hφ hs).1 =
      ∫ x, scalarL2 hΩ.measurableSet f x * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothH1Pair_value_ae φ hφ hs] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  exact hl.symm.trans (hi.trans hr)

/-- The actual weak derivative representatives of any public H¹ element in
the fixed volume-preserving coordinates. -/
def publicGradient (u : H1 Ω) : CellCoordinates m → CellVectors m :=
  fun x => WithLp.toLp 2 (fun i => H1.partialL2 i u (coordinates x))

theorem graph_gradient_ae_on (hΩ : IsOpen Ω) (u : H1 Ω) :
    ∀ᵐ x ∂volume, x ∈ coordinateDomain Ω →
      (graph hΩ.measurableSet u).2 x = publicGradient u x := by
  filter_upwards [gradientL2_ae hΩ.measurableSet (fun i => H1.partialL2 i u)] with x hx
  intro hxΩ
  change gradientL2 hΩ.measurableSet (fun i => H1.partialL2 i u) x = _
  rw [hx]
  ext i
  change Ω.indicator (H1.partialL2 i u) (coordinates x) = H1.partialL2 i u (coordinates x)
  exact indicator_of_mem (show coordinates x ∈ Ω from hxΩ) (H1.partialL2 i u)

def smoothLift (hΩ : IsOpen Ω) (ψ : CellCoordinates m → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) : H1 Ω :=
  (W1pWitness.ofContDiffHasCompactSupport (p := 2) (by norm_num) hΩ
    (hψ.comp coordinates.symm.contDiff) (hs.comp_homeomorph coordinates.symm.toHomeomorph)).toH1

theorem smoothLift_gradient_ae_on (hΩ : IsOpen Ω) (ψ : CellCoordinates m → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∀ᵐ x ∂volume, x ∈ coordinateDomain Ω →
      (graph hΩ.measurableSet (smoothLift hΩ ψ hψ hs)).2 x = cellGradient ψ x := by
  let w := W1pWitness.ofContDiffHasCompactSupport (p := 2) (by norm_num) hΩ
    (hψ.comp coordinates.symm.contDiff) (hs.comp_homeomorph coordinates.symm.toHomeomorph)
  have hp (i : Fin (m + 1)) : ∀ᵐ x ∂volume, x ∈ coordinateDomain Ω →
      H1.partialL2 i w.toH1 (coordinates x) = cellGradient ψ x i := by
    have hy := (ae_restrict_iff' hΩ.measurableSet).mp (w.toH1_partialL2_ae i)
    filter_upwards [coordinates_measurePreserving.quasiMeasurePreserving.ae hy] with x hx
    intro hxΩ
    rw [hx hxΩ]
    change (fderiv ℝ (ψ ∘ coordinates.symm) (coordinates x)) (EuclideanSpace.single i 1) = _
    rw [fderiv_comp _ (hψ.differentiable (by simp) _) coordinates.symm.differentiableAt,
      coordinates.symm.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, cellGradient_apply]
    rfl
  filter_upwards [graph_gradient_ae_on hΩ (smoothLift hΩ ψ hψ hs), ae_all_iff.mpr hp]
    with x hx hp
  intro hxΩ
  rw [hx hxΩ]
  ext i
  exact hp i hxΩ

/-- The constructed affine Poisson solution has actual local Cartesian H²
regularity at a regular boundary point. There is no weak-equation premise:
the solver, test transport, source zero extension, smooth lift subtraction and
curved-boundary estimate are connected in this theorem. -/
theorem solutionOperator_local_cartesianH2
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < ((m + 1 : ℕ) : ℝ))
    (ψ : CellCoordinates m → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (r : CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hdom : coordinateDomain Ω = {z | r z < 0})
    {W : Set (CellCoordinates m)} (hW : IsOpen W) (f : DomainL2 Ω)
    {x : CellCoordinates m} (hx : x ∈ W) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ N : Set (CellCoordinates m), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧
      ∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume (coordinateDomain Ω ∩ N) (Pi.single j 1)
          (publicGradient (solutionOperator hΩ hb hd (smoothLift hΩ ψ hψ hs, f))) d := by
  let g := smoothLift hΩ ψ hψ hs
  let s := solutionOperator hΩ hb hd (g, f)
  have hsol := solutionOperator_spec hΩ hb hd g f
  obtain ⟨v, hv⟩ := hsol.1
  have hsum : s = H10.toH1 hΩ v + g := by
    rw [hv]
    dsimp only [s]
    abel
  have hgraph : (graph hΩ.measurableSet s).2 =
      (toH1Pair hΩ v).2 + (graph hΩ.measurableSet g).2 := by
    rw [hsum, map_add]
    rfl
  have hpv : ∀ᵐ z ∂volume, z ∈ coordinateDomain Ω →
      (toH1Pair hΩ v).2 z = publicH10Gradient hΩ v z :=
    (ae_restrict_iff' (isOpen_coordinateDomain hΩ).measurableSet).mp
      (toH1Pair_gradient_ae_on hΩ v)
  have hae : ∀ᵐ z ∂volume, z ∈ coordinateDomain Ω →
      (graph hΩ.measurableSet s).2 z = publicH10Gradient hΩ v z + cellGradient ψ z := by
    filter_upwards [Lp.coeFn_add (toH1Pair hΩ v).2 (graph hΩ.measurableSet g).2,
      hpv, smoothLift_gradient_ae_on hΩ ψ hψ hs] with z hz hvz hgz
    intro hzΩ
    rw [hgraph, hz]
    change (toH1Pair hΩ v).2 z + (graph hΩ.measurableSet g).2 z = _
    rw [hvz hzΩ, hgz hzΩ]
  have he : WeakDivergenceEquation (W ∩ coordinateDomain Ω)
      (fun z => publicH10Gradient hΩ v z + cellGradient ψ z) (scalarL2 hΩ.measurableSet f) := by
    apply weakEquation_congr_on (solves_to_weakEquation hΩ s f hsol.2) inter_subset_right
    · filter_upwards [hae] with z hz
      exact fun hzW => (hz hzW.2).symm
    · exact Eventually.of_forall fun _ _ => rfl
  obtain ⟨N, hN, hxN, hNW, hder⟩ := curved_smooth_lift_local_cartesianH2
    hΩ v ψ hψ hs r hr hdom hW (scalarL2 hΩ.measurableSet f) he hx hrx hreg
  refine ⟨N, hN, hxN, hNW, fun j => ?_⟩
  obtain ⟨dv, hdv⟩ := hder j
  refine ⟨dv, hdv.congr_on volume ?_ (Eventually.of_forall fun _ _ => rfl)⟩
  filter_upwards [hae, graph_gradient_ae_on hΩ s] with z hz hzs
  exact fun hzN => (hz hzN.1).symm.trans (hzs hzN.1)

/-- A concrete smooth bounded domain test of the whole constructed-solver chain:
arbitrary L² forcing and an arbitrary compact smooth boundary lift on the actual
three-dimensional unit ball, at every point of its sphere. -/
theorem unitBall_solver_boundary_H2
    (ψ : CellCoordinates 2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (f : DomainL2 (PDELib.Examples.publicUnitBall 2))
    {x : CellCoordinates 2} (hx : ‖coordinates x‖ = 1) :
    ∃ N : Set (CellCoordinates 2), IsOpen N ∧ x ∈ N ∧
      ∀ j : Fin 3, ∃ d : Lp (CellVectors 2) 2 (volume : Measure (CellCoordinates 2)),
        HasWeakDirectionalDerivativeOn volume
          (coordinateDomain (PDELib.Examples.publicUnitBall 2) ∩ N) (Pi.single j 1)
          (publicGradient (solutionOperator (PDELib.Examples.isOpen_publicUnitBall 2)
            Metric.isBounded_ball (by norm_num)
            (smoothLift (PDELib.Examples.isOpen_publicUnitBall 2) ψ hψ hs, f))) d := by
  have hrx : unitBallDefiningFunction x = 0 := by
    rw [PDELib.Examples.unitBallDefiningFunction_eq_norm_sq, hx]
    norm_num
  obtain ⟨N, hN, hxN, _, hder⟩ := solutionOperator_local_cartesianH2
    (PDELib.Examples.isOpen_publicUnitBall 2) Metric.isBounded_ball (by norm_num)
    ψ hψ hs unitBallDefiningFunction contDiff_unitBallDefiningFunction
    PDELib.Examples.coordinateDomain_publicUnitBall isOpen_univ f (mem_univ x) hrx
    (unitBall_boundary_fderiv_ne_zero hrx)
  exact ⟨N, hN, hxN, hder⟩

end PDELibNextR6.Boundary.SolverRegularity
