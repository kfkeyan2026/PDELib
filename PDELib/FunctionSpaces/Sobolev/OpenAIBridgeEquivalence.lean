module

public import PDELib.FunctionSpaces.Sobolev.OpenAIBridge

/-! The public and native OpenAI zero-boundary Sobolev spaces are equivalent.

Coordinate projections give the lower graph-norm bound. Completeness of the
actual public `H10` then makes its image closed. Inverse coordinate transport of
compact smooth tests proves that this image is exactly native `H1Zero`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PDELib.FunctionSpaces.Sobolev.OpenAIBridge
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m + 1))
local notation "C" => CellCoordinates m
variable {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- Recover one actual scalar L² class from a vector-valued L² class. -/
def projectL2 (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure C) →L[ℝ] Lp ℝ 2 (volume : Measure C) :=
  (EuclideanSpace.proj i).compLpL 2 volume

set_option maxHeartbeats 800000 in
theorem projectL2_ae (i : Fin (m + 1)) (u : Lp E 2 (volume : Measure C)) :
    projectL2 i u =ᵐ[volume] fun x => u x i :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).coeFn_compLpL u

theorem norm_projectL2_le (i : Fin (m + 1)) (u : Lp E 2 (volume : Measure C)) :
    ‖projectL2 i u‖ ≤ ‖u‖ := by
  have hp : ‖(EuclideanSpace.proj i : E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using PiLp.norm_apply_le x i
  have h : ‖projectL2 i‖ ≤ 1 := (ContinuousLinearMap.norm_compLpL_le _).trans hp
  exact ((projectL2 i).le_opNorm u).trans
    (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg u))

theorem project_gradientL2 (hΩ : MeasurableSet Ω)
    (u : Fin (m + 1) → DomainL2 Ω) (i : Fin (m + 1)) :
    projectL2 i (gradientL2 hΩ u) = scalarL2 hΩ (u i) := by
  apply Lp.ext
  filter_upwards [projectL2_ae i (gradientL2 hΩ u), gradientL2_ae hΩ u,
    scalarL2_ae hΩ (u i)] with x hp hg hs
  rw [hp, hg, hs]

/-- The bridge cannot decrease the public max component graph norm. -/
theorem norm_le_toH1Pair (hΩ : IsOpen Ω) (u : H10 hΩ) :
    ‖u‖ ≤ ‖toH1Pair hΩ u‖ := by
  change max ‖H10.toL2 hΩ u‖ ‖u.val.val.2‖ ≤ _
  apply max_le
  · rw [← norm_toH1Pair_value hΩ u]
    exact norm_fst_le _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (toH1Pair hΩ u))).mpr
    intro i
    calc
      ‖u.val.val.2 i‖ = ‖scalarL2 hΩ.measurableSet (u.val.val.2 i)‖ :=
        (norm_scalarL2 hΩ.measurableSet _).symm
      _ = ‖projectL2 i (gradientL2 hΩ.measurableSet u.val.val.2)‖ :=
        congrArg norm (project_gradientL2 hΩ.measurableSet _ i).symm
      _ ≤ ‖gradientL2 hΩ.measurableSet u.val.val.2‖ := norm_projectL2_le i _
      _ ≤ ‖toH1Pair hΩ u‖ := norm_snd_le (toH1Pair hΩ u)

theorem toH1Pair_antilipschitz (hΩ : IsOpen Ω) :
    AntilipschitzWith 1 (toH1Pair hΩ) :=
  (toH1Pair hΩ).antilipschitz_of_bound (K := 1) fun u => by
    simpa only [NNReal.coe_one, one_mul] using norm_le_toH1Pair hΩ u

theorem toH1Pair_lipschitz (hΩ : IsOpen Ω) :
    LipschitzWith (m + 1 : ℝ≥0) (toH1Pair hΩ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hd : dist u v = ‖u - v‖ := dist_eq_norm u v
  rw [dist_eq_norm, hd, ← map_sub]
  simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    norm_toH1Pair_le hΩ (u - v)

theorem isClosed_range_toH1Pair (hΩ : IsOpen Ω) :
    IsClosed (range (toH1Pair hΩ)) := by
  apply AntilipschitzWith.isClosed_range (α := H10 hΩ) (β := H1Pair m)
    (f := toH1Pair hΩ) (K := 1) (toH1Pair_antilipschitz hΩ)
  exact (toH1Pair_lipschitz hΩ).uniformContinuous

/-- A native compact smooth coordinate function gives a public compact smooth test. -/
def inverseTest (f : C → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ coordinateDomain Ω) : H1Test Ω where
  toFun := f ∘ coordinates.symm
  smooth := hf.comp coordinates.symm.contDiff
  compact := hc.comp_homeomorph coordinates.symm.toHomeomorph
  support_subset := by
    intro y hy
    have h := hs (tsupport_comp_subset_preimage f coordinates.symm.continuous hy)
    simpa only [coordinateDomain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using h

theorem testFunction_inverseTest (f : C → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ coordinateDomain Ω) :
    testFunction (inverseTest f hf hc hs) = f := by
  funext x
  exact congrArg f (coordinates.symm_apply_apply x)

theorem smoothH1Graph_subset_range (hΩ : IsOpen Ω) :
    smoothH1Graph (coordinateDomain Ω) ⊆ range (toH1Pair hΩ) := by
  rintro p ⟨f, hf, hc, hs, rfl⟩
  let φ : H1Test Ω := inverseTest f hf hc hs
  let u : H10 hΩ := ⟨φ.toH1 hΩ,
    (PDELib.FunctionSpaces.Sobolev.smoothH1Submodule hΩ).le_topologicalClosure ⟨φ, rfl⟩⟩
  refine ⟨u, ?_⟩
  change graph hΩ.measurableSet (φ.toH1 hΩ) = _
  have hφ : testFunction φ = f := testFunction_inverseTest f hf hc hs
  simpa only [hφ] using graph_test hΩ φ

/-- Exact identification, without adding a boundary regularity assumption. -/
theorem range_toH1Pair (hΩ : IsOpen Ω) :
    range (toH1Pair hΩ) = H1Zero (coordinateDomain Ω) := by
  apply Subset.antisymm
  · rintro p ⟨u, rfl⟩
    exact toH1Pair_mem_H1Zero hΩ u
  · exact closure_minimal (smoothH1Graph_subset_range hΩ) (isClosed_range_toH1Pair hΩ)

theorem existsUnique_preimage (hΩ : IsOpen Ω) (p : H1Pair m)
    (hp : p ∈ H1Zero (coordinateDomain Ω)) :
    ∃! u : H10 hΩ, toH1Pair hΩ u = p := by
  obtain ⟨u, hu⟩ := (range_toH1Pair hΩ).symm ▸ hp
  exact ⟨u, hu, fun v hv => toH1Pair_injective hΩ (hv.trans hu.symm)⟩

/-- An equivalence of the actual a.e. Sobolev spaces, with the concrete transport map. -/
def equivH1Zero (hΩ : IsOpen Ω) : H10 hΩ ≃ ↥(H1Zero (coordinateDomain Ω)) :=
  Equiv.ofBijective (fun u => ⟨toH1Pair hΩ u, toH1Pair_mem_H1Zero hΩ u⟩) ⟨by
    intro u v huv
    exact toH1Pair_injective hΩ (congrArg Subtype.val huv), by
    rintro ⟨p, hp⟩
    obtain ⟨u, hu, _⟩ := existsUnique_preimage hΩ p hp
    exact ⟨u, Subtype.ext hu⟩⟩

theorem equivH1Zero_apply (hΩ : IsOpen Ω) (u : H10 hΩ) :
    (equivH1Zero hΩ u).val = toH1Pair hΩ u := rfl

end PDELib.FunctionSpaces.Sobolev.OpenAIBridge
