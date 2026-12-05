module
public import PDELib.Elliptic.Boundary.PublicH10
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.SmoothInterior

/-! # Interior bootstrap with local coefficient hypotheses
在任意内部开集，只要求系数在该开集上光滑。弱式使用实际 H¹₀
函数的弱梯度，载荷只属于物理域的 L²。证明从截断后的一致椭圆方程提取各阶弱导数。
The difference-quotient induction is due to the OpenAI/math contributors,
pinned in PDELib 0.7. The localization and the public-space conclusions are new. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PDELib.FunctionSpaces.Sobolev
open PDELib.Elliptic.Boundary

namespace PDELib.Elliptic.LocalCoefficientRegularity
variable {m : ℕ}
variable {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} {W : Set (CellCoordinates m)}

/-- Local coefficients can be cut off even if their exterior values are discontinuous. -/
theorem cutoff_contDiff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Set (CellCoordinates m)} (hV : IsOpen V) {θ : (CellCoordinates m) → ℝ} {a : (CellCoordinates m) → Y} {n : ℕ∞ω}
    (hθ : ContDiff ℝ n θ) (hs : tsupport θ ⊆ V) (ha : ContDiffOn ℝ n a V) :
    ContDiff ℝ n (fun x => θ x • a x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport θ
  · exact hθ.contDiffAt.smul ((ha x (hs hx)).contDiffAt (hV.mem_nhds (hs hx)))
  · apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show θ y = 0 from hy]

private theorem global_pair (hΩ : IsOpen Ω) (u : H10 hΩ) :
    OpenAIBridge.toH1Pair hΩ u ∈ H1Zero univ := by
  apply closure_mono (s := smoothH1Graph (OpenAIBridge.coordinateDomain Ω))
    (t := smoothH1Graph univ) _ (OpenAIBridge.toH1Pair_mem_H1Zero hΩ u)
  rintro q ⟨w, hw, hc, _, hq⟩
  exact ⟨w, hw, hc, subset_univ _, hq⟩

private theorem transported_equation (hΩ : IsOpen Ω) (u : H10 hΩ) (A : (CellCoordinates m) → (CellVectors m) →L[ℝ] (CellVectors m))
    (f : DomainL2 Ω) (he : PublicH10Equation hΩ u W A (fun x => f (OpenAIBridge.coordinates (m := m) x))) :
    WeakDivergenceEquation (W ∩ OpenAIBridge.coordinateDomain Ω) (fun x => A x ((OpenAIBridge.toH1Pair hΩ u).2 x))
      (OpenAIBridge.scalarL2 hΩ.measurableSet f) := by
  apply weakEquation_congr_on ((publicH10Equation_iff hΩ u W A _).mp he) (Subset.rfl)
    (Eventually.of_forall (fun _ _ => rfl))
  filter_upwards [OpenAIBridge.scalarL2_ae hΩ.measurableSet f] with x hx
  intro hxD
  rw [hx, indicator_of_mem (show OpenAIBridge.coordinates x ∈ Ω from hxD.2)]

/-- C¹ interior coefficients and purely L² forcing give genuine weak second
derivatives of the public gradient field's underlying H¹₀ state. -/
theorem hessian (hΩ : IsOpen Ω) (hW : IsOpen W) (u : H10 hΩ)
    (A : (CellCoordinates m) → (CellVectors m) →L[ℝ] (CellVectors m)) (hA : ContDiffOn ℝ 1 A (W ∩ OpenAIBridge.coordinateDomain Ω)) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (W ∩ OpenAIBridge.coordinateDomain Ω), ∀ z, lam * ‖z‖^2 ≤ inner ℝ (A y z) z) (f : DomainL2 Ω)
    (he : PublicH10Equation hΩ u W A (fun y => f (OpenAIBridge.coordinates (m := m) y)))
    {x : (CellCoordinates m)} (hx : x ∈ (W ∩ OpenAIBridge.coordinateDomain Ω)) :
    ∃ V : Set (CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ (W ∩ OpenAIBridge.coordinateDomain Ω) ∧
      ∀ j : Fin (m+1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) (publicH10Gradient hΩ u) d := by
  have hopen := hW.inter (OpenAIBridge.isOpen_coordinateDomain hΩ)
  obtain ⟨θ,U,hU,hxU,hsub,hθ,_,hs,_,hone⟩ := exists_cutoff_with_open_plateau hopen hx
  let B := fun y => θ y • A y
  have hB : ContDiff ℝ 1 B := cutoff_contDiff hopen (hθ.of_le (by simp)) hs hA
  have heq (y) (hy : y ∈ U) : B y = A y := by simp [B,hone y hy]
  have hweak := transported_equation hΩ u A f he
  obtain ⟨V,hV,hxV,hVU,hder⟩ := interior_H1_derivatives_near_point B hB hlam hU
    (fun y hy z => by rw [heq y hy]; exact hell y (hsub hy) z)
    (OpenAIBridge.toH1Pair hΩ u) (global_pair hΩ u) (OpenAIBridge.scalarL2 hΩ.measurableSet f)
    (weakEquation_congr_on hweak hsub
      (Eventually.of_forall (fun y hy => by rw [heq y hy])) (Eventually.of_forall fun _ _ => rfl)) hxU
  refine ⟨V,hV,hxV,hVU.trans hsub,?_⟩
  intro j
  obtain ⟨q,_,_,hd⟩ := hder j
  refine ⟨q.2,hd.congr_on volume ?_ (Eventually.of_forall fun _ _ => rfl)⟩
  have hgrad := (ae_restrict_iff' (OpenAIBridge.isOpen_coordinateDomain hΩ).measurableSet).mp
    (OpenAIBridge.toH1Pair_gradient_ae_on hΩ u)
  filter_upwards [hgrad] with y hy
  exact fun h => hy (hsub (hVU h)).2

set_option maxHeartbeats 1200000 in
/-- If the forcing has k local weak L² derivatives and the coefficients are
smooth on the interior open set, the solution gains two weak derivatives.
The conclusion records k+1 weak derivatives of the actual energy gradient. -/
theorem bootstrap (hΩ : IsOpen Ω) (hW : IsOpen W) (u : H10 hΩ)
    (A : (CellCoordinates m) → (CellVectors m) →L[ℝ] (CellVectors m)) (hA : ContDiffOn ℝ ∞ A (W ∩ OpenAIBridge.coordinateDomain Ω)) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (W ∩ OpenAIBridge.coordinateDomain Ω), ∀ z, lam * ‖z‖^2 ≤ inner ℝ (A y z) z) (k : ℕ) (f : DomainL2 Ω)
    (hf : WeakRegularity (E := ℝ) (W ∩ OpenAIBridge.coordinateDomain Ω) k (OpenAIBridge.scalarL2 hΩ.measurableSet f))
    (he : PublicH10Equation hΩ u W A (fun y => f (OpenAIBridge.coordinates (m := m) y)))
    {x : (CellCoordinates m)} (hx : x ∈ (W ∩ OpenAIBridge.coordinateDomain Ω)) :
    ∃ V : Set (CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ (W ∩ OpenAIBridge.coordinateDomain Ω) ∧
      WeakRegularity (E := CellVectors m) V (k+1) (OpenAIBridge.toH1Pair hΩ u).2 := by
  have hopen := hW.inter (OpenAIBridge.isOpen_coordinateDomain hΩ)
  obtain ⟨θ,U,hU,hxU,hsub,hθ,hc,hs,_,hone⟩ := exists_cutoff_with_open_plateau hopen hx
  let B := fun y => θ y • A y
  have hcompact : HasCompactSupport B := by
    apply hc.mono'
    intro y hy
    apply subset_closure
    change θ y ≠ 0
    intro hzero
    apply hy
    change θ y • A y = 0
    rw [hzero]
    exact zero_smul ℝ (A y)
  have hB : SmoothBounded B := smoothBounded_of_hasCompactSupport (cutoff_contDiff hopen hθ hs hA)
    hcompact
  have heq (y) (hy : y ∈ U) : B y = A y := by simp [B,hone y hy]
  have hweak := transported_equation hΩ u A f he
  obtain ⟨V,hV,hxV,hVU,hr⟩ := interior_regular_near_point B hB hlam k hU
    (fun y hy z => by rw [heq y hy]; exact hell y (hsub hy) z)
    (OpenAIBridge.toH1Pair hΩ u) (global_pair hΩ u) _ (hf.mono_domain hsub)
    (weakEquation_congr_on hweak hsub
      (Eventually.of_forall (fun y hy => by rw [heq y hy])) (Eventually.of_forall fun _ _ => rfl)) hxU
  exact ⟨V,hV,hxV,hVU.trans hsub,hr.gradient⟩

end PDELib.Elliptic.LocalCoefficientRegularity
