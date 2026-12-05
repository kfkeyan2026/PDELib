module

public import PDELib.Elliptic.Boundary.PublicH10
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.SmoothRegularity
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Divergence
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Linear
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.Vector

/-!
Local boundary H² regularity for Poisson's equation with a prescribed smooth
nonzero Dirichlet lift. The zero-boundary remainder is an actual public H10
element; the lift is any globally smooth compact function, without a requirement
that its support lie inside the domain. Its second derivatives and Laplacian
are constructed, and the equation is reduced to the inherited curved-boundary
theorem. No regularity of the unknown solution is assumed.

Original private research extension. Reuses the OpenAI math weak-calculus tools
(Apache-2.0, pinned commit 4eaee87548250b2682affda7d05d947c05554bae) already
adapted and attributed in PDELib, and PDELib's public H10 bridge.
-/

@[expose] public noncomputable section

namespace PDELibNextR6.Boundary.SmoothLiftRegularity
open Set Filter MeasureTheory InnerProductSpace
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PDELib.FunctionSpaces.Sobolev
open PDELib.Elliptic.Boundary
open scoped ContDiff

set_option maxHeartbeats 1000000

variable {m : ℕ}

/-- The actual classical directional derivative of a compact smooth vector
field belongs to L² and is its distributional derivative on every open set. -/
theorem smooth_vector_derivative
    {R : CellCoordinates m → CellVectors m} (hR : ContDiff ℝ ∞ R)
    (hs : HasCompactSupport R) (U : Set (CellCoordinates m)) (j : Fin (m + 1)) :
    MemLp (fun x => fderiv ℝ R x (Pi.single j 1)) 2 volume ∧
      HasWeakDirectionalDerivativeOn volume U (Pi.single j 1) R
        (fun x => fderiv ℝ R x (Pi.single j 1)) := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ R x (Pi.single j 1)) :=
    (hR.fderiv_right (by simp)).clm_apply contDiff_const
  have hg : MemLp (fun x => fderiv ℝ R x (Pi.single j 1)) 2 volume :=
    hd.continuous.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ _)
  refine ⟨hg, HasWeakDirectionalDerivativeOn.of_scalar_components
    (hR.continuous.memLp_of_hasCompactSupport hs) hg ?_⟩
  intro i
  have hi : ContDiff ℝ 1 (fun x => R x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hR.of_le (by simp))
  have he (x : CellCoordinates m) :
      fderiv ℝ (fun y => R y i) x (Pi.single j 1) =
        (fderiv ℝ R x (Pi.single j 1)) i := by
    exact congrArg (fun L => L (Pi.single j 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hR.differentiable (by simp) x).hasFDerivAt).fderiv)
  intro φ hφ hsφ _
  simpa only [RCLike.inner_apply, conj_trivial, ← he, mul_comm] using
    PDELib.External.OpenAI.Analysis.PDE.Green.integral_directional_by_parts hφ hi hsφ
      (Pi.single j 1)

/-- Nonhomogeneous smooth boundary data inherit the genuine boundary H² theorem.
The weak equation is imposed on the total gradient, not on the remainder.
No H² property or inverse estimate is a premise. The conclusion is in the fixed
Cartesian coordinates of the original domain, not in a flattening chart. -/
theorem curved_smooth_lift_local_cartesianH2
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) (u : H10 hΩ)
    (ψ : CellCoordinates m → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : HasCompactSupport ψ)
    (r : CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hdom : OpenAIBridge.coordinateDomain Ω = {z | r z < 0})
    {W : Set (CellCoordinates m)} (hW : IsOpen W)
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (he : WeakDivergenceEquation (W ∩ OpenAIBridge.coordinateDomain Ω)
      (fun z => publicH10Gradient hΩ u z + cellGradient ψ z) f)
    {x : CellCoordinates m} (hx : x ∈ W) (hrx : r x = 0)
    (hreg : fderiv ℝ r x ≠ 0) :
    ∃ N : Set (CellCoordinates m), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧
      ∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume (OpenAIBridge.coordinateDomain Ω ∩ N)
          (Pi.single j 1) (fun z => publicH10Gradient hΩ u z + cellGradient ψ z) d := by
  let p := OpenAIBridge.toH1Pair hΩ u
  let R := cellGradient ψ
  have hR : ContDiff ℝ ∞ R := contDiff_cellGradient hψ
  have hsR : HasCompactSupport R := hasCompactSupport_cellGradient hsψ
  have hRp : MemLp R 2 volume := hR.continuous.memLp_of_hasCompactSupport hsR
  let G (j : Fin (m + 1)) (z : CellCoordinates m) := fderiv ℝ R z (Pi.single j 1)
  have hG (j) : MemLp (G j) 2 volume := (smooth_vector_derivative hR hsR W j).1
  have hder (j) : HasWeakDirectionalDerivativeOn volume
      (W ∩ OpenAIBridge.coordinateDomain Ω) (Pi.single j 1) R (G j) :=
    (smooth_vector_derivative hR hsR _ j).2
  obtain ⟨hb, hdiv⟩ := weak_negative_divergence hRp G hG hder
  let b : Lp ℝ 2 (volume : Measure (CellCoordinates m)) := hb.toLp _
  have hpae : ∀ᵐ z ∂volume, z ∈ OpenAIBridge.coordinateDomain Ω →
      p.2 z = publicH10Gradient hΩ u z :=
    (ae_restrict_iff' (OpenAIBridge.isOpen_coordinateDomain hΩ).measurableSet).mp
      (OpenAIBridge.toH1Pair_gradient_ae_on hΩ u)
  have he' : WeakDivergenceEquation (W ∩ OpenAIBridge.coordinateDomain Ω)
      (fun z => p.2 z + R z) f := by
    apply weakEquation_congr_on he Subset.rfl
    · filter_upwards [hpae] with z hz
      exact fun hzU => congrArg (fun q => q + R z) (hz hzU.2)
    · exact Eventually.of_forall fun _ _ => rfl
  have hz := he'.subtract_flux hdiv (Lp.memLp p.2) hRp (Lp.memLp f) hb
  have hz' : WeakDivergenceEquation (W ∩ OpenAIBridge.coordinateDomain Ω) p.2
      (f - b : Lp ℝ 2 (volume : Measure (CellCoordinates m))) := by
    apply weakEquation_congr_on hz Subset.rfl
    · exact Eventually.of_forall fun _ _ => rfl
    · filter_upwards [Lp.coeFn_sub f b, hb.coeFn_toLp] with z hz hbz
      intro _
      rw [hz]
      change f z - b z = _
      rw [hbz]
  have hpub : PublicH10Equation hΩ u W (fun _ => ContinuousLinearMap.id ℝ _)
      (f - b : Lp ℝ 2 (volume : Measure (CellCoordinates m))) := by
    apply (publicH10Equation_iff hΩ u W _
      (f - b : Lp ℝ 2 (volume : Measure (CellCoordinates m)))).mpr
    exact hz'
  obtain ⟨N, hN, hxN, hNW, hdu⟩ := curved_H10_local_cartesianH2
    hΩ u r hr hdom (fun _ => ContinuousLinearMap.id ℝ _) contDiff_const
    (show (0 : ℝ) < 1 by norm_num) hW
    (fun _ _ _ => by simp) (f - b) hpub hx hrx hreg
  refine ⟨N, hN, hxN, hNW, fun j => ?_⟩
  obtain ⟨du, hdu⟩ := hdu j
  let q : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)) := hRp.toLp R
  let dg : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)) := (hG j).toLp (G j)
  have hdup : HasWeakDirectionalDerivativeOn volume (OpenAIBridge.coordinateDomain Ω ∩ N)
      (Pi.single j 1) p.2 du := by
    apply hdu.congr_on volume _ (Eventually.of_forall fun _ _ => rfl)
    filter_upwards [hpae] with z hz
    exact fun hzU => (hz hzU.1).symm
  have hdq : HasWeakDirectionalDerivativeOn volume (OpenAIBridge.coordinateDomain Ω ∩ N)
      (Pi.single j 1) q dg := by
    apply (smooth_vector_derivative hR hsR _ j).2.congr_on volume
    · filter_upwards [hRp.coeFn_toLp] with z hz
      exact fun _ => hz.symm
    · filter_upwards [(hG j).coeFn_toLp] with z hz
      exact fun _ => hz.symm
  refine ⟨du + dg, (hdup.add_Lp volume hdq).congr_on volume ?_
    (Eventually.of_forall fun _ _ => rfl)⟩
  filter_upwards [Lp.coeFn_add p.2 q, hRp.coeFn_toLp, hpae] with z hz hqz hpz
  intro hzU
  rw [hz]
  change p.2 z + q z = _
  rw [hpz hzU.1, hqz]

end PDELibNextR6.Boundary.SmoothLiftRegularity
