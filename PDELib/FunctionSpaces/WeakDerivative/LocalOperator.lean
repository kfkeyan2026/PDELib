module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Product
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Multiplier
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.CutoffExistence

/-! Local L2 weak product rules for smooth operator fields.

This assembly uses OpenAI/math's genuine distributional operator product rule
and bounded L2 multiplier, together with its smooth open-plateau cutoff. The
operator needs no global bounds. Both the localized field and every derivative
are actual L2 classes, and the derivative formula is retained on the plateau.
No zero-trace or classical differentiability of the input field is assumed.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Compactly supported continuous operator coefficients preserve actual L2. -/
theorem memLp_compact_operator (μ : Measure X)
    {A : X → E →L[ℝ] F} (hA : Continuous A) (hs : HasCompactSupport A)
    (u : Lp E 2 μ) : MemLp (fun x => A x (u x)) 2 μ := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hA
  exact fieldMultiplier_memLp A hA.aestronglyMeasurable (Eventually.of_forall hM) u

/-- A local weakly differentiable L2 field remains so after multiplication by
a C1 operator field, with actual L2 representatives and the explicit product
rule near a specified point. The point may lie on the boundary of `D`.
-/
theorem exists_local_operator_weak_derivatives
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {I : Type*} {D U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (u : Lp E 2 μ) (directions : I → X) (g : I → Lp E 2 μ)
    (hg : ∀ i, HasWeakDirectionalDerivativeOn μ (D ∩ U) (directions i) u (g i)) :
    ∃ (V : Set X) (v : Lp F 2 μ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ᵐ x ∂μ, x ∈ V → v x = A x (u x)) ∧
      (∀ i, ∃ h : Lp F 2 μ,
        HasWeakDirectionalDerivativeOn μ (D ∩ V) (directions i) v h ∧
        (∀ᵐ x ∂μ, x ∈ V →
          h x = A x (g i x) + fderiv ℝ A x (directions i) (u x))) := by
  obtain ⟨η, V, hV, hxV, hVU, hη, hηs, _, _, hηone⟩ :=
    exists_cutoff_with_open_plateau hU hx₀
  let B : X → E →L[ℝ] F := fun x => η x • A x
  have hB : ContDiff ℝ 1 B := (hη.of_le (by simp)).smul hA
  have hBs : HasCompactSupport B := hηs.smul_right
  have hsame (x : X) (hx : x ∈ V) : B =ᶠ[𝓝 x] A := by
    filter_upwards [hV.mem_nhds hx] with y hy
    simp only [B, hηone y hy, one_smul]
  have hBu := memLp_compact_operator μ hB.continuous hBs u
  let v : Lp F 2 μ := hBu.toLp (fun x => B x (u x))
  have hv : v =ᵐ[μ] fun x => B x (u x) := hBu.coeFn_toLp
  refine ⟨V, v, hV, hxV, hVU, ?_, ?_⟩
  · filter_upwards [hv] with x hxx
    intro hx
    rw [hxx, (hsame x hx).eq_of_nhds]
  · intro i
    let C : X → E →L[ℝ] F := fun x => fderiv ℝ B x (directions i)
    have hC : Continuous C := (hB.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hCs : HasCompactSupport C := hBs.fderiv_apply ℝ (directions i)
    have hBi := memLp_compact_operator μ hB.continuous hBs (g i)
    have hCi := memLp_compact_operator μ hC hCs u
    have hsum : MemLp (fun x => B x (g i x) + C x (u x)) 2 μ := hBi.add hCi
    let h : Lp F 2 μ := hsum.toLp (fun x => B x (g i x) + C x (u x))
    have hh : h =ᵐ[μ] fun x => B x (g i x) + C x (u x) := hsum.coeFn_toLp
    refine ⟨h, ?_, ?_⟩
    · have hd := ((hg i).operator_apply μ B hB u (g i)).mono μ
        (show D ∩ V ⊆ D ∩ U from fun _ hx => ⟨hx.1, hVU hx.2⟩)
      apply hd.congr_on μ
      · filter_upwards [hv] with x hx
        exact fun _ => hx.symm
      · filter_upwards [hh] with x hx
        exact fun _ => hx.symm
    · filter_upwards [hh] with x hxx
      intro hx
      rw [hxx, (hsame x hx).eq_of_nhds]
      rw [show C x = fderiv ℝ A x (directions i) from
        congrArg (fun L : X →L[ℝ] (E →L[ℝ] F) => L (directions i)) (hsame x hx).fderiv_eq]

end PDELib.FunctionSpaces.WeakDerivative
