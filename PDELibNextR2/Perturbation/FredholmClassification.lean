module

public import PDELibNextR2.Perturbation.FredholmReduction

/-! # Classification in the original Banach-space variables
The coordinates and the inverse chart are determined by the Fredholm package
of the state derivative. The result controls all zeroes in a neighbourhood
in the parameter–state space. -/
@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.FredholmReduction
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : E →L[ℝ] F}

/-- Recover the kernel coordinate and complementary state from the physical point. -/
def decompose (D : FredholmPackage T) (u₀ : E) (q : P × E) :
    (P × D.decDom.X₀) × D.decDom.X₁ :=
  let v := (D.decDom.X₀.prodEquivOfIsTopCompl _ D.decDom.isTopCompl.symm).symm (q.2 - u₀)
  ((q.1, v.1), v.2)

omit [NormedSpace ℝ P] in
theorem continuous_decompose (D : FredholmPackage T) (u₀ : E) :
    Continuous (decompose (P := P) D u₀) := by
  let e := D.decDom.X₀.prodEquivOfIsTopCompl _ D.decDom.isTopCompl.symm
  have hv : Continuous (fun q : P × E => e.symm (q.2 - u₀)) :=
    e.symm.continuous.comp (continuous_snd.sub continuous_const)
  exact (continuous_fst.prodMk hv.fst).prodMk hv.snd

theorem point_decompose (D : FredholmPackage T) (u₀ : E) (q : P × E) :
    point D u₀ (decompose D u₀ q) = q := by
  let e := D.decDom.X₀.prodEquivOfIsTopCompl _ D.decDom.isTopCompl.symm
  rw [point_apply]
  refine Prod.ext rfl ?_
  change u₀ + (((e.symm (q.2 - u₀)).1 : E) + (e.symm (q.2 - u₀)).2) = q.2
  change u₀ + e (e.symm (q.2 - u₀)) = q.2
  rw [e.apply_symm_apply]
  abel

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem decompose_center (D : FredholmPackage T) (u₀ : E) (p₀ : P) :
    decompose D u₀ (p₀,u₀) = ((p₀,0),0) := by simp [decompose]

variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]

/-- Every sufficiently close zero of the original equation is a graph point
whose finite-dimensional obstruction vanishes, and conversely. -/
theorem classify (hT : T.IsFredholm) (f : P × E → F) (p₀ : P) (u₀ : E)
    {n : ℕ∞ω} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f (p₀,u₀)) (hz : f (p₀,u₀) = 0)
    (hder : fderiv ℝ f (p₀,u₀) ∘L inr ℝ P E = T) :
    let D := splitting hT
    ∃ w : P × D.decDom.X₀ → D.decDom.X₁,
      w (p₀,0) = 0 ∧ ContDiffAt ℝ n w (p₀,0) ∧
      ContDiffAt ℝ n (fun z => obstruction D (f (point D u₀ (z,w z)))) (p₀,0) ∧
      ∀ᶠ q in 𝓝 (p₀,u₀), f q = 0 ↔
        let c := decompose D u₀ q
        w c.1 = c.2 ∧ obstruction D (f (point D u₀ (c.1,w c.1))) = 0 := by
  let D := splitting hT
  obtain ⟨w,hw,hs,ho,_,h⟩ := reduction hT f p₀ u₀ hn hf hz hder
  refine ⟨w,hw,hs,ho,?_⟩
  have ht : Tendsto (decompose (P := P) D u₀) (𝓝 (p₀,u₀)) (𝓝 ((p₀,0),0)) := by
    simpa using ((continuous_decompose (P := P) D u₀).continuousAt (x := (p₀,u₀))).tendsto
  filter_upwards [ht.eventually h] with q hq
  simpa only [D,point_decompose] using hq

end PDELib.Perturbation.FredholmReduction
