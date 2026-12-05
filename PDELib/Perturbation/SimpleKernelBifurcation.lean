module

public import PDELib.Perturbation.HilbertReduction
public import PDELib.Perturbation.LocalBifurcation

/-! # Scalar bifurcation after orthogonal Hilbert reduction 
利用一维核及约化残量的横截性，得到 Hilbert 空间原方程的非平凡局部分支。
-/
@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.HilbertReduction
open CrandallRabinowitz
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Original parameter and state reconstructed from amplitude and correction. -/
def reconstruct (T : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker) (u₀ : H)
    (w : ℝ × T.ker → T.kerᗮ) (z : ℝ × ℝ) : ℝ × H :=
  point T u₀ ((z.2,e z.1),w (z.2,e z.1))

/-- The scalar obstruction in the chosen coordinate of the simple kernel. -/
def reducedScalar (T : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker) (f : ℝ × H → H) (u₀ : H)
    (w : ℝ × T.ker → T.kerᗮ) (z : ℝ × ℝ) : ℝ :=
  e.symm (T.ker.orthogonalProjectionOnto (f (reconstruct T e u₀ w z)))

/-- For a simple kernel the nonlinear Hilbert equation has a scalar local
residual. A transverse crossing in that residual gives nontrivial solutions
of the original equation for every sufficiently small nonzero amplitude. -/
theorem simpleKernel (T : H →L[ℝ] H) (hself : T.adjoint = T) (hc : IsClosed (T.range : Set H))
    (e : ℝ ≃L[ℝ] T.ker) (f : ℝ × H → H) (p₀ : ℝ) (u₀ : H)
    (hf : ContDiffAt ℝ 2 f (p₀,u₀)) (hline : ∀ᶠ p in 𝓝 p₀, f (p,u₀) = 0)
    (hder : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ H = T) :
    ∃ w : ℝ × T.ker → T.kerᗮ, w (p₀,0) = 0 ∧ ContDiffAt ℝ 2 w (p₀,0) ∧
      let g := reducedScalar T e f u₀ w
      ContDiffAt ℝ 2 g (0,p₀) ∧ (∀ᶠ p in 𝓝 p₀, g (0,p) = 0) ∧
      amplitudeDerivative g (0,p₀) = 0 ∧
      (deriv (fun p => amplitudeDerivative g (0,p)) p₀ ≠ 0 →
        ∃ b : ℝ → ℝ, b 0 = p₀ ∧ ContDiffAt ℝ 1 b 0 ∧
          (∀ᶠ s in 𝓝[≠] (0:ℝ), (reconstruct T e u₀ w (s,b s)).2 ≠ u₀ ∧
            f (reconstruct T e u₀ w (s,b s)) = 0) ∧
          ∀ᶠ z in 𝓝 ((0:ℝ),p₀), f (reconstruct T e u₀ w z) = 0 ↔
            z.1 = 0 ∨ b z.1 = z.2) := by
  obtain ⟨w,hw,hreg,hg,hsolve,hclass⟩ := reduction T hself hc f p₀ u₀ (by norm_num) hf
    hline.self_of_nhds hder
  refine ⟨w,hw,hreg,?_⟩
  let a (z : ℝ × ℝ) := (z.2,e z.1)
  have ha : ContDiff ℝ 2 a := contDiff_snd.prodMk (e.contDiff.comp contDiff_fst)
  have hbase : a (0,p₀) = (p₀,0) := by simp [a]
  have hsg : ContDiffAt ℝ 2 (reducedScalar T e f u₀ w) (0,p₀) := by
    have hg' := (show ContDiffAt ℝ 2 (fun q => obstruction T f u₀ (q,w q)) (a (0,p₀)) by rwa [hbase]).comp
      (f := a) (0,p₀) ha.contDiffAt
    exact e.symm.contDiff.contDiffAt.comp (0,p₀) hg'
  have hlinepoint : Tendsto (fun p : ℝ => ((p,(0:T.ker)),(0:T.kerᗮ))) (𝓝 p₀) (𝓝 ((p₀,0),0)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  have hsl : ∀ᶠ p in 𝓝 p₀, reducedScalar T e f u₀ w (0,p) = 0 := by
    filter_upwards [hline,hlinepoint.eventually hclass] with p hp hcl
    have hpt := (hcl.mp (by simpa [point_apply] using hp)).1
    simp [reducedScalar,reconstruct,point_apply,hpt,hp]
  have hwa : Tendsto (fun z => (a z,w (a z))) (𝓝 (0,p₀)) (𝓝 ((p₀,0),0)) := by
    have ht : Tendsto a (𝓝 (0,p₀)) (𝓝 (p₀,0)) := by simpa only [hbase] using ha.continuous.tendsto (0,p₀)
    simpa only [hw,Function.comp_apply] using ht.prodMk_nhds (hreg.continuousAt.tendsto.comp ht)
  have heq : ∀ᶠ z in 𝓝 ((0:ℝ),p₀), f (reconstruct T e u₀ w z) = 0 ↔ reducedScalar T e f u₀ w z = 0 := by
    filter_upwards [hwa.eventually hclass] with z hz
    change f (point T u₀ (a z,w (a z))) = 0 ↔ e.symm (obstruction T f u₀ (a z,w (a z))) = 0
    simpa only [eq_self,true_and, EmbeddingLike.map_eq_zero_iff] using hz
  have hker : amplitudeDerivative (reducedScalar T e f u₀ w) (0,p₀) = 0 := by
    let σ := fun s : ℝ => u₀ + ((e s : H) + (w (p₀,e s) : H))
    have hσ0 : σ 0 = u₀ := by simp [σ,hw]
    have hwreg : DifferentiableAt ℝ (fun s : ℝ => w (p₀,e s)) 0 := by
      exact (show DifferentiableAt ℝ w (p₀,e 0) by simpa using hreg.differentiableAt (by norm_num)).comp 0
        ((differentiableAt_const p₀).prodMk e.differentiableAt)
    have hσ : DifferentiableAt ℝ σ 0 :=
      ((T.ker.subtypeL.differentiableAt.comp 0 e.differentiableAt).add
        (T.kerᗮ.subtypeL.differentiableAt.comp 0 hwreg)).const_add _
    let L := e.symm.toContinuousLinearMap ∘L T.ker.orthogonalProjectionOnto
    have hF0 : DifferentiableAt ℝ f (p₀,σ 0) := by rw [hσ0]; exact hf.differentiableAt (by norm_num)
    have hchain := L.hasFDerivAt.comp_hasDerivAt 0 (hF0.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 p₀).prodMk hσ.hasDerivAt))
    have heder : fderiv ℝ f (p₀,u₀) (0,deriv σ 0) = T (deriv σ 0) :=
      congrArg (fun A : H →L[ℝ] H => A (deriv σ 0)) hder
    have hzero : T.ker.orthogonalProjectionOnto (T (deriv σ 0)) = 0 :=
      T.ker.orthogonalProjectionOnto_eq_zero_iff.mpr ((range_eq_complement T hself hc) ▸
        LinearMap.mem_range_self T.toLinearMap (deriv σ 0))
    have hflat : HasDerivAt (fun s => reducedScalar T e f u₀ w (s,p₀)) 0 0 := by
      have hd : L (fderiv ℝ f (p₀,σ 0) (0,deriv σ 0)) = 0 := by
        simp only [hσ0,heder,L,comp_apply,hzero,map_zero]
      rw [← hd]
      convert hchain using 1
      funext s
      simp [reducedScalar,reconstruct,point_apply,L,σ]
    have ht := (hsg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 p₀))
    exact ht.unique hflat
  refine ⟨hsg,hsl,hker,fun hcross => ?_⟩
  obtain ⟨b,hb,hr,hs,hcl⟩ := bifurcation_local p₀ hsg hsl hker hcross
  refine ⟨b,hb,hr,?_,heq.and hcl |>.mono fun _ h => h.1.trans h.2⟩
  have ht : Tendsto (fun s : ℝ => (s,b s)) (𝓝 0) (𝓝 (0,p₀)) := by
    simpa only [id_eq,hb] using tendsto_id.prodMk_nhds hr.continuousAt
  filter_upwards [hs,(ht.eventually heq).filter_mono nhdsWithin_le_nhds] with s hs' he
  refine ⟨?_,he.mpr hs'.2⟩
  intro htriv
  have hsum : (e s : H) + (w (b s,e s) : H) = 0 := by
    simpa [reconstruct, point_apply] using htriv
  have hcoord : coordinates T (e s,w (b s,e s)) = 0 := hsum
  exact hs'.1 (e.injective (by simpa using congrArg Prod.fst ((coordinates T).map_eq_zero_iff.mp hcoord)))

end PDELib.Perturbation.HilbertReduction
