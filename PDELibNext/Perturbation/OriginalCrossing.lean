module

public import PDELib.Perturbation.SimpleKernelBifurcation
public import PDELib.Perturbation.CompactReduction

/-! # Transversality of the original Dirichlet or Hilbert residual

The mixed derivative is computed by differentiating the original state
linearization in the bifurcation parameter, while keeping the state fixed.
Orthogonal projection eliminates the derivative of the complementary correction.
-/
@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.HilbertReduction
open CrandallRabinowitz
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The original mixed derivative `DₚDᵤ f(p₀,u₀)[v]`. -/
def mixedDerivative (f : ℝ × H → H) (p₀ : ℝ) (u₀ v : H) : H :=
  deriv (fun p => fderiv ℝ f (p,u₀) (0,v)) p₀

/-- The amplitude derivative of the implicitly eliminated complement. -/
def correctionSlope (T : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker)
    (w : ℝ × T.ker → T.kerᗮ) (p : ℝ) : T.kerᗮ :=
  fderiv ℝ w (p,0) (0,e 1)

omit [CompleteSpace H] in
private theorem axisDerivative (T : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker) (u₀ : H)
    (w : ℝ × T.ker → T.kerᗮ) (p : ℝ) (h : DifferentiableAt ℝ w (p,0)) :
    HasDerivAt (fun s => reconstruct T e u₀ w (s,p))
      (0,(e 1 : H) + (correctionSlope T e w p : H)) 0 := by
  have he := e.toContinuousLinearMap.hasFDerivAt (x := (0 : ℝ)) |>.hasDerivAt
  have hw := (show DifferentiableAt ℝ w (p,e 0) by simpa using h).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const 0 p).prodMk he)
  have hσ := (T.ker.subtypeL.hasFDerivAt.comp_hasDerivAt 0 he).add
    (T.kerᗮ.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hw)
  simpa only [reconstruct,point_apply,correctionSlope,ContinuousLinearEquiv.coe_coe,map_zero,
    Submodule.subtypeL_apply,Function.comp_apply,Pi.add_apply] using (hasDerivAt_const (0:ℝ) p).prodMk (hσ.const_add u₀)

/-- The range equation forces the complementary correction to be tangent to zero. -/
theorem slope_zero (T : H →L[ℝ] H) (hself : T.adjoint = T) (hc : IsClosed (T.range : Set H))
    (e : ℝ ≃L[ℝ] T.ker) (f : ℝ × H → H) (p₀ : ℝ) (u₀ : H)
    (w : ℝ × T.ker → T.kerᗮ) (hw : w (p₀,0) = 0) (hreg : DifferentiableAt ℝ w (p₀,0))
    (hf : DifferentiableAt ℝ f (p₀,u₀)) (hT : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ H = T)
    (hs : ∀ᶠ a in 𝓝 (p₀,0), rangePart T f u₀ (a,w a) = 0) :
    correctionSlope T e w p₀ = 0 := by
  let v := correctionSlope T e w p₀
  have hbase : reconstruct T e u₀ w (0,p₀) = (p₀,u₀) := by simp [reconstruct,point_apply,hw]
  have hd := T.kerᗮ.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt 0
    ((show DifferentiableAt ℝ f (reconstruct T e u₀ w (0,p₀)) by rwa [hbase]).hasFDerivAt.comp_hasDerivAt
      0 (axisDerivative T e u₀ w p₀ hreg))
  have hpath : Tendsto (fun s : ℝ => (p₀,e s)) (𝓝 0) (𝓝 (p₀,0)) := by
    simpa only [map_zero] using tendsto_const_nhds.prodMk_nhds (e.continuous.tendsto 0)
  have hv : (fun s => T.kerᗮ.orthogonalProjectionOnto (f (reconstruct T e u₀ w (s,p₀)))) =ᶠ[𝓝 0] 0 :=
    hpath.eventually hs
  have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : T.kerᗮ)).congr_of_eventuallyEq hv)
  have htv : fderiv ℝ f (p₀,u₀) (0,(e 1 : H) + (v:H)) = T ((e 1:H) + (v:H)) :=
    congrArg (fun A : H →L[ℝ] H => A ((e 1:H) + (v:H))) hT
  have he0 : T (e 1) = 0 := (e 1).property
  have hev : complementMap T v = 0 := by
    change T.kerᗮ.orthogonalProjectionOnto (T (v:H)) = 0
    change T.kerᗮ.orthogonalProjectionOnto (fderiv ℝ f (reconstruct T e u₀ w (0,p₀))
      (0, (e 1 : H) + (v:H))) = 0 at h0
    simpa only [hbase,htv,map_add,he0,zero_add] using h0
  exact (complementMap_isInvertible T hself hc).bijective.injective (hev.trans (map_zero _).symm)


/-- First-amplitude derivative on the trivial branch in the chosen kernel coordinate. -/
theorem amplitude_at_axis (T : H →L[ℝ] H) (e : ℝ ≃L[ℝ] T.ker) (f : ℝ × H → H)
    (u₀ : H) (w : ℝ × T.ker → T.kerᗮ) {p : ℝ} (hw : w (p,0) = 0)
    (hr : DifferentiableAt ℝ w (p,0)) (hf : DifferentiableAt ℝ f (p,u₀))
    (hg : DifferentiableAt ℝ (reducedScalar T e f u₀ w) (0,p)) :
    amplitudeDerivative (reducedScalar T e f u₀ w) (0,p) =
      (e.symm.toContinuousLinearMap ∘L T.ker.orthogonalProjectionOnto)
        (fderiv ℝ f (p,u₀) (0,(e 1 : H) + (correctionSlope T e w p : H))) := by
  have he : reconstruct T e u₀ w (0,p) = (p,u₀) := by simp [reconstruct,point_apply,hw]
  let L := e.symm.toContinuousLinearMap ∘L T.ker.orthogonalProjectionOnto
  have h := L.hasFDerivAt.comp_hasDerivAt 0 ((show DifferentiableAt ℝ f
    (reconstruct T e u₀ w (0,p)) by rwa [he]).hasFDerivAt.comp_hasDerivAt 0
      (axisDerivative T e u₀ w p hr))
  have h' := hg.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 p))
  simpa only [he,amplitudeDerivative,L] using h'.unique h

private theorem deriv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → E →L[ℝ] F) {p : ℝ}
    (hA : DifferentiableAt ℝ A p) (v : E) : deriv (fun t => A t v) p = deriv A p v := by
  simpa only [map_zero,add_zero] using (hA.hasDerivAt.clm_apply (hasDerivAt_const p v)).deriv

private theorem differentiate_projected_amplitude {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → (ℝ × E) →L[ℝ] F) (L : F →L[ℝ] ℝ) (c : ℝ → E) (v : E) (p₀ : ℝ)
    (hA : DifferentiableAt ℝ A p₀) (hc : DifferentiableAt ℝ c p₀)
    (hc0 : c p₀ = 0) (hzero : ∀ x : E, L (A p₀ (0,x)) = 0) :
    deriv (fun p => L (A p (0,v + c p))) p₀ =
      L (deriv (fun p => A p (0,v)) p₀) := by
  have hV := (hasDerivAt_const p₀ (0:ℝ)).prodMk (hc.hasDerivAt.const_add v)
  have hcomp := L.hasFDerivAt.comp_hasDerivAt p₀ (hA.hasDerivAt.clm_apply hV)
  rw [deriv_apply_const A hA (0,v)]
  simpa only [Function.comp_def,hc0,add_zero,map_add,hzero] using hcomp.deriv

set_option maxHeartbeats 600000 in
/-- Along any local Lyapunov–Schmidt solution graph the parameter derivative of
the reduced amplitude derivative equals the projected *original* mixed derivative.
The graph inputs only assert regularity, its zero on the trivial line and the
range equation near the base point. -/
theorem crossing_formula (T : H →L[ℝ] H) (hself : T.adjoint = T) (hc : IsClosed (T.range : Set H))
    (e : ℝ ≃L[ℝ] T.ker) (f : ℝ × H → H) (p₀ : ℝ) (u₀ : H)
    (w : ℝ × T.ker → T.kerᗮ) (hw : ∀ᶠ p in 𝓝 p₀, w (p,0) = 0)
    (hreg : ContDiffAt ℝ 2 w (p₀,0))
    (hs : ∀ᶠ a in 𝓝 (p₀,0), rangePart T f u₀ (a,w a) = 0)
    (hf : ContDiffAt ℝ 2 f (p₀,u₀)) (hT : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ H = T)
    (hg : ContDiffAt ℝ 2 (reducedScalar T e f u₀ w) (0,p₀)) :
    deriv (fun p => amplitudeDerivative (reducedScalar T e f u₀ w) (0,p)) p₀ =
      e.symm (T.ker.orthogonalProjectionOnto (mixedDerivative f p₀ u₀ (e 1))) := by
  let A := fun p : ℝ => fderiv ℝ f (p,u₀)
  let c := correctionSlope T e w
  let L := e.symm.toContinuousLinearMap ∘L T.ker.orthogonalProjectionOnto
  have hA : DifferentiableAt ℝ A p₀ :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).comp p₀
      (differentiableAt_id.prodMk (differentiableAt_const u₀))
  have hC : DifferentiableAt ℝ c p₀ := by
    have hw' : ContDiffAt ℝ 1 (fun q : ℝ × T.ker => fderiv ℝ w q (0,e 1)) (p₀,0) :=
      (hreg.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0:ℝ),e 1)))
    exact (hw'.differentiableAt (by norm_num)).comp (f := fun r : ℝ => (r,(0:T.ker))) p₀
      (differentiableAt_id.prodMk (differentiableAt_const (0:T.ker)))
  have hc0 : c p₀ = 0 := slope_zero T hself hc e f p₀ u₀ w hw.self_of_nhds
    (hreg.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)) hT hs
  have hp : ∀ᶠ p in 𝓝 p₀, amplitudeDerivative (reducedScalar T e f u₀ w) (0,p) =
      L (A p (0,(e 1 : H) + (c p : H))) := by
    have hfp : Tendsto (fun p : ℝ => (p,u₀)) (𝓝 p₀) (𝓝 (p₀,u₀)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hwp : Tendsto (fun p : ℝ => (p,(0:T.ker))) (𝓝 p₀) (𝓝 (p₀,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hgp : Tendsto (fun p : ℝ => ((0:ℝ),p)) (𝓝 p₀) (𝓝 (0,p₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hw,hfp.eventually (hf.eventually (by norm_num)),hwp.eventually (hreg.eventually (by norm_num)),
      hgp.eventually (hg.eventually (by norm_num))] with p hw' hf' hr' hg'
    exact amplitude_at_axis T e f u₀ w hw' (hr'.differentiableAt (by norm_num))
      (hf'.differentiableAt (by norm_num)) (hg'.differentiableAt (by norm_num))
  have hzero (v : H) : L (A p₀ (0,v)) = 0 := by
    have hs' : fderiv ℝ f (p₀,u₀) (0,v) = T v := congrArg (fun u : H →L[ℝ] H => u v) hT
    have htv : T.ker.orthogonalProjectionOnto (T v) = 0 :=
      T.ker.orthogonalProjectionOnto_eq_zero_iff.mpr ((range_eq_complement T hself hc) ▸
        LinearMap.mem_range_self T.toLinearMap v)
    simp [L,A,hs',htv]
  let cH : ℝ → H := fun p => (c p : H)
  have hCH : DifferentiableAt ℝ cH p₀ := T.kerᗮ.subtypeL.differentiableAt.comp p₀ hC
  have hC0 : cH p₀ = 0 := by change (c p₀ : H) = 0; rw [hc0,Submodule.coe_zero]
  have he : (fun p => amplitudeDerivative (reducedScalar T e f u₀ w) (0,p)) =ᶠ[𝓝 p₀]
      (fun p => L (A p (0,(e 1:H) + cH p))) := hp
  calc
    _ = deriv (fun p => L (A p (0,(e 1:H) + cH p))) p₀ := he.deriv_eq
    _ = L (deriv (fun p => A p (0,(e 1:H))) p₀) :=
      differentiate_projected_amplitude A L cH (e 1) p₀ hA hCH hC0 hzero
    _ = _ := rfl

end PDELib.Perturbation.HilbertReduction
