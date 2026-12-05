module
public import PDELibNextR2.Perturbation.FredholmReduction
public import PDELib.Perturbation.LocalBifurcation

/-! # Simple kernel and cokernel of an arbitrary Banach Fredholm derivative
A scalar coordinate on the cokernel kills the image of the state derivative.
The domain and codomain may be different Banach spaces. -/
@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.FredholmBifurcation
open CrandallRabinowitz
open FredholmReduction (point point_apply)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : E →L[ℝ] F}

/-- Domain coordinates in the kernel and its topological complement. -/
def domainEquiv (D : FredholmPackage T) :=
  D.decDom.X₀.prodEquivOfIsTopCompl D.decDom.X₁ D.decDom.isTopCompl.symm

theorem domainEquiv_apply (D : FredholmPackage T) (x : D.decDom.X₀ × D.decDom.X₁) :
    domainEquiv D x = (x.1 : E) + x.2 := rfl

/-- Projection to the cokernel coordinate vanishes precisely on the range. -/
theorem obstruction_zero_iff (D : FredholmPackage T) (y : F) :
    FredholmReduction.obstruction D y = 0 ↔ y ∈ T.range := by
  rw [D.range_eq]
  exact Submodule.projectionOntoL_apply_eq_zero_iff D.decCodom.isTopCompl.symm

theorem kills_kernel (D : FredholmPackage T) (x : D.decDom.X₀) : T x = 0 := by
  exact (SetLike.ext_iff.mp D.ker_eq (x : E)).mpr x.property

/-- Return from the amplitude and complementary graph to the original state. -/
def reconstruct (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀) (u₀ : E)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (z : ℝ × ℝ) : ℝ × E :=
  point D u₀ ((z.2,e z.1),w (z.2,e z.1))

/-- Scalar residual in the one-dimensional cokernel. -/
def reducedScalar (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀)
    (k : D.decCodom.X₀ ≃L[ℝ] ℝ) (f : ℝ × E → F) (u₀ : E)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (z : ℝ × ℝ) : ℝ :=
  k (FredholmReduction.obstruction D (f (reconstruct D e u₀ w z)))

/-- The original mixed derivative `DₚDᵤ f(p₀,u₀)[v]`. -/
def mixedDerivative (f : ℝ × E → F) (p₀ : ℝ) (u₀ v : E) : F :=
  deriv (fun p => fderiv ℝ f (p,u₀) (0,v)) p₀

/-- The amplitude derivative of the implicitly eliminated complement. -/
def correctionSlope (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (p : ℝ) : D.decDom.X₁ :=
  fderiv ℝ w (p,0) (0,e 1)

private theorem axisDerivative (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀) (u₀ : E)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (p : ℝ) (h : DifferentiableAt ℝ w (p,0)) :
    HasDerivAt (fun s => reconstruct D e u₀ w (s,p))
      (0,(e 1 : E) + (correctionSlope D e w p : E)) 0 := by
  have he := e.toContinuousLinearMap.hasFDerivAt (x := (0 : ℝ)) |>.hasDerivAt
  have hw := (show DifferentiableAt ℝ w (p,e 0) by simpa using h).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const 0 p).prodMk he)
  have hσ := (D.decDom.X₀.subtypeL.hasFDerivAt.comp_hasDerivAt 0 he).add
    (D.decDom.X₁.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hw)
  simpa only [reconstruct,point_apply,correctionSlope,ContinuousLinearEquiv.coe_coe,map_zero,
    Submodule.subtypeL_apply,Function.comp_apply,Pi.add_apply] using (hasDerivAt_const (0:ℝ) p).prodMk (hσ.const_add u₀)

/-- The range equation forces the complementary correction to be tangent to zero. -/
theorem slope_zero (D : FredholmPackage T)
    (e : ℝ ≃L[ℝ] D.decDom.X₀) (f : ℝ × E → F) (p₀ : ℝ) (u₀ : E)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (hw : w (p₀,0) = 0) (hreg : DifferentiableAt ℝ w (p₀,0))
    (hf : DifferentiableAt ℝ f (p₀,u₀)) (hT : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ E = T)
    (hs : ∀ᶠ a in 𝓝 (p₀,0), D.decCodom.proj (f (point D u₀ (a,w a))) = 0) :
    correctionSlope D e w p₀ = 0 := by
  let v := correctionSlope D e w p₀
  have hbase : reconstruct D e u₀ w (0,p₀) = (p₀,u₀) := by simp [reconstruct,point_apply,hw]
  have hd := D.decCodom.proj.hasFDerivAt.comp_hasDerivAt 0
    ((show DifferentiableAt ℝ f (reconstruct D e u₀ w (0,p₀)) by rwa [hbase]).hasFDerivAt.comp_hasDerivAt
      0 (axisDerivative D e u₀ w p₀ hreg))
  have hpath : Tendsto (fun s : ℝ => (p₀,e s)) (𝓝 0) (𝓝 (p₀,0)) := by
    simpa only [map_zero] using tendsto_const_nhds.prodMk_nhds (e.continuous.tendsto 0)
  have hv : (fun s => D.decCodom.proj (f (reconstruct D e u₀ w (s,p₀)))) =ᶠ[𝓝 0] 0 :=
    hpath.eventually hs
  have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : D.decCodom.X₁)).congr_of_eventuallyEq hv)
  have htv : fderiv ℝ f (p₀,u₀) (0,(e 1 : E) + (v:E)) = T ((e 1:E) + (v:E)) :=
    congrArg (fun A : E →L[ℝ] F => A ((e 1:E) + (v:E))) hT
  have he0 : T (e 1) = 0 := kills_kernel D (e 1)
  have hev : (D.decCodom.proj ∘L T ∘L D.decDom.X₁.subtypeL) v = 0 := by
    change D.decCodom.proj (T (v:E)) = 0
    change D.decCodom.proj (fderiv ℝ f (reconstruct D e u₀ w (0,p₀))
      (0, (e 1 : E) + (v:E))) = 0 at h0
    simpa only [hbase,htv,map_add,he0,zero_add] using h0
  rw [FredholmReduction.projected_block] at hev
  exact D.equiv.injective (hev.trans (map_zero _).symm)


/-- First-amplitude derivative on the trivial branch in the chosen kernel coordinate. -/
theorem amplitude_at_axis (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀) (k : D.decCodom.X₀ ≃L[ℝ] ℝ) (f : ℝ × E → F)
    (u₀ : E) (w : ℝ × D.decDom.X₀ → D.decDom.X₁) {p : ℝ} (hw : w (p,0) = 0)
    (hr : DifferentiableAt ℝ w (p,0)) (hf : DifferentiableAt ℝ f (p,u₀))
    (hg : DifferentiableAt ℝ (reducedScalar D e k f u₀ w) (0,p)) :
    amplitudeDerivative (reducedScalar D e k f u₀ w) (0,p) =
      (k.toContinuousLinearMap ∘L FredholmReduction.obstruction D)
        (fderiv ℝ f (p,u₀) (0,(e 1 : E) + (correctionSlope D e w p : E))) := by
  have he : reconstruct D e u₀ w (0,p) = (p,u₀) := by simp [reconstruct,point_apply,hw]
  let L := k.toContinuousLinearMap ∘L FredholmReduction.obstruction D
  have h := L.hasFDerivAt.comp_hasDerivAt 0 ((show DifferentiableAt ℝ f
    (reconstruct D e u₀ w (0,p)) by rwa [he]).hasFDerivAt.comp_hasDerivAt 0
      (axisDerivative D e u₀ w p hr))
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
theorem crossing_formula (D : FredholmPackage T)
    (e : ℝ ≃L[ℝ] D.decDom.X₀) (k : D.decCodom.X₀ ≃L[ℝ] ℝ) (f : ℝ × E → F) (p₀ : ℝ) (u₀ : E)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (hw : ∀ᶠ p in 𝓝 p₀, w (p,0) = 0)
    (hreg : ContDiffAt ℝ 2 w (p₀,0))
    (hs : ∀ᶠ a in 𝓝 (p₀,0), D.decCodom.proj (f (point D u₀ (a,w a))) = 0)
    (hf : ContDiffAt ℝ 2 f (p₀,u₀)) (hT : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ E = T)
    (hg : ContDiffAt ℝ 2 (reducedScalar D e k f u₀ w) (0,p₀)) :
    deriv (fun p => amplitudeDerivative (reducedScalar D e k f u₀ w) (0,p)) p₀ =
      k ((FredholmReduction.obstruction D) (mixedDerivative f p₀ u₀ (e 1))) := by
  let A := fun p : ℝ => fderiv ℝ f (p,u₀)
  let c := correctionSlope D e w
  let L := k.toContinuousLinearMap ∘L FredholmReduction.obstruction D
  have hA : DifferentiableAt ℝ A p₀ :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).comp p₀
      (differentiableAt_id.prodMk (differentiableAt_const u₀))
  have hC : DifferentiableAt ℝ c p₀ := by
    have hw' : ContDiffAt ℝ 1 (fun q : ℝ × D.decDom.X₀ => fderiv ℝ w q (0,e 1)) (p₀,0) :=
      (hreg.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0:ℝ),e 1)))
    exact (hw'.differentiableAt (by norm_num)).comp (f := fun r : ℝ => (r,(0:D.decDom.X₀))) p₀
      (differentiableAt_id.prodMk (differentiableAt_const (0:D.decDom.X₀)))
  have hc0 : c p₀ = 0 := slope_zero D e f p₀ u₀ w hw.self_of_nhds
    (hreg.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)) hT hs
  have hp : ∀ᶠ p in 𝓝 p₀, amplitudeDerivative (reducedScalar D e k f u₀ w) (0,p) =
      L (A p (0,(e 1 : E) + (c p : E))) := by
    have hfp : Tendsto (fun p : ℝ => (p,u₀)) (𝓝 p₀) (𝓝 (p₀,u₀)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hwp : Tendsto (fun p : ℝ => (p,(0:D.decDom.X₀))) (𝓝 p₀) (𝓝 (p₀,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hgp : Tendsto (fun p : ℝ => ((0:ℝ),p)) (𝓝 p₀) (𝓝 (0,p₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hw,hfp.eventually (hf.eventually (by norm_num)),hwp.eventually (hreg.eventually (by norm_num)),
      hgp.eventually (hg.eventually (by norm_num))] with p hw' hf' hr' hg'
    exact amplitude_at_axis D e k f u₀ w hw' (hr'.differentiableAt (by norm_num))
      (hf'.differentiableAt (by norm_num)) (hg'.differentiableAt (by norm_num))
  have hzero (v : E) : L (A p₀ (0,v)) = 0 := by
    have hs' : fderiv ℝ f (p₀,u₀) (0,v) = T v := congrArg (fun u : E →L[ℝ] F => u v) hT
    have htv : (FredholmReduction.obstruction D) (T v) = 0 :=
      (obstruction_zero_iff D _).mpr (LinearMap.mem_range_self T.toLinearMap v)
    simp [L,A,hs',htv]
  let cH : ℝ → E := fun p => (c p : E)
  have hCH : DifferentiableAt ℝ cH p₀ := D.decDom.X₁.subtypeL.differentiableAt.comp p₀ hC
  have hC0 : cH p₀ = 0 := by change (c p₀ : E) = 0; rw [hc0,Submodule.coe_zero]
  have he : (fun p => amplitudeDerivative (reducedScalar D e k f u₀ w) (0,p)) =ᶠ[𝓝 p₀]
      (fun p => L (A p (0,(e 1:E) + cH p))) := hp
  calc
    _ = deriv (fun p => L (A p (0,(e 1:E) + cH p))) p₀ := he.deriv_eq
    _ = L (deriv (fun p => A p (0,(e 1:E))) p₀) :=
      differentiate_projected_amplitude A L cH (e 1) p₀ hA hCH hC0 hzero
    _ = _ := rfl

end PDELib.Perturbation.FredholmBifurcation
