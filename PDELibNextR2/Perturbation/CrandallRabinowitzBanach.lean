module
public import PDELibNextR2.Perturbation.FredholmCrossing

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

private theorem branch_tangent (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀) (u₀ : E) (p₀ : ℝ)
    (w : ℝ × D.decDom.X₀ → D.decDom.X₁) (hw : ∀ᶠ p in 𝓝 p₀, w (p,0) = 0)
    (hreg : DifferentiableAt ℝ w (p₀,0)) (hs : correctionSlope D e w p₀ = 0)
    (b : ℝ → ℝ) (hb : b 0 = p₀) (hb' : DifferentiableAt ℝ b 0) :
    HasDerivAt (fun s => (reconstruct D e u₀ w (s,b s)).2) (e 1 : E) 0 := by
  let Dw := fderiv ℝ w (p₀,0)
  have hp : Dw (1,0) = 0 := by
    have h := hreg.hasFDerivAt.comp_hasDerivAt p₀
      ((hasDerivAt_id p₀).prodMk (hasDerivAt_const p₀ (0:D.decDom.X₀)))
    exact h.unique ((hasDerivAt_const p₀ (0:D.decDom.X₁)).congr_of_eventuallyEq hw)
  have hsum : Dw (deriv b 0,e 1) = 0 := by
    rw [show (deriv b 0,e 1) = deriv b 0 • ((1:ℝ),(0:D.decDom.X₀)) + (0,e 1) by simp,
      map_add,map_smul,hp,smul_zero,zero_add]
    exact hs
  have hd := e.toContinuousLinearMap.hasFDerivAt (x := (0:ℝ)) |>.hasDerivAt
  have hw' := (show DifferentiableAt ℝ w (b 0,e 0) by simpa [hb] using hreg).hasFDerivAt.comp_hasDerivAt
    0 (hb'.hasDerivAt.prodMk hd)
  have hC : HasDerivAt (fun s => w (b s,e s)) 0 0 := by
    have hw'' : HasDerivAt (fun s => w (b s,e s)) (Dw (deriv b 0,e 1)) 0 := by
      simpa only [hb,map_zero,ContinuousLinearEquiv.coe_coe,Dw,Function.comp_def] using hw'
    rwa [hsum] at hw''
  have hstate := ((D.decDom.X₀.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd).add
    (D.decDom.X₁.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hC)).const_add u₀
  simpa only [reconstruct,point_apply,ContinuousLinearEquiv.coe_coe,Submodule.subtypeL_apply,
    map_zero,Submodule.coe_zero,add_zero,Function.comp_apply,Pi.add_apply] using hstate

/-- Amplitude of the kernel component of a state displacement. -/
def kernelAmplitude (D : FredholmPackage T) (e : ℝ ≃L[ℝ] D.decDom.X₀) (v : E) : ℝ :=
  e.symm ((domainEquiv D).symm v).1

variable [CompleteSpace E] [CompleteSpace F]

/-- From a one-dimensional kernel and cokernel and the original mixed
derivative outside the range, construct the nontrivial branch and classify
every sufficiently close solution of the original equation. -/
theorem original_bifurcation (hFred : T.IsFredholm)
    (e : ℝ ≃L[ℝ] (FredholmReduction.splitting hFred).decDom.X₀)
    (k : (FredholmReduction.splitting hFred).decCodom.X₀ ≃L[ℝ] ℝ)
    (f : ℝ × E → F) (p₀ : ℝ) (u₀ : E)
    (hf : ContDiffAt ℝ 2 f (p₀,u₀)) (hline : ∀ᶠ p in 𝓝 p₀, f (p,u₀) = 0)
    (hT : fderiv ℝ f (p₀,u₀) ∘L inr ℝ ℝ E = T)
    (hcross : mixedDerivative f p₀ u₀ (e 1) ∉ T.range) :
    ∃ (b : ℝ → ℝ) (u : ℝ → E), b 0 = p₀ ∧ u 0 = u₀ ∧ ContDiffAt ℝ 1 b 0 ∧
      ContDiffAt ℝ 1 u 0 ∧ HasDerivAt u (e 1 : E) 0 ∧
      (∀ᶠ s in 𝓝[≠] (0:ℝ), u s ≠ u₀ ∧ f (b s,u s) = 0) ∧
      ∀ᶠ q in 𝓝 (p₀,u₀), let s := kernelAmplitude (FredholmReduction.splitting hFred) e (q.2-u₀)
        f q = 0 ↔ q.2 = u₀ ∨ (q.1 = b s ∧ q.2 = u s) := by
  let D := FredholmReduction.splitting hFred
  obtain ⟨w,hw,hreg,hG,hsolve,hclass⟩ := FredholmReduction.reduction hFred f p₀ u₀ (by norm_num) hf
    hline.self_of_nhds hT
  let a (z : ℝ × ℝ) := (z.2,e z.1)
  have ha : ContDiff ℝ 2 a := contDiff_snd.prodMk (e.contDiff.comp contDiff_fst)
  have hbase : a (0,p₀) = (p₀,0) := by simp [a]
  let g := reducedScalar D e k f u₀ w
  have hg : ContDiffAt ℝ 2 g (0,p₀) := by
    have hg' := (show ContDiffAt ℝ 2 (fun q => FredholmReduction.obstruction D (f (point D u₀ (q,w q)))) (a (0,p₀)) by rwa [hbase]).comp
      (f := a) (0,p₀) ha.contDiffAt
    exact k.contDiff.contDiffAt.comp (0,p₀) hg'
  have hlinepoint : Tendsto (fun p : ℝ => ((p,(0:D.decDom.X₀)),(0:D.decDom.X₁))) (𝓝 p₀) (𝓝 ((p₀,0),0)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  have hwline : ∀ᶠ p in 𝓝 p₀, w (p,0) = 0 := by
    filter_upwards [hline,hlinepoint.eventually hclass] with p hp hcl
    exact (hcl.mp (by simpa [point_apply] using hp)).1
  have hgl : ∀ᶠ p in 𝓝 p₀, g (0,p) = 0 := by
    filter_upwards [hwline,hline] with p hw' hf'
    simp [g,reducedScalar,reconstruct,point_apply,hw',hf']
  have hs0 := slope_zero D e f p₀ u₀ w hw (hreg.differentiableAt (by norm_num))
    (hf.differentiableAt (by norm_num)) hT hsolve
  have hkernel : amplitudeDerivative g (0,p₀) = 0 := by
    have h := amplitude_at_axis D e k f u₀ w hw (hreg.differentiableAt (by norm_num))
      (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
    have ht : fderiv ℝ f (p₀,u₀) (0,(e 1:E)) = T (e 1) :=
      congrArg (fun B : E →L[ℝ] F => B (e 1)) hT
    simpa only [hs0,Submodule.coe_zero,add_zero,ht,(show T (e 1) = 0 from kills_kernel D (e 1)),
      map_zero] using h
  have hcross' : deriv (fun p => amplitudeDerivative g (0,p)) p₀ ≠ 0 := by
    rw [crossing_formula D e k f p₀ u₀ w hwline hreg hsolve hf hT hg]
    intro he
    exact hcross ((obstruction_zero_iff D _).mp (k.map_eq_zero_iff.mp he))
  obtain ⟨b,hb,hbr,hbs,hbc⟩ := bifurcation_local p₀ hg hgl hkernel hcross'
  let u := fun s => (reconstruct D e u₀ w (s,b s)).2
  have hstate : ContDiffAt ℝ 1 u 0 := by
    have hr : ContDiffAt ℝ 1 w (b 0,e 0) := by simpa [hb] using hreg.of_le one_le_two
    have hwr := hr.comp (f := fun s => (b s,e s)) 0 (hbr.prodMk e.contDiff.contDiffAt)
    have h := (contDiffAt_const (c := u₀)).add ((D.decDom.X₀.subtypeL.contDiff.contDiffAt.comp 0 e.contDiff.contDiffAt).add
      (D.decDom.X₁.subtypeL.contDiff.contDiffAt.comp 0 hwr))
    simpa only [u,reconstruct,point_apply,Function.comp_apply,Submodule.subtypeL_apply,Pi.add_apply] using h
  have hwa : Tendsto (fun z => (a z,w (a z))) (𝓝 (0,p₀)) (𝓝 ((p₀,0),0)) := by
    have ht : Tendsto a (𝓝 (0,p₀)) (𝓝 (p₀,0)) := by simpa only [hbase] using ha.continuous.tendsto (0,p₀)
    simpa only [hw,Function.comp_apply] using ht.prodMk_nhds (hreg.continuousAt.tendsto.comp ht)
  have heq : ∀ᶠ z in 𝓝 ((0:ℝ),p₀), f (reconstruct D e u₀ w z) = 0 ↔ g z = 0 := by
    filter_upwards [hwa.eventually hclass] with z hz
    change f (point D u₀ (a z,w (a z))) = 0 ↔ k (FredholmReduction.obstruction D (f (point D u₀ (a z,w (a z))))) = 0
    simpa only [eq_self,true_and,EmbeddingLike.map_eq_zero_iff] using hz
  have hsb (s : ℝ) : u s - u₀ = domainEquiv D (e s,w (b s,e s)) := by
    simp [u,reconstruct,point_apply,domainEquiv_apply]
  refine ⟨b,u,hb,by simp [u,reconstruct,point_apply,hb,hw],hbr,hstate,
    branch_tangent D e u₀ p₀ w hwline (hreg.differentiableAt (by norm_num)) hs0 b hb
      (hbr.differentiableAt (by norm_num)),?_,?_⟩
  · have ht : Tendsto (fun s : ℝ => (s,b s)) (𝓝 0) (𝓝 (0,p₀)) := by
      simpa only [id_eq,hb] using tendsto_id.prodMk_nhds hbr.continuousAt
    filter_upwards [hbs,(ht.eventually heq).filter_mono nhdsWithin_le_nhds] with s hs hh
    refine ⟨?_,?_⟩
    · intro he
      have hz : domainEquiv D (e s,w (b s,e s)) = 0 := by rw [← hsb,he,sub_self]
      exact hs.1 (e.injective (by simpa using congrArg Prod.fst ((domainEquiv D).map_eq_zero_iff.mp hz)))
    · simpa only [reconstruct,point_apply,u] using hh.mpr hs.2
  · let c := fun q : ℝ × E => (domainEquiv D).symm (q.2-u₀)
    let J := fun q : ℝ × E => ((q.1,(c q).1),(c q).2)
    let S := fun q : ℝ × E => (e.symm (c q).1,q.1)
    have hc' : Continuous c := (domainEquiv D).symm.continuous.comp (continuous_snd.sub continuous_const)
    have hJ : Continuous J := (continuous_fst.prodMk hc'.fst).prodMk hc'.snd
    have hS : Continuous S := (e.symm.continuous.comp hc'.fst).prodMk continuous_fst
    have hJ0 : J (p₀,u₀) = ((p₀,0),0) := by simp [J,c]
    have hS0 : S (p₀,u₀) = (0,p₀) := by simp [S,c]
    have hclass' := (show Tendsto J (𝓝 (p₀,u₀)) (𝓝 ((p₀,0),0)) by
      simpa only [hJ0] using hJ.tendsto (p₀,u₀)).eventually hclass
    have hbc' := (show Tendsto S (𝓝 (p₀,u₀)) (𝓝 (0,p₀)) by
      simpa only [hS0] using hS.tendsto (p₀,u₀)).eventually hbc
    filter_upwards [hclass',hbc',(continuous_fst.tendsto (p₀,u₀)).eventually hwline,
      (continuous_fst.tendsto (p₀,u₀)).eventually hline] with q hq hsc hwq hq0
    have hcoord : domainEquiv D (c q) = q.2-u₀ := (domainEquiv D).apply_symm_apply _
    have hpq : point D u₀ (J q) = q := by
      apply Prod.ext
      · simp [J,point_apply]
      · rw [point_apply]
        change u₀ + domainEquiv D (c q) = q.2
        rw [hcoord]
        abel
    let s := e.symm (c q).1
    have hks : e s = (c q).1 := e.apply_symm_apply _
    have hobs : g (S q) = 0 ↔ FredholmReduction.obstruction D (f (point D u₀ ((q.1,(c q).1),w (q.1,(c q).1)))) = 0 := by
      simp [g,reducedScalar,reconstruct,S,e.apply_symm_apply]
    change f q = 0 ↔ q.2 = u₀ ∨ (q.1 = b s ∧ q.2 = u s)
    change g (S q) = 0 ↔ s = 0 ∨ b s = q.1 at hsc
    change f (point D u₀ (J q)) = 0 ↔ w (q.1,(c q).1) = (c q).2 ∧ _ at hq
    rw [hpq] at hq
    constructor
    · intro he
      obtain ⟨hw',hg'⟩ := hq.mp he
      rcases hsc.mp (hobs.mpr hg') with h | h
      · left
        have hk : (c q).1 = 0 := by rw [← hks,h,map_zero]
        rw [hk,hwq] at hw'
        have hc0 : c q = 0 := Prod.ext hk hw'.symm
        exact sub_eq_zero.mp (hcoord.symm.trans (hc0 ▸ map_zero _))
      · right
        refine ⟨h.symm,?_⟩
        apply (add_left_inj (-u₀)).mp
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        rw [hsb,← hcoord,h,hks,hw']
    · rintro (ht | ⟨hbq,huq⟩)
      · rcases q with ⟨p,x⟩
        dsimp at ht hq0 ⊢
        rwa [ht]
      · have hv : c q = (e s,w (b s,e s)) := by
          apply (domainEquiv D).injective
          rw [hcoord,huq,← hsb]
        refine hq.mpr ⟨?_, hobs.mp (hsc.mpr (Or.inr hbq.symm))⟩
        rw [hv,hbq]

end PDELib.Perturbation.FredholmBifurcation
