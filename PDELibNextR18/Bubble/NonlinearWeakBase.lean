import PDELibNextR16.Bubble.FullWeak

/-!
# Recovering the actual local nonlinear equation from the proved linear solver

Original private PDELib R18 proofs by OpenAI Codex /root. The conversion below
keeps the three actual Green multipliers and the original physical forcing.
The source and field identities are checked for the constructed fixed point in
NonlinearWeak. They do not assume a PDE inverse or a nonlinear PDE theorem.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR18.NonlinearWeakBase
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR16 FullLinear FullWeak

/-- Original physical forcing, with the actual three multipliers of the
nonlinearly corrected source. None is set to zero by definition. -/
def forcing (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S Q : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region) (x : ℂ) : ℝ :=
  physicalData D (δ^2) ξ S x-
    PDELibNextR13.ScaleDomain.multiplier D hδ ξ Q hball T*ScaleWeakData.correctionSource δ ξ x-
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.cos*
      TranslationWeakProfile.corrector true δ ξ x-
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.sin*
      TranslationWeakProfile.corrector false δ ξ x

theorem forcing_center (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S Q : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region) :
    forcing D hδ ξ T S Q hball ξ=physicalData D (δ^2) ξ S ξ := by
  simp [forcing]

/-- The sign is fixed by the actual adjoint Δ+exp(wholeBubble). All three
integrands are integrable, and the test may include the bubble center. -/
theorem physical_nonlinear_weak_integrable (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (ξ : ℂ) (S Q : WeightedSource.Space D)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r)
    {u : ℂ → ℝ} (hu : Continuous u)
    (hfield : ∀x∈ball ξ (δ*Real.exp T), u x=fullField D hδ ξ T Q hball x)
    (hdata : ∀x∈ball ξ (δ*Real.exp T), physicalData D (δ^2) ξ Q x=
      physicalData D (δ^2) ξ S x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x))
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hfdisk : tsupport f⊆ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => u x*Laplacian.laplacian f x) ∧
    Integrable (fun x : ℂ => Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*f x) ∧
    Integrable (fun x : ℂ => forcing D hδ ξ T S Q hball x*f x) ∧
    (∫x : ℂ,u x*Laplacian.laplacian f x)+
      (∫x : ℂ,Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*f x)=
        ∫x : ℂ,forcing D hδ ξ T S Q hball x*f x := by
  have hV : Continuous (fun x => Real.exp (wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  have hR : Continuous (fun x => remainder (u x)) := by
    unfold remainder
    fun_prop
  let A := fun x : ℂ => u x*Laplacian.laplacian f x
  let B := fun x : ℂ => Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*f x
  let N := fun x : ℂ => Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)*f x
  let L := fun x : ℂ => fullField D hδ ξ T Q hball x*adjoint δ ξ f x
  let G := fun x : ℂ => correctedSource D hδ ξ T Q hball x*f x
  let H := fun x : ℂ => forcing D hδ ξ T S Q hball x*f x
  have hlc : HasCompactSupport (Laplacian.laplacian f) :=
    hs.of_isClosed_subset (isClosed_tsupport _) laplacian_support
  have iA : Integrable A :=
    (hu.mul (laplacian_continuous hf)).integrable_of_hasCompactSupport
      hlc.mul_left
  have iB : Integrable B :=
    ((hV.mul ((Real.continuous_exp.comp hu).sub continuous_const)).mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left
  have iN : Integrable N :=
    ((hV.mul hR).mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left
  obtain ⟨iL,iG,eLG⟩ := FullWeak.physical_weak_integrable D hδ ξ Q hball hr hf hs hfdisk
  change Integrable L at iL
  change Integrable G at iG
  change (∫x : ℂ,L x)=∫x : ℂ,G x at eLG
  have eAB : A+B=L+N := by
    funext x
    by_cases hx : x∈tsupport f
    · have hu' := hfield x (hfdisk hx)
      dsimp only [A,B,L,N,Pi.add_apply]
      rw [←hu']
      unfold adjoint remainder
      ring
    · have hz := image_eq_zero_of_notMem_tsupport hx
      have hl := laplacian_zero_off_support hx
      simp [A,B,L,N,adjoint,hz,hl]
  have eH : G+N=H := by
    funext x
    by_cases hx : x∈tsupport f
    · have hd := hdata x (hfdisk hx)
      dsimp only [G,N,H,correctedSource,forcing,Pi.add_apply]
      rw [hd]
      ring
    · simp [G,N,H,image_eq_zero_of_notMem_tsupport hx]
  have iH : Integrable H := by rw [←eH];exact iG.add iN
  refine ⟨iA,iB,iH,?_⟩
  change (∫x : ℂ,A x)+(∫x : ℂ,B x)=∫x : ℂ,H x
  rw [←integral_add iA iB]
  change (∫x : ℂ,(A+B) x)=_
  rw [eAB]
  change (∫x : ℂ,L x+N x)=_
  rw [integral_add iL iN,eLG,←integral_add iG iN]
  change (∫x : ℂ,(G+N) x)=_
  rw [eH]

end PDELibNextR18.NonlinearWeakBase
