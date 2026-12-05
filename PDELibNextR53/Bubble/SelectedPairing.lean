import PDELibNextR46.Bubble.SourceBridge
import PDELibNextR46.Bubble.SelectedFamily
import PDELibNextR39.Bubble.NonlinearMultiplierPairing
import PDELibNextR36.Bubble.LogDefectL1
import PDELibNextR53.Bubble.GrowingCutoff
import PDELibNextR52.Bubble.FullResponseBound

/-!
# Actual selected nonlinear states tested at arbitrary legal logarithmic widths

Original private PDELib R53 proofs by OpenAI Codex (contributor pairing_r53).
These are the actual R39 residual integrals of the unchanged selected physical
state, evaluated at the logarithm of its actual positive load. Their inverse
matrix recovers all three original multipliers, independently of every legal
test width. The correction term is the actual weak integral, not an assumed
remainder. This does not prove any nonlinear/source leading expansion, reduced
zero, Robin identity, or unaugmented concentrating branch.
Retain all inherited PDELib, Mathlib, and DifferentialGeometry author and
license notices. Personal research only; no external publication or sending.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR53.SelectedPairing
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR36
open PDELibNextR39.NonlinearMultiplierPairing
open PDELibNextR40R.PhysicalLoadCalculus (logLoad)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.SameFamilyResponse (response)
open PDELibNextR50.SameFamilyWeakResponse
  (physicalSelection physicalResponse IsResponse)
open PDELibNextR52.CoefficientDerivativeBound (directionSize)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The logarithmic coordinate of the actual physical load. -/
def detuning (D : Domain) (p : Parameter D) : ℝ :=
  logLoad (matchingLoad D (p.1.val.val.1^2) p.1.val.val.2) p.2

/-- The genuine linear correction integral in each of the three residual rows. -/
def linearPairing (D : Domain) (p : Parameter D) (x : State D) (T : ℝ)
    (i : Fin 3) : ℝ :=
  ∫z, zeroField D (x.1:C(closure D.region,ℝ)) z *
    MultiplierPairing.defect (PDELibNextR28.EnergyJacobi.coefficient
      p.1.val.val.1 p.1.val.val.2)
      (MixedGram.test p.1.val.val.1 T p.1.val.val.2 i) z

/-- Actual source and correction integrals at the actual positive load. -/
def physicalPairings (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (T : ℝ) : Fin 3 → ℝ :=
  pairings D p.1.val.property hd hsep T (detuning D p)
    (x.1:C(closure D.region,ℝ))

/-- Recovery by the genuine source/test matrix, not by projection of the state. -/
def physicalReduced (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (T : ℝ) : Fin 3 → ℝ :=
  reduced D p.1.val.property hd hsep T (detuning D p)
    (x.1:C(closure D.region,ℝ))

/-- This is exactly the correction summand of each original R39 row. -/
theorem physicalPairings_apply (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (T : ℝ) (i : Fin 3) :
    physicalPairings D p hd hsep x T i=linearPairing D p x T i-
      ∫z,PDELibNextR25.DomainContinuousExtension.extend D
        (PDELibNextR38.DetunedData.source D p.1.val.property hd hsep (detuning D p)
          (x.1:C(closure D.region,ℝ))) z*
        MixedGram.test p.1.val.val.1 T p.1.val.val.2 i z := rfl

/-- Physical PDE and moments supply the old Jacobi equation at exact log load. -/
theorem state_jacobi (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    PDELibNextR26.JacobiOperator.IsJacobiSolution D
      (PDELibNextR28.BubblePotentialParameters.potential D p.1.val.val)
      (PDELibNextR38.DetunedData.source D p.1.val.property hd hsep (detuning D p)
        (x.1:C(closure D.region,ℝ)) +
        PDELibNextR29.SmoothBubbleSource.sourceOperator D p.1.val.property
          p.1.val.val.2 x.2)
      (x.1:C(closure D.region,ℝ)) :=
  ((PDELibNextR46.SourceBridge.isState_physical_iff_jacobi D
    p.1.val.property hd hsep p.1.property hℓ x.1 x.2).mp hx).1

/-- Every positive legal width recovers the same original three coefficients. -/
theorem physicalReduced_eq (D : Domain) (p : Parameter D) {d T : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) :
    physicalReduced D p hd hsep x T=x.2 :=
  reduced_eq_coefficients D p.1.val.property hd hsep hT (detuning D p)
    (x.1:C(closure D.region,ℝ)) x.2 (state_jacobi D p hd hsep x hℓ hx) hwide

/-- The inverse used to recover the actual coefficients is one fixed operator. -/
theorem fixed_inverse_recovers (D : Domain) (p : Parameter D) {d T : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) :
    MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0
      (physicalPairings D p hd hsep x T)=x.2 := by
  have H := physicalReduced_eq D p hd hsep x hℓ hx hT hwide
  unfold physicalReduced reduced at H
  rwa [MixedInverse.inverse_eq_unit p.1.val.property hT] at H

/-- In particular both the inverse and the full integral row vector are fixed
on all legal widths for an actual PDE state. -/
theorem physicalPairings_eq_unit (D : Domain) (p : Parameter D) {d T : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) :
    physicalPairings D p hd hsep x T=
      MixedInverse.operator (by norm_num : (0:ℝ)<1) 1 0 x.2 := by
  rw [physicalPairings,pairings_eq_operator D p.1.val.property hd hsep hT
    (detuning D p) (x.1:C(closure D.region,ℝ)) x.2
    (state_jacobi D p hd hsep x hℓ hx) hwide]
  unfold MixedInverse.operator
  rw [MixedGram.matrix_eq_unit p.1.val.property hT]

theorem physicalReduced_independent_width (D : Domain) (p : Parameter D)
    {d T₁ T₂ : ℝ} (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x)
    (hT₁ : 0<T₁) (hT₂ : 0<T₂)
    (hwide₁ : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T₁)⊆D.region)
    (hwide₂ : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T₂)⊆D.region) :
    physicalReduced D p hd hsep x T₁=physicalReduced D p hd hsep x T₂ := by
  rw [physicalReduced_eq D p hd hsep x hℓ hx hT₁ hwide₁,
    physicalReduced_eq D p hd hsep x hℓ hx hT₂ hwide₂]

/-- The remaining reduced-zero condition is precisely the original unaugmented
physical PDE, with the given load rather than an independent detuning datum. -/
theorem actualPDE_iff_reduced_zero (D : Domain) (p : Parameter D) {d T : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) :
    PDELibNextR24.GelfandWeakEquation.WeakOn D.region
      (fun z=>projected D (p.1.val.val.1^2) p.1.val.val.2 z+
        zeroField D (x.1:C(closure D.region,ℝ)) z) p.2 (fun _=>0) ↔
      physicalReduced D p hd hsep x T=0 := by
  have H := total_weak_zero_iff_reduced_zero D p.1.val.property hd hsep hT
    (detuning D p) (x.1:C(closure D.region,ℝ)) x.2
    (state_jacobi D p hd hsep x hℓ hx) hwide
  simpa only [detuning,PDELibNextR46.SourceBridge.load_logLoad D p.1.val.property
    p.1.val.val.2 hℓ,physicalReduced] using H

/-- A non-tautological bound on the actual linear correction integral. -/
theorem linearPairing_bound (D : Domain) (p : Parameter D) {d T : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) (hT : 0<T)
    (i : Fin 3) :
    |linearPairing D p x T i|≤‖x.1‖*LogDefectL1.defectConstant/T := by
  apply LogDefectL1.pairing_bound p.1.val.property _ hT (norm_nonneg _)
    p.1.val.val.2 i
    (zeroField_continuous D (state_jacobi D p hd hsep x hℓ hx))
    (zeroField_bound D (x.1:C(closure D.region,ℝ)))
  have he := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
  have hδ := p.1.val.property
  nlinarith

/-- No new branch is selected: the same accepted family's original multipliers
are recovered at every legal width. -/
theorem selectedReduced_eq (D : Domain) {ρ M K δ₀ T : ℝ}
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hρ : 0<ρ) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) :
    physicalReduced D p hρ (PDELibNextR37.InteriorGeometry.separated D hp.2.1)
      (s p) T=(s p).2 :=
  physicalReduced_eq D p hρ _ (s p) (hf p hp).1 (hf p hp).2.2.1 hT hwide

/-- Only the genuine correction term gains the logarithmic smallness; the
source part of the reduced rows still requires its own expansion. -/
theorem selected_linearPairing_bound (D : Domain) {ρ M K δ₀ T : ℝ}
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hρ : 0<ρ) (hT : 0<T) (i : Fin 3) :
    |linearPairing D p (s p) T i|≤
      (K*p.1.val.val.1)*LogDefectL1.defectConstant/T := by
  apply (linearPairing_bound D p hρ
    (PDELibNextR37.InteriorGeometry.separated D hp.2.1) (s p)
    (hf p hp).1 (hf p hp).2.2.1 hT i).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [(hf p hp).2.1,norm_nonneg (s p).2])
    LogDefectL1.defectConstant_nonneg) hT.le

/-- Actual selected multipliers, with logarithmic width growing and physical
test supports remaining inside the prescribed interior ball. -/
theorem selected_growing_reduced_eq (D : Domain) {ρ M K δ₀ r : ℝ}
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hρ : 0<ρ) (hr : 0<r)
    (hsmall : p.1.val.val.1<r/(2*Real.exp 1))
    (hinside : closedBall p.1.val.val.2 r⊆D.region) :
    physicalReduced D p hρ (PDELibNextR37.InteriorGeometry.separated D hp.2.1)
      (s p) (GrowingCutoff.width r p.1.val.val.1)=(s p).2 ∧
    ∀ i : Fin 3, tsupport (MixedGram.test p.1.val.val.1
      (GrowingCutoff.width r p.1.val.val.1) p.1.val.val.2 i)⊆D.region := by
  constructor
  · apply selectedReduced_eq D hf p hp hρ (GrowingCutoff.width_pos p.1.val.property hsmall)
    simpa only [GrowingCutoff.radius_eq hr p.1.val.property] using hinside
  · intro i
    exact (GrowingCutoff.test_tsupport hr p.1.val.property hsmall p.1.val.val.2 i).trans hinside

/-- Uniform in the moving centre and load, the actual normalized linear
correction integral is bounded by a scale-only quantity tending to zero. -/
theorem selected_normalized_linearPairing_bound (D : Domain) {ρ M K δ₀ r : ℝ}
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hρ : 0<ρ) (hK : 0≤K)
    (hsmall : p.1.val.val.1<r/(2*Real.exp 1)) (i : Fin 3) :
    |linearPairing D p (s p) (GrowingCutoff.width r p.1.val.val.1) i /
      p.1.val.val.1| ≤ K*LogDefectL1.defectConstant/GrowingCutoff.width r p.1.val.val.1 := by
  apply GrowingCutoff.normalized_pairing_bound p.1.val.property hsmall hK
    p.1.val.val.2 i
    (zeroField_continuous D (state_jacobi D p hρ
      (PDELibNextR37.InteriorGeometry.separated D hp.2.1) (s p)
      (hf p hp).1 (hf p hp).2.2.1))
  intro z
  apply (zeroField_bound D ((s p).1:C(closure D.region,ℝ)) z).trans
  change ‖(s p).1‖≤K*p.1.val.val.1
  linarith [(hf p hp).2.1,norm_nonneg (s p).2]

/-- Genuine o(scale) for the actual correction integral of the same selected
family along arbitrary concentrating scales and moving centres and loads.
Only eventual membership in the already constructed physical band is assumed;
the integral conclusion itself is proved from the original defect L¹ estimate. -/
theorem selected_normalized_linearPairing_tendsto_zero
    (D : Domain) {ρ M K δ₀ r : ℝ} {s : Parameter D→State D}
    (hf : HasFamily D ρ M K δ₀ s) (hρ : 0<ρ) (hr : 0<r) (hK : 0≤K)
    {α : Type*} {l : Filter α} (p : α→Parameter D)
    (hp : ∀ᶠ t in l,p t∈AdmissibleSet D ρ M δ₀)
    (hδ : Tendsto (fun t=>(p t).1.val.val.1) l (𝓝[>] (0:ℝ)))
    (i : Fin 3) :
    Tendsto (fun t=>linearPairing D (p t) (s (p t))
      (GrowingCutoff.width r (p t).1.val.val.1) i/(p t).1.val.val.1) l (𝓝 0) := by
  apply GrowingCutoff.normalized_pairing_tendsto_zero hr hK
    (fun t=>(p t).1.val.val.1) (fun t=>(p t).1.val.val.2)
    (fun t=>zeroField D ((s (p t)).1:C(closure D.region,ℝ))) i hδ
  · filter_upwards [hp] with t ht
    exact zeroField_continuous D (state_jacobi D (p t) hρ
      (PDELibNextR37.InteriorGeometry.separated D ht.2.1) (s (p t))
      (hf (p t) ht).1 (hf (p t) ht).2.2.1)
  · filter_upwards [hp] with t ht
    intro z
    apply (zeroField_bound D ((s (p t)).1:C(closure D.region,ℝ)) z).trans
    change ‖(s (p t)).1‖≤K*(p t).1.val.val.1
    linarith [(hf (p t) ht).2.1,norm_nonneg (s (p t)).2]

/-- From domain geometry and the positive band parameters alone: one actual
nonlinear family, retaining its proved first physical response, all three
original multipliers recovered by every legal compact test, and genuine
o(scale) linear correction integrals for the growing tests. This theorem does
not supply a zero of the full reduced vector or a nonlinear/source expansion. -/
theorem exists_same_family_growing_tests (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C K δ₀ : ℝ, 0<C ∧ 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D→State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ p∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        IsState D p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p) ∧
      (∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) ∧
        ∀ h : Coordinates,
          ‖(response D s p h).1‖+‖(response D s p h).2‖≤C*directionSize (coordinates D p) h ∧
          ‖(physicalResponse D s p h).1‖+‖(physicalResponse D s p h).2‖≤
            C*directionSize (coordinates D p) h ∧
          IsResponse D p (s p) h (physicalResponse D s p h) ∧
          ∀ y : State D, IsResponse D p (s p) h y → y=physicalResponse D s p h) ∧
      (∀ (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀) (T : ℝ), 0<T →
        closedBall p.1.val.val.2 ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region →
        physicalReduced D p hρ (PDELibNextR37.InteriorGeometry.separated D hp.2.1)
          (s p) T=(s p).2) ∧
      (∀ (r : ℝ), 0<r → ∀ (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀),
        p.1.val.val.1<r/(2*Real.exp 1) → closedBall p.1.val.val.2 r⊆D.region →
        physicalReduced D p hρ (PDELibNextR37.InteriorGeometry.separated D hp.2.1)
          (s p) (GrowingCutoff.width r p.1.val.val.1)=(s p).2 ∧
        (∀ i : Fin 3, tsupport (MixedGram.test p.1.val.val.1
          (GrowingCutoff.width r p.1.val.val.1) p.1.val.val.2 i)⊆D.region) ∧
        ∀ i : Fin 3,
          |linearPairing D p (s p) (GrowingCutoff.width r p.1.val.val.1) i /
            p.1.val.val.1| ≤
            K*LogDefectL1.defectConstant/GrowingCutoff.width r p.1.val.val.1) ∧
      ∀ (r : ℝ), 0<r → ∀ (p : ℝ→Parameter D),
        (∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀) →
        Tendsto (fun t=>(p t).1.val.val.1) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) →
        ∀ i : Fin 3, Tendsto (fun t=>linearPairing D (p t) (s (p t))
          (GrowingCutoff.width r (p t).1.val.val.1) i/(p t).1.val.val.1)
          (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,K,δ₀,hC,hK,hδ₀,s,hf,hc,hu,hresp⟩ :=
    PDELibNextR52.FullResponseBound.exists_same_family_bounded_response D hρ hM
  refine ⟨C,K,δ₀,hC,hK,hδ₀,s,hf,hc,hu,hresp,?_,?_,?_⟩
  · intro p hp T hT hwide
    exact selectedReduced_eq D hf p hp hρ hT hwide
  · intro r hr p hp hsmall hinside
    obtain ⟨heq,hsupport⟩ := selected_growing_reduced_eq D hf p hp hρ hr hsmall hinside
    exact ⟨heq,hsupport,fun i=>selected_normalized_linearPairing_bound D hf p hp hρ hK.le hsmall i⟩
  · intro r hr p hp hδ i
    exact selected_normalized_linearPairing_tendsto_zero D hf hρ hr hK.le p hp hδ i

end PDELibNextR53.SelectedPairing
