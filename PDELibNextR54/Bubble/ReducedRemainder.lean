import PDELibNextR53.Bubble.SelectedPairing
import PDELibNextR54.Bubble.MixedSourcePairing
import PDELibNextR54.Bubble.NonlinearSourceBound

/-!
# Actual reduced rows and multipliers versus the bare projected defect

Original private PDELib R54 proofs by OpenAI Codex (contributor comparison_r54).
All fields and integrals below come from the actual projected physical PDE,
its original source/test matrix, and the unchanged selected nonlinear family.
Only correction-dependent errors are estimated here. The bare-defect leading
term, its C1 expansion, Robin closure and common multiplier zeros are not
asserted. Preserve all inherited PDELib, Mathlib and DifferentialGeometry
source, author and license notices. Personal research only; no external
publication or sending.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR54.ReducedRemainder
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily
open PDELibNextR53
open PDELibNextR53.SelectedPairing (linearPairing physicalPairings detuning)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.SameFamilyResponse (response)
open PDELibNextR50.SameFamilyWeakResponse (physicalSelection physicalResponse IsResponse)
open PDELibNextR52.CoefficientDerivativeBound (directionSize)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- The actual zero-correction physical defect, with no geometric proof arguments. -/
def bareDefect (D : Domain) (p : Parameter D) : C(closure D.region,ℝ) :=
  PDELibNextR28.BubblePotentialParameters.potential D p.1.val.val-
    PDELibNextR45.PhysicalCoefficients.coefficient D p.1.val.val p.2

/-- The actual physical correction source for the original bubble Jacobi operator. -/
def source (D : Domain) (p : Parameter D) (x : State D) : C(closure D.region,ℝ) :=
  PDELibNextR45.PhysicalCoefficients.coefficient D p.1.val.val p.2 *
    expMap D (x.1:C(closure D.region,ℝ))-
    PDELibNextR28.BubblePotentialParameters.potential D p.1.val.val-
    PDELibNextR28.BubblePotentialParameters.potential D p.1.val.val*
      (x.1:C(closure D.region,ℝ))

/-- Exactly the correction-dependent part of the original source. -/
def increment (D : Domain) (p : Parameter D) (x : State D) : C(closure D.region,ℝ) :=
  source D p x + bareDefect D p

/-- The true bare projected-defect integrals against the three original tests. -/
def barePairings (D : Domain) (p : Parameter D) (T : ℝ) : Fin 3 → ℝ :=
  fun i=>MixedSourcePairing.pairing D p.1.val.val.1 T p.1.val.val.2 i (bareDefect D p)

/-- Proof-independent expression for the original physical residual row vector. -/
def rows (D : Domain) (p : Parameter D) (x : State D) (T : ℝ) : Fin 3 → ℝ :=
  fun i=>linearPairing D p x T i-
    MixedSourcePairing.pairing D p.1.val.val.1 T p.1.val.val.2 i (source D p x)

/-- Actual fixed inverse of the original source/test matrix applied to the bare rows. -/
def bareCoefficients (D : Domain) (p : Parameter D) (T : ℝ) : Fin 3 → ℝ :=
  MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0 (barePairings D p T)

theorem bareDefect_eq (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2) (hℓ : 0<p.2) :
    bareDefect D p=PDELibNextR38.DetunedData.defectMap D p.1.val.property hd hsep
      (detuning D p) := by
  ext z
  simp only [bareDefect,ContinuousMap.sub_apply,
    PDELibNextR38.DetunedData.defectMap_apply,
    PDELibNextR45.PhysicalCoefficients.coefficient_apply D p.1.val.property hd hsep,
    detuning,PDELibNextR46.SourceBridge.load_logLoad D p.1.val.property p.1.val.val.2 hℓ]

theorem source_eq (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2) (x : State D) (hℓ : 0<p.2) :
    source D p x=PDELibNextR38.DetunedData.source D p.1.val.property hd hsep
      (detuning D p) (x.1:C(closure D.region,ℝ)) := by
  have H := PDELibNextR46.SourceBridge.source_balance_map D p.1.val.property hd hsep
    (detuning D p) (x.1:C(closure D.region,ℝ))
  rw [detuning,PDELibNextR46.SourceBridge.load_logLoad D p.1.val.property p.1.val.val.2 hℓ] at H
  exact (eq_sub_iff_add_eq.mpr H).symm

theorem increment_eq (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2) (x : State D) (hℓ : 0<p.2) :
    increment D p x=
      PDELibNextR38.DetunedData.source D p.1.val.property hd hsep (detuning D p)
        (x.1:C(closure D.region,ℝ))-
      PDELibNextR38.DetunedData.source D p.1.val.property hd hsep (detuning D p) 0 := by
  rw [increment,source_eq D p hd hsep x hℓ,bareDefect_eq D p hd hsep hℓ,
    PDELibNextR38.DetunedData.source_zero,sub_neg_eq_add]

theorem rows_eq (D : Domain) (p : Parameter D) {d : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2) (x : State D) (hℓ : 0<p.2) :
    rows D p x=physicalPairings D p hd hsep x := by
  funext T i
  rw [PDELibNextR53.SelectedPairing.physicalPairings_apply]
  simp only [rows,source_eq D p hd hsep x hℓ,MixedSourcePairing.pairing]

/-- Subtraction is justified under the actual supported integral, not by
assuming that the chosen Tietze extension is globally linear. -/
theorem rows_sub_bare (D : Domain) (p : Parameter D) (x : State D) {T : ℝ}
    (hT : 0<T) (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) (i : Fin 3) :
    rows D p x T i-barePairings D p T i=linearPairing D p x T i-
      MixedSourcePairing.pairing D p.1.val.val.1 T p.1.val.val.2 i (increment D p x) := by
  have H := MixedSourcePairing.pairing_sub D p.1.val.property hT p.1.val.val.2
    (source D p x) (-bareDefect D p) hwide i
  rw [sub_neg_eq_add,MixedSourcePairing.pairing_neg D p.1.val.property hT
    p.1.val.val.2 (bareDefect D p) hwide i] at H
  simp only [rows,barePairings,increment]
  rw [H]
  ring

/-- The actual state coefficients are exactly recovered from these same rows. -/
theorem fixed_inverse_rows (D : Domain) (p : Parameter D) {d T : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2) (x : State D)
    (hℓ : 0<p.2) (hx : IsState D p x) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region) :
    MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0 (rows D p x T)=x.2 := by
  rw [rows_eq D p hd hsep x hℓ]
  exact PDELibNextR53.SelectedPairing.fixed_inverse_recovers D p hd hsep x hℓ hx hT hwide

/-- The same actual family supplies a uniform weighted quadratic source bound. -/
theorem exists_selected_increment_bound (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) {s : Parameter D→State D}
    (hf : HasFamily D ρ M K δ₀ s) :
    ∃ C : ℝ,0≤C ∧ ∀(p : Parameter D)(_hp : p∈AdmissibleSet D ρ M δ₀),
      p.1.val.val.1≤1 → M*p.1.val.val.1≤1 → K*p.1.val.val.1≤1 →
      SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2 (increment D p (s p))≤
        C*p.1.val.val.1^2 := by
  obtain ⟨C,hC,H⟩ := NonlinearSourceBound.exists_selected_source_difference_bound D hρ hM hK hf
  refine ⟨C,hC,?_⟩
  intro p hp hδ1 hMδ hKδ
  rw [increment_eq D p hρ (PDELibNextR37.InteriorGeometry.separated D hp.2.1)
    (s p) (hf p hp).1]
  exact H p hp hδ1 hMδ hKδ

/-- Actual residual row minus bare-defect row: linear cutoff error plus the
quadratic nonlinear source difference. The nonlinear norm here is a generic
input; exists_selected_increment_bound derives it for the actual family. -/
theorem row_difference_bound (D : Domain) {ρ M K δ₀ C T : ℝ}
    (hρ : 0<ρ) {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀) (hT : 0<T)
    (hwide : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp T)⊆D.region)
    (hN : SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2
      (increment D p (s p))≤C*p.1.val.val.1^2) (i : Fin 3) :
    |rows D p (s p) T i-barePairings D p T i|≤
      (K*p.1.val.val.1)*LogDefectL1.defectConstant/T+
        SourceNormDual.mass*C*p.1.val.val.1^2 := by
  rw [rows_sub_bare D p (s p) hT hwide i]
  apply (abs_sub _ _).trans
  apply add_le_add (PDELibNextR53.SelectedPairing.selected_linearPairing_bound
    D hf p hp hρ hT i)
  calc
    _ ≤ SourceNormDual.mass*SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2
        (increment D p (s p)) :=
      MixedSourcePairing.pairing_bound D p.1.val.property hT p.1.val.val.2
        (increment D p (s p)) hwide i
    _ ≤ SourceNormDual.mass*(C*p.1.val.val.1^2) :=
      mul_le_mul_of_nonneg_left hN SourceNormDual.mass_pos.le
    _ = _ := by ring

/-- The actual normalized row difference with the original growing tests. -/
def normalizedRows (D : Domain) (p : Parameter D) (x : State D) (r : ℝ) : Fin 3→ℝ :=
  fun i=>(rows D p x (GrowingCutoff.width r p.1.val.val.1) i-
    barePairings D p (GrowingCutoff.width r p.1.val.val.1) i)/p.1.val.val.1

/-- Actual multiplier vector minus the fixed inverse applied to the true bare
integrals, divided by the physical bubble scale. -/
def normalizedCoefficients (D : Domain) (p : Parameter D) (x : State D) (r : ℝ) : Fin 3→ℝ :=
  p.1.val.val.1⁻¹ • (x.2-bareCoefficients D p (GrowingCutoff.width r p.1.val.val.1))

theorem normalized_rows_bound (D : Domain) {ρ M K δ₀ C r : ℝ}
    (hρ : 0<ρ) (hr : 0<r) (hK : 0≤K) (hC : 0≤C)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hsmall : p.1.val.val.1<r/(2*Real.exp 1))
    (hinside : closedBall p.1.val.val.2 r⊆D.region)
    (hN : SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2
      (increment D p (s p))≤C*p.1.val.val.1^2) :
    ‖normalizedRows D p (s p) r‖≤
      K*LogDefectL1.defectConstant/GrowingCutoff.width r p.1.val.val.1+
        SourceNormDual.mass*C*p.1.val.val.1 := by
  have ht := GrowingCutoff.width_pos p.1.val.property hsmall
  have hw : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp (GrowingCutoff.width r p.1.val.val.1))⊆D.region := by
    simpa only [GrowingCutoff.radius_eq hr p.1.val.property] using hinside
  have hpδ := p.1.val.property
  have hm := SourceNormDual.mass_pos
  have hc := LogDefectL1.defectConstant_nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |(rows D p (s p) (GrowingCutoff.width r p.1.val.val.1) i-
    barePairings D p (GrowingCutoff.width r p.1.val.val.1) i)/p.1.val.val.1|≤_
  rw [abs_div,abs_of_pos hpδ]
  calc
    _ ≤ ((K*p.1.val.val.1)*LogDefectL1.defectConstant/GrowingCutoff.width r p.1.val.val.1+
        SourceNormDual.mass*C*p.1.val.val.1^2)/p.1.val.val.1 :=
      div_le_div_of_nonneg_right (row_difference_bound D hρ hf p hp ht hw hN i) hpδ.le
    _ = _ := by field_simp

/-- Exact equality with the original fixed inverse, for the actual PDE state. -/
theorem normalized_coefficients_eq_inverse (D : Domain) (p : Parameter D) {d r : ℝ}
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2) (x : State D)
    (hℓ : 0<p.2) (hx : IsState D p x) (hr : 0<r)
    (hsmall : p.1.val.val.1<r/(2*Real.exp 1))
    (hinside : closedBall p.1.val.val.2 r⊆D.region) :
    normalizedCoefficients D p x r=
      MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0 (normalizedRows D p x r) := by
  have hw : closedBall p.1.val.val.2
      ((2*(p.1.val.val.1*Real.exp 1))*Real.exp (GrowingCutoff.width r p.1.val.val.1))⊆D.region := by
    simpa only [GrowingCutoff.radius_eq hr p.1.val.property] using hinside
  have H := fixed_inverse_rows D p hd hsep x hℓ hx
    (GrowingCutoff.width_pos p.1.val.property hsmall) hw
  have he : normalizedRows D p x r=p.1.val.val.1⁻¹ •
      (rows D p x (GrowingCutoff.width r p.1.val.val.1)-
        barePairings D p (GrowingCutoff.width r p.1.val.val.1)) := by
    ext i
    simp only [normalizedRows,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he,map_smul,map_sub,H]
  rfl

/-- Quantitative control of the original multiplier vector, using the actual
fixed inverse rather than an assumed invertibility constant. -/
theorem normalized_coefficients_bound (D : Domain) {ρ M K δ₀ C r : ℝ}
    (hρ : 0<ρ) (hr : 0<r) (hK : 0≤K) (hC : 0≤C)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hsmall : p.1.val.val.1<r/(2*Real.exp 1))
    (hinside : closedBall p.1.val.val.2 r⊆D.region)
    (hN : SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2
      (increment D p (s p))≤C*p.1.val.val.1^2) :
    ‖normalizedCoefficients D p (s p) r‖≤
      ‖MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0‖*
        (K*LogDefectL1.defectConstant/GrowingCutoff.width r p.1.val.val.1+
          SourceNormDual.mass*C*p.1.val.val.1) := by
  rw [normalized_coefficients_eq_inverse D p hρ
    (PDELibNextR37.InteriorGeometry.separated D hp.2.1) (s p)
    (hf p hp).1 (hf p hp).2.2.1 hr hsmall hinside]
  apply ((MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left
    (normalized_rows_bound D hρ hr hK hC hf p hp hsmall hinside hN) (norm_nonneg _)

/-- Actual normalized row differences tend to zero on the unchanged selected
family. No source remainder estimate or integral limit is an input. -/
theorem selected_normalized_rows_tendsto_zero (D : Domain) {ρ M K δ₀ r : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) (hr : 0<r)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    {α : Type*} {l : Filter α} (p : α→Parameter D)
    (hp : ∀ᶠ t in l,p t∈AdmissibleSet D ρ M δ₀)
    (hδ : Tendsto (fun t=>(p t).1.val.val.1) l (𝓝[>] (0:ℝ)))
    (hinside : ∀ᶠ t in l,closedBall (p t).1.val.val.2 r⊆D.region) :
    Tendsto (fun t=>normalizedRows D (p t) (s (p t)) r) l (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := exists_selected_increment_bound D hρ hM hK hf
  have hz : Tendsto (fun t=>(p t).1.val.val.1) l (𝓝 (0:ℝ)) :=
    hδ.mono_right nhdsWithin_le_nhds
  have h1 : ∀ᶠ t in l,(p t).1.val.val.1≤1 :=
    hz.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  have hm0 : Tendsto (fun t=>M*(p t).1.val.val.1) l (𝓝 0) := by simpa using hz.const_mul M
  have hk0 : Tendsto (fun t=>K*(p t).1.val.val.1) l (𝓝 0) := by simpa using hz.const_mul K
  have hm : ∀ᶠ t in l,M*(p t).1.val.val.1≤1 :=
    hm0.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  have hk : ∀ᶠ t in l,K*(p t).1.val.val.1≤1 :=
    hk0.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  have hs : ∀ᶠ t in l,(p t).1.val.val.1<r/(2*Real.exp 1) :=
    hz.eventually (eventually_lt_nhds (by positivity : (0:ℝ)<r/(2*Real.exp 1)))
  have hfirst : Tendsto (fun t=>K*LogDefectL1.defectConstant/
      GrowingCutoff.width r (p t).1.val.val.1) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      ((GrowingCutoff.inv_width_tendsto_zero hr).comp hδ).const_mul (K*LogDefectL1.defectConstant)
  have hsecond : Tendsto (fun t=>SourceNormDual.mass*C*(p t).1.val.val.1) l (𝓝 0) := by
    simpa using hz.const_mul (SourceNormDual.mass*C)
  apply squeeze_zero_norm' _ (by simpa only [zero_add] using hfirst.add hsecond)
  filter_upwards [hp,h1,hm,hk,hs,hinside] with t ht h1t hmt hkt hst hit
  exact normalized_rows_bound D hρ hr hK hC hf (p t) ht hst hit (H (p t) ht h1t hmt hkt)

/-- The three original multipliers differ from the fixed inverse of the bare
projected-defect integrals by o(scale). This is not a common-zero theorem. -/
theorem selected_normalized_coefficients_tendsto_zero (D : Domain) {ρ M K δ₀ r : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) (hr : 0<r)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s)
    {α : Type*} {l : Filter α} (p : α→Parameter D)
    (hp : ∀ᶠ t in l,p t∈AdmissibleSet D ρ M δ₀)
    (hδ : Tendsto (fun t=>(p t).1.val.val.1) l (𝓝[>] (0:ℝ)))
    (hinside : ∀ᶠ t in l,closedBall (p t).1.val.val.2 r⊆D.region) :
    Tendsto (fun t=>normalizedCoefficients D (p t) (s (p t)) r) l (𝓝 0) := by
  have H := selected_normalized_rows_tendsto_zero D hρ hM hK hr hf p hp hδ hinside
  have H' : Tendsto (fun t=>MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0
      (normalizedRows D (p t) (s (p t)) r)) l (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using
      ((MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0).continuous.tendsto 0).comp H
  apply H'.congr'
  have hs : ∀ᶠ t in l,(p t).1.val.val.1<r/(2*Real.exp 1) :=
    (hδ.mono_right nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (by positivity : (0:ℝ)<r/(2*Real.exp 1)))
  filter_upwards [hp,hs,hinside] with t ht hst hit
  exact (normalized_coefficients_eq_inverse D (p t) hρ
    (PDELibNextR37.InteriorGeometry.separated D ht.2.1) (s (p t))
    (hf (p t) ht).1 (hf (p t) ht).2.2.1 hr hst hit).symm

/-- Retained actual full first-response conclusions for the same family. -/
def HasFirstResponse (D : Domain) (ρ M δ₀ C : ℝ) (s : Parameter D→State D) : Prop :=
  ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
    HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) ∧
    ∀ h : Coordinates,
      ‖(response D s p h).1‖+‖(response D s p h).2‖≤C*directionSize (coordinates D p) h ∧
      ‖(physicalResponse D s p h).1‖+‖(physicalResponse D s p h).2‖≤
        C*directionSize (coordinates D p) h ∧
      IsResponse D p (s p) h (physicalResponse D s p h) ∧
      ∀ y : State D, IsResponse D p (s p) h y → y=physicalResponse D s p h

/-- From actual domain geometry alone: the same nonlinear family, now with
quadratic source-increment control and actual original-multiplier comparison.
The scale interval is only restricted; the solution selection s is unchanged.
This theorem supplies neither a bare-defect main term nor a reduced zero. -/
theorem exists_same_family_remainder_control (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C K δ₀ N : ℝ, 0<C ∧ 0<K ∧ 0<δ₀ ∧ 0≤N ∧ ∃ s : Parameter D→State D,
      HasFamily D ρ M K δ₀ s ∧ ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ p∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        IsState D p x → ‖x.1‖≤K*p.1.val.val.1 → x=s p) ∧
      HasFirstResponse D ρ M δ₀ C s ∧
      (∀ p∈AdmissibleSet D ρ M δ₀,
        0<GrowingCutoff.width (ρ/2) p.1.val.val.1 ∧
        (∀ i : Fin 3,tsupport (MixedGram.test p.1.val.val.1
          (GrowingCutoff.width (ρ/2) p.1.val.val.1) p.1.val.val.2 i)⊆D.region) ∧
        SourceNorm.sourceNorm D p.1.val.property p.1.val.val.2 (increment D p (s p))≤
          N*p.1.val.val.1^2 ∧
        ‖normalizedRows D p (s p) (ρ/2)‖≤
          K*LogDefectL1.defectConstant/GrowingCutoff.width (ρ/2) p.1.val.val.1+
            SourceNormDual.mass*N*p.1.val.val.1 ∧
        ‖normalizedCoefficients D p (s p) (ρ/2)‖≤
          ‖MixedInverse.inverse (by norm_num : (0:ℝ)<1) 1 0‖*
            (K*LogDefectL1.defectConstant/GrowingCutoff.width (ρ/2) p.1.val.val.1+
              SourceNormDual.mass*N*p.1.val.val.1)) ∧
      ∀ p : ℝ→Parameter D,
        (∀ᶠ t in 𝓝[>] (0:ℝ),p t∈AdmissibleSet D ρ M δ₀) →
        Tendsto (fun t=>(p t).1.val.val.1) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) →
        Tendsto (fun t=>normalizedRows D (p t) (s (p t)) (ρ/2)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        Tendsto (fun t=>normalizedCoefficients D (p t) (s (p t)) (ρ/2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,K,δ₀,hC,hK,hδ₀,s,hf,hc,hu,hresp⟩ :=
    PDELibNextR52.FullResponseBound.exists_same_family_bounded_response D hρ hM
  obtain ⟨N,hN,H⟩ := exists_selected_increment_bound D hρ hM.le hK.le hf
  let δ₁ := min δ₀ (min 1 (min (1/(M+1)) (min (1/(K+1)) ((ρ/2)/(2*Real.exp 1)))))
  have hδ₁ : 0<δ₁ := by dsimp [δ₁]; positivity
  have hle : δ₁≤δ₀ := min_le_left _ _
  have hmono := AdmissibleSet_mono D ρ M hle
  have hf' := hf.mono D hle
  refine ⟨C,K,δ₁,N,hC,hK,hδ₁,hN,s,hf',hc.mono hmono,?_,?_,?_,?_⟩
  · intro p hp x hx hxb
    exact hu p (hmono hp) x hx hxb
  · intro p hp hm
    exact hresp p (hmono hp) hm
  · intro p hp
    have hsc : p.1.val.val.1<δ₀ ∧ p.1.val.val.1<1 ∧
        p.1.val.val.1<1/(M+1) ∧ p.1.val.val.1<1/(K+1) ∧
        p.1.val.val.1<(ρ/2)/(2*Real.exp 1) := by
      simpa only [δ₁,lt_min_iff] using hp.1
    have hpδ := p.1.val.property
    have hm : M*p.1.val.val.1≤1 := by
      have hh := (lt_div_iff₀ (by positivity : 0<M+1)).mp hsc.2.2.1
      nlinarith
    have hk : K*p.1.val.val.1≤1 := by
      have hh := (lt_div_iff₀ (by positivity : 0<K+1)).mp hsc.2.2.2.1
      nlinarith
    have hn := H p (hmono hp) hsc.2.1.le hm hk
    have hi := PDELibNextR37.InteriorGeometry.closedBall_half D hρ hp.2.1
    refine ⟨GrowingCutoff.width_pos hpδ hsc.2.2.2.2,?_,hn,?_,?_⟩
    · intro i
      exact (GrowingCutoff.test_tsupport (by positivity) hpδ hsc.2.2.2.2 p.1.val.val.2 i).trans hi
    · exact normalized_rows_bound D hρ (by positivity) hK.le hN hf' p hp hsc.2.2.2.2 hi hn
    · exact normalized_coefficients_bound D hρ (by positivity) hK.le hN hf' p hp hsc.2.2.2.2 hi hn
  · intro p hp hδ
    have hi : ∀ᶠ t in 𝓝[>] (0:ℝ),closedBall (p t).1.val.val.2 (ρ/2)⊆D.region := by
      filter_upwards [hp] with t ht
      exact PDELibNextR37.InteriorGeometry.closedBall_half D hρ ht.2.1
    exact ⟨selected_normalized_rows_tendsto_zero D hρ hM.le hK.le (by positivity) hf' p hp hδ hi,
      selected_normalized_coefficients_tendsto_zero D hρ hM.le hK.le (by positivity) hf' p hp hδ hi⟩

end PDELibNextR54.ReducedRemainder
