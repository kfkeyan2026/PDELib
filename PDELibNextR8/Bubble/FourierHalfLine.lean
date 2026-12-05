import PDELibNextR8.Bubble.FourierSource
import PDELibNextR8.Bubble.TranslationHalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Physical Fourier sources feed the improper translation inverse

Original private PDELib proofs, 2026. Continuous physical sources controlled in
R7's weight yield genuine angular coefficients with finite improper source norm.
This connects the angular integration to the R8 half-line inverse without any
inner-source-zero condition. Source moment cancellation is stated explicitly;
it is not standard solution-space orthogonality, nor a full PDE inverse.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR8.FourierHalfLine
open PDELibNextR7 PhysicalSourceNorm
open PDELibNextR8 FourierSource

/-- The physical profile supplies the improper integrability assumption. -/
theorem profile_integrable {T M : ℝ} (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ t≤T, |g t|≤M*profile t) :
    IntegrableOn (TranslationHalfLine.sourceWeight g) (Iic T) := by
  have hc : Continuous (TranslationHalfLine.sourceWeight g) := by
    unfold TranslationHalfLine.sourceWeight TranslationGreen.weight
    fun_prop
  have hi : IntegrableOn (TranslationHalfLine.sourceWeight g) (Iic (min T 0)) := by
    apply ((integrableOn_exp_Iic (min T 0)).const_mul (2*M)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤TranslationHalfLine.sourceWeight g t by
      unfold TranslationHalfLine.sourceWeight TranslationGreen.weight; positivity)]
    exact weighted_negative hM (ht.trans (min_le_right _ _))
      (hbound t (ht.trans (min_le_left _ _)))
  apply (hi.union (hc.integrableOn_Icc (a:=min T 0) (b:=T))).mono_set
  intro t ht
  by_cases hm : t≤min T 0
  · exact Or.inl hm
  · exact Or.inr ⟨(lt_of_not_ge hm).le,ht⟩

/-- The limit of the finite log-radius estimates retains their explicit loss. -/
theorem profile_total_bound {T M : ℝ} (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ t≤T, |g t|≤M*profile t) :
    TranslationHalfLine.total T (TranslationHalfLine.sourceWeight g)≤2*(1+max T 0)*M := by
  have hi := profile_integrable hM hg hbound
  apply le_of_tendsto_of_tendsto (TranslationHalfLine.from_left hi) tendsto_const_nhds
  filter_upwards [eventually_le_atBot T] with L hL
  exact size_bound hL hM hg (fun t ht => hbound t ht.2)

/-- Actual angular coefficient admissibility for the improper inverse. -/
theorem angular_integrable {δ T M : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (ξ : ℂ) {F : ℂ → ℝ} (hc : Continuous F) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hF : ∀ t≤T, ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      MovingProjection.sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*
        |F (circlePoint δ ξ t θ)|≤M) :
    IntegrableOn (TranslationHalfLine.sourceWeight (angularSource δ ξ F k)) (Iic T) :=
  profile_integrable (by positivity) (angularSource_continuous δ ξ hc hk)
    (fun t ht => angularSource_bound hδ hM ξ F k hk1 (hF t ht))

theorem angular_total_bound {δ T M : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (ξ : ℂ) {F : ℂ → ℝ} (hc : Continuous F) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hF : ∀ t≤T, ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      MovingProjection.sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*
        |F (circlePoint δ ξ t θ)|≤M) :
    TranslationHalfLine.total T (TranslationHalfLine.sourceWeight (angularSource δ ξ F k))≤
      4*(1+max T 0)*M := by
  have H := profile_total_bound (show 0≤2*M by positivity)
    (angularSource_continuous δ ξ hc hk)
    (fun t ht => angularSource_bound hδ hM ξ F k hk1 (hF t ht))
  exact H.trans_eq (by ring)

/-- Physical angular source to actual improper inverse; only the displayed
moment removes the small trace denominator. No inner vanishing is required. -/
theorem angular_inverse_bound {δ T t M : ℝ} (hδ : 0<δ) (ht : t≤T) (hM : 0≤M)
    (ξ : ℂ) {F : ℂ → ℝ} (hc : Continuous F) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hF : ∀ s≤T, ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      MovingProjection.sourceWeight (δ^2) ξ (circlePoint δ ξ s θ)*
        |F (circlePoint δ ξ s θ)|≤M)
    (hm : TranslationHalfLine.total T (TranslationGreen.w*angularSource δ ξ F k)=0) :
    |TranslationHalfLine.inverse T (angularSource δ ξ F k) t|≤12*(1+max T 0)*M := by
  have hi := angular_integrable hδ hM ξ hc hk hk1 hF
  have H := TranslationHalfLine.uniform_bound ht (angularSource_continuous δ ξ hc hk) hi hm
  have B := angular_total_bound hδ hM ξ hc hk hk1 hF
  exact H.trans ((mul_le_mul_of_nonneg_left B (by norm_num)).trans_eq (by ring))

/-- The resulting angular inverse decays toward the physical centre; this is
only a channel limit, not a Cartesian second-derivative extension theorem. -/
theorem angular_inverse_tendsto_zero {δ T M : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (ξ : ℂ) {F : ℂ → ℝ} (hc : Continuous F) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hF : ∀ s≤T, ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      MovingProjection.sourceWeight (δ^2) ξ (circlePoint δ ξ s θ)*
        |F (circlePoint δ ξ s θ)|≤M) :
    Tendsto (TranslationHalfLine.inverse T (angularSource δ ξ F k)) atBot (𝓝 0) :=
  TranslationHalfLine.inverse_tendsto_zero (angularSource_continuous δ ξ hc hk)
    (angular_integrable hδ hM ξ hc hk hk1 hF)

end PDELibNextR8.FourierHalfLine
