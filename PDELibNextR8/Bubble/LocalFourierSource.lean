import PDELibNextR8.Bubble.FourierHalfLine
import PDELibNextR8.Bubble.WeightedSource
import Mathlib.Topology.TietzeExtension

/-!
# Domain-defined physical sources on genuine interior circles

Original private PDELib proofs, 2026. The physical weighted source is only
continuous on the open PDE domain. We restrict it to a closed interior ball and
use mathlib's proved Tietze extension theorem to obtain an ambient continuous
function. Every circle used below lies in that ball, so its angular coefficient
is exactly the original physical coefficient and is independent of values chosen
outside the ball. No global source extension hypothesis is assumed. There is no
claim about circles that leave the PDE domain, Fourier reconstruction, or a full
general-domain inverse.
-/
noncomputable section
open Set Metric Real MeasureTheory Filter Topology
namespace PDELibNextR8.LocalFourierSource
open PDELibNextR7.MovingProjection PDELibNextR7.PhysicalSourceNorm
open PDELibNextR8 FourierSource

/-- Restrict the actual decoded source to a closed ball contained in the PDE domain. -/
def onBall (D : Domain) {a r : ℝ} (ha : 0<a) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region) :
    C(closedBall ξ r, ℝ) where
  toFun z := WeightedSource.decode D a ξ S ⟨z,hball z.property⟩
  continuous_toFun := (WeightedSource.decode_continuous D ha ξ S).comp
    (continuous_subtype_val.subtype_mk (fun z => hball z.property))

/-- Ambient extension existence follows from Tietze on the closed interior ball. -/
theorem exists_extension (D : Domain) {a r : ℝ} (ha : 0<a) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region) :
    ∃ F : C(ℂ,ℝ), ∀ z : closedBall ξ r,
      F z = WeightedSource.decode D a ξ S ⟨z,hball z.property⟩ := by
  obtain ⟨F,hF⟩ := (onBall D ha ξ S hball).exists_restrict_eq isClosed_closedBall
  refine ⟨F,fun z => ?_⟩
  exact congrArg (fun G : C(closedBall ξ r,ℝ) => G z) hF

/-- A selected extension; its values off the closed ball are never used in bounds. -/
def extension (D : Domain) {a r : ℝ} (ha : 0<a) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region) : C(ℂ,ℝ) :=
  Classical.choose (exists_extension D ha ξ S hball)

theorem extension_agrees (D : Domain) {a r : ℝ} (ha : 0<a) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (z : closedBall ξ r) :
    extension D ha ξ S hball z = WeightedSource.decode D a ξ S ⟨z,hball z.property⟩ :=
  Classical.choose_spec (exists_extension D ha ξ S hball) z

/-- The weighted bound is proved only where the extension equals the PDE source. -/
theorem extension_weighted_bound (D : Domain) {a r : ℝ} (ha : 0<a) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    {z : ℂ} (hz : z ∈ closedBall ξ r) :
    sourceWeight a ξ z*|extension D ha ξ S hball z| ≤ ‖S‖ := by
  rw [extension_agrees D ha ξ S hball ⟨z,hz⟩]
  exact WeightedSource.decoded_bound D ha ξ S ⟨z,hball hz⟩

/-- This explicit radius condition guarantees that every angle and every inner
log-radius is evaluated inside the known physical source domain. -/
theorem circle_inside {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (θ : ℝ) :
    circlePoint δ ξ t θ ∈ closedBall ξ r := by
  rw [Metric.mem_closedBall,dist_eq_norm,circle_distance hδ ξ t θ]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hδ.le).trans hr

/-- A totalized representative used only to express the original domain source
without carrying subtype arguments through the angular integral. -/
def physicalData (D : Domain) (a : ℝ) (ξ : ℂ) (S : WeightedSource.Space D)
    (z : ℂ) : ℝ := by
  classical
  exact if hz : z ∈ D.region then WeightedSource.decode D a ξ S ⟨z,hz⟩ else 0

theorem physicalData_inside (D : Domain) (a : ℝ) (ξ : ℂ) (S : WeightedSource.Space D)
    {z : ℂ} (hz : z ∈ D.region) :
    physicalData D a ξ S z = WeightedSource.decode D a ξ S ⟨z,hz⟩ := by
  simp only [physicalData,dite_eq_left hz]

/-- For all permitted circles, the extension coefficient is exactly the
coefficient of the actual domain-defined source. -/
theorem angular_agrees (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (k : ℝ → ℝ) :
    angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k t =
      angularSource δ ξ (physicalData D (δ^2) ξ S) k t := by
  unfold angularSource
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hi := circle_inside hδ ξ hr ht θ
  dsimp only
  rw [extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,hi⟩,
    physicalData_inside D (δ^2) ξ S (hball hi)]

theorem angular_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (k : ℝ → ℝ)
    (hk : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    |angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k t|
      ≤ (2*‖S‖)*profile t :=
  angularSource_bound hδ (norm_nonneg S) ξ _ k hk
    (fun θ _ => extension_weighted_bound D (sq_pos_of_pos hδ) ξ S hball
      (circle_inside hδ ξ hr ht θ))

/-- The actual physical coefficient inherits the bound, although its totalized
ambient representative need not be continuous across the PDE boundary. -/
theorem physical_angular_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (k : ℝ → ℝ)
    (hk : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    |angularSource δ ξ (physicalData D (δ^2) ξ S) k t|≤(2*‖S‖)*profile t := by
  rw [←angular_agrees D hδ ξ S hball hr ht k]
  exact angular_bound D hδ ξ S hball hr ht k hk

/-- Genuine physical angular coefficients are continuous on the permitted
half-line, derived through the constructed extension rather than assumed. -/
theorem physical_angular_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {k : ℝ → ℝ} (hk : Continuous k) :
    ContinuousOn (angularSource δ ξ (physicalData D (δ^2) ξ S) k) (Iic T) := by
  apply (angularSource_continuous δ ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk).continuousOn.congr
  intro t ht
  exact (angular_agrees D hδ ξ S hball hr ht k).symm

/-- The local domain source now satisfies the finite channel norm bound with
no ambient continuity assumption on the original PDE source. -/
theorem angular_size (D : Domain) {δ r L T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hLT : L≤T) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    PDELibNextR7.TranslationGreen.size L T
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k)
        ≤ 4*(1+max T 0)*‖S‖ :=
  angular_size_bound hδ hLT (norm_nonneg S) ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk hk1
    (fun _t ht θ _ => extension_weighted_bound D (sq_pos_of_pos hδ) ξ S hball
      (circle_inside hδ ξ hr ht.2 θ))

/-- The actual domain source has an admissible improper angular source, with no
source-vanishing condition near the bubble centre. -/
theorem angular_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    IntegrableOn (TranslationHalfLine.sourceWeight
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k)) (Iic T) :=
  FourierHalfLine.angular_integrable hδ (norm_nonneg S) ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk hk1
    (fun _t ht θ _ => extension_weighted_bound D (sq_pos_of_pos hδ) ξ S hball
      (circle_inside hδ ξ hr ht θ))

theorem angular_total (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    TranslationHalfLine.total T (TranslationHalfLine.sourceWeight
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k))
        ≤ 4*(1+max T 0)*‖S‖ :=
  FourierHalfLine.angular_total_bound hδ (norm_nonneg S) ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk hk1
    (fun _t ht θ _ => extension_weighted_bound D (sq_pos_of_pos hδ) ξ S hball
      (circle_inside hδ ξ hr ht θ))

/-- The constructed improper inverse solves the ODE with the ORIGINAL physical
Fourier coefficient at every permitted log-radius, not the source outside Ω. -/
theorem inverse_equation (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {k : ℝ → ℝ} (hk : Continuous k) :
    let v := TranslationHalfLine.inverse T
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k)
    deriv (deriv v) t+(2*PDELibBubble.Jacobi.p t-1)*v t =
      angularSource δ ξ (physicalData D (δ^2) ξ S) k t := by
  exact (TranslationHalfLine.right_inverse T t (angularSource_continuous δ ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk)).trans
      (angular_agrees D hδ ξ S hball hr ht k)

/-- Source moment cancellation remains explicit. It is not the usual
solution-space Jacobi orthogonality condition. -/
theorem inverse_uniform_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hm : TranslationHalfLine.total T (PDELibNextR7.TranslationGreen.w*
      angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k)=0) :
    |TranslationHalfLine.inverse T
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k) t|
        ≤ 12*(1+max T 0)*‖S‖ :=
  FourierHalfLine.angular_inverse_bound hδ ht (norm_nonneg S) ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk hk1
    (fun _s hs θ _ => extension_weighted_bound D (sq_pos_of_pos hδ) ξ S hball
      (circle_inside hδ ξ hr hs θ)) hm

/-- This is a channel limit at the physical centre; it does not assert Cartesian
C² extension or an inverse on the entire general domain. -/
theorem inverse_tendsto_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    Tendsto (TranslationHalfLine.inverse T
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k)) atBot (𝓝 0) :=
  FourierHalfLine.angular_inverse_tendsto_zero hδ (norm_nonneg S) ξ
    (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk hk1
    (fun _s hs θ _ => extension_weighted_bound D (sq_pos_of_pos hδ) ξ S hball
      (circle_inside hδ ξ hr hs θ))

end PDELibNextR8.LocalFourierSource
