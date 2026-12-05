import PDELibNextR11.Bubble.TranslationReciprocity
import PDELibNextR11.Bubble.TranslationMaximum

/-!
# A genuine uniform translation inverse in the physical source profile

Original private PDELib proofs, 2026. The reciprocal multiplier formula,
actual Green anchoring and a proved outer comparison estimate remove the older
logarithmic loss. The scope remains the single augmented translation channel;
no complete general-domain PDE inverse or concentration branch is asserted.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR11.TranslationPhysical
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous gram gram_pos)
open PDELibNextR7.PhysicalSourceNorm (profile profile_nonneg profile_le_exp_two profile_le_exp_neg)
open PDELibNextR8.TranslationHalfLine (total sourceWeight center)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR9.OrthogonalInverse (projected coefficient pairing_sub)
open PDELibNextR10.OrthogonalBounds
open PDELibNextR10.OrthogonalUniform
open PDELibNextR11.TranslationReciprocity

/-- Physical profile sources have uniformly bounded unweighted L1 mass. -/
theorem profile_l1_bound {T M : ℝ} (hT : 0≤T) (hM : 0≤M) {g : ℝ → ℝ}
    (hg : Continuous g) (hb : ∀t≤T, |g t|≤M*profile t) :
    total T (fun t => |g t|)≤2*M := by
  have hi := (source_integrable hg (PDELibNextR8.FourierHalfLine.profile_integrable hM hg hb)).abs
  apply le_of_tendsto_of_tendsto (PDELibNextR8.TranslationHalfLine.from_left hi) tendsto_const_nhds
  filter_upwards [eventually_le_atBot (0:ℝ)] with L hL
  have A : (∫t in L..0, |g t|)≤M := by
    have H : (∫t in L..0, |g t|)≤∫t in L..0, M*Real.exp t := by
      apply intervalIntegral.integral_mono_on hL (hg.abs.intervalIntegrable _ _)
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)
      intro t ht
      exact (hb t (ht.2.trans hT)).trans (mul_le_mul_of_nonneg_left
        ((profile_le_exp_two t).trans (Real.exp_le_exp.mpr (by linarith [ht.2]))) hM)
    rw [intervalIntegral.integral_const_mul,integral_exp,Real.exp_zero] at H
    nlinarith [mul_nonneg hM (Real.exp_pos L).le]
  have B : (∫t in (0:ℝ)..T, |g t|)≤M := by
    have H : (∫t in (0:ℝ)..T, |g t|)≤∫t in (0:ℝ)..T, M*Real.exp (-t) := by
      apply intervalIntegral.integral_mono_on hT (hg.abs.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _)
      intro t ht
      exact (hb t ht.2).trans (mul_le_mul_of_nonneg_left (profile_le_exp_neg t) hM)
    have E : (∫t in (0:ℝ)..T, Real.exp (-t))=1-Real.exp (-T) := by simp
    rw [intervalIntegral.integral_const_mul,E] at H
    nlinarith [mul_nonneg hM (Real.exp_pos (-T)).le]
  have E := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hg.abs.intervalIntegrable L 0) (hg.abs.intervalIntegrable 0 T)
  change (∫t in L..0, |g t|)+(∫t in (0:ℝ)..T, |g t|)=prim L (fun t => |g t|) T at E
  linarith

theorem multiplier_profile_bound {T M : ℝ} (hT : 1≤T) (hM : 0≤M) {g : ℝ → ℝ}
    (hg : Continuous g) (hb : ∀t≤T, |g t|≤M*profile t) :
    |coefficient T g|≤(2*responseConstant)*M := by
  have H := multiplier_l1_bound hT hg (PDELibNextR8.FourierHalfLine.profile_integrable hM hg hb)
  have B := mul_le_mul_of_nonneg_left (profile_l1_bound (by linarith) hM hg hb) responseConstant_pos.le
  exact H.trans (B.trans_eq (by ring))

/-- Actual improper Green centers do not depend on the chosen finite anchor. -/
theorem center_anchor {S T : ℝ} (hST : S≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) (t : ℝ) : center T g t=center S g t := by
  obtain ⟨iw,ih⟩ := PDELibNextR8.TranslationHalfLine.moment_integrable hg hi
  have W := PDELibNextR8.TranslationHalfLine.split hST (cw.mul hg) iw
  have H := PDELibNextR8.TranslationHalfLine.split hST (ch.mul hg) ih
  have A := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((cw.mul hg).intervalIntegrable T S) ((cw.mul hg).intervalIntegrable S t)
  have B := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((ch.mul hg).intervalIntegrable T S) ((ch.mul hg).intervalIntegrable S t)
  change prim T (w*g) S+prim S (w*g) t=prim T (w*g) t at A
  change prim T (h*g) S+prim S (h*g) t=prim T (h*g) t at B
  unfold PDELibNextR8.TranslationHalfLine.center green
  rw [W,H,←A,←B]
  ring

theorem inverse_anchor {S T : ℝ} (hST : S≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) (t : ℝ) :
    PDELibNextR8.TranslationHalfLine.inverse T g t=
      PDELibNextR8.TranslationHalfLine.inverse S g t-
      (center T g T/w T-center S g S/w S)*w t := by
  unfold PDELibNextR8.TranslationHalfLine.inverse
  rw [center_anchor hST hg hi t]
  ring

/-- The true solution-orthogonal inverse changes with its endpoint only through
its actual multiplier and a fixed explicit homogeneous response. -/
theorem projected_anchor {S T : ℝ} (hS : 1≤S) (hST : S≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) (t : ℝ) :
    projected T g t=projected S g t+
      (coefficient S g-coefficient T g)*(response S t-(responseGram S/gram)*w t) := by
  let A := center T g T/w T-center S g S/w S
  let B := (ratio T-ratio S)*gram
  have hT : 1≤T := hS.trans hST
  have C : Continuous (PDELibNextR8.TranslationHalfLine.inverse S g) :=
    continuous_iff_continuousAt.mpr fun t =>
      (PDELibNextR8.TranslationHalfLine.inverse_deriv S t hg).continuousAt
  have E : PDELibNextR8.TranslationHalfLine.inverse T g=
      fun t => PDELibNextR8.TranslationHalfLine.inverse S g t-A*w t :=
    funext fun t => inverse_anchor hST hg hi t
  have P : coefficient T g*responseGram T=coefficient S g*responseGram S-A*gram := by
    have RT : coefficient T g*responseGram T=pairing (PDELibNextR8.TranslationHalfLine.inverse T g) := by
      unfold coefficient
      exact div_mul_cancel₀ _ (responseGram_neg hT).ne
    have RS : coefficient S g*responseGram S=pairing (PDELibNextR8.TranslationHalfLine.inverse S g) := by
      unfold coefficient
      exact div_mul_cancel₀ _ (responseGram_neg hS).ne
    rw [RT,RS,E,pairing_sub C cw,pairing_w]
  have G : responseGram T=responseGram S-B*gram := by
    rw [responseGram_difference hS hT]
    dsimp [B];ring
  rw [G] at P
  have Q : coefficient T g*B-A=(coefficient T g-coefficient S g)*responseGram S/gram := by
    apply (eq_div_iff gram_pos.ne').mpr
    nlinarith [P]
  unfold projected
  rw [inverse_anchor hST hg hi t,response_difference hS hT]
  change _=PDELibNextR8.TranslationHalfLine.inverse S g t-coefficient S g*response S t+
    (coefficient S g-coefficient T g)*(response S t-responseGram S/gram*w t)
  calc
    _ = PDELibNextR8.TranslationHalfLine.inverse S g t-coefficient S g*response S t+
      (coefficient S g-coefficient T g)*response S t+(coefficient T g*B-A)*w t := by dsimp [A,B];ring
    _ = _ := by rw [Q];ring

/-- Fixed size of the actual anchor response at outer log-radius 2. -/
def anchorConstant : ℝ := beta 2+|responseGram 2|/gram

theorem anchorConstant_nonneg : 0≤anchorConstant :=
  add_nonneg (beta_nonneg 2) (div_nonneg (abs_nonneg _) gram_pos.le)

theorem anchor_response_bound {t : ℝ} (ht : t≤2) :
    |response 2 t-responseGram 2/gram*w t|≤anchorConstant := by
  have B : |responseGram 2/gram*w t|≤|responseGram 2|/gram := by
    rw [abs_mul,abs_div,abs_of_pos gram_pos]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) gram_pos.le) (abs_w t)
  exact (abs_sub _ _).trans (add_le_add (response_abs_le (by norm_num) ht) B)

/-- All constants come from fixed cutoff integrals and a fixed anchor, never T. -/
def physicalConstant : ℝ := 6*inverseConstant+4*responseConstant*anchorConstant+4

theorem physicalConstant_pos : 0<physicalConstant := by
  have A := inverseConstant_pos
  have B := responseConstant_pos
  have C := anchorConstant_nonneg
  unfold physicalConstant
  positivity

private theorem constant_bounds :
    6*inverseConstant≤physicalConstant ∧ 4≤physicalConstant ∧
      6*inverseConstant+4*responseConstant*anchorConstant≤physicalConstant := by
  have A := inverseConstant_pos
  have B := mul_nonneg responseConstant_pos.le anchorConstant_nonneg
  unfold physicalConstant
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem fixed_anchor_bound {M : ℝ} (hM : 0≤M) {g : ℝ → ℝ}
    (hg : Continuous g) (hb : ∀t≤2, |g t|≤M*profile t) {t : ℝ} (ht : t≤2) :
    |projected 2 g t|≤6*inverseConstant*M := by
  have hi := PDELibNextR8.FourierHalfLine.profile_integrable hM hg hb
  have H := PDELibNextR10.OrthogonalUniform.uniform_bound (by norm_num) ht hg hi
  have B := PDELibNextR8.FourierHalfLine.profile_total_bound hM hg hb
  norm_num at B
  exact H.trans ((mul_le_mul_of_nonneg_left B inverseConstant_pos.le).trans_eq (by ring))

/-- Inner-region control using the true endpoint change and the reciprocal
multiplier bound; the forcing has no assumed zero moment. -/
theorem inner_profile_bound {T t M : ℝ} (hT : 2≤T) (ht : t≤2) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀s≤T, |g s|≤M*profile s) :
    |projected T g t|≤physicalConstant*M := by
  have hi := PDELibNextR8.FourierHalfLine.profile_integrable hM hg hb
  have hb2 : ∀s≤2, |g s|≤M*profile s := fun s hs => hb s (hs.trans hT)
  have A := fixed_anchor_bound hM hg hb2 ht
  have C2 := multiplier_profile_bound (by norm_num : (1:ℝ)≤2) hM hg hb2
  have CT := multiplier_profile_bound (by linarith : 1≤T) hM hg hb
  have D : |coefficient 2 g-coefficient T g|≤4*responseConstant*M :=
    (abs_sub _ _).trans (by linarith)
  rw [projected_anchor (by norm_num : (1:ℝ)≤2) hT hg hi t]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have B := mul_le_mul D (anchor_response_bound ht) (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) responseConstant_pos.le) hM)
  calc
    _ ≤ 6*inverseConstant*M+(4*responseConstant*M)*anchorConstant := add_le_add A B
    _ = (6*inverseConstant+4*responseConstant*anchorConstant)*M := by ring
    _ ≤ physicalConstant*M := mul_le_mul_of_nonneg_right constant_bounds.2.2 hM

/-- The complete actual solution-orthogonal translation inverse is uniformly
bounded in the physical profile norm, with NO outer-log-radius loss. -/
theorem uniform_profile_bound {T t M : ℝ} (hT : 1≤T) (ht : t≤T) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀s≤T, |g s|≤M*profile s) :
    |projected T g t|≤physicalConstant*M := by
  by_cases hT2 : T≤2
  · have hi := PDELibNextR8.FourierHalfLine.profile_integrable hM hg hb
    have A := PDELibNextR10.OrthogonalUniform.uniform_bound hT ht hg hi
    have B := PDELibNextR8.FourierHalfLine.profile_total_bound hM hg hb
    rw [max_eq_left (by linarith : 0≤T)] at B
    have N : total T (sourceWeight g)≤6*M := by nlinarith
    exact A.trans ((mul_le_mul_of_nonneg_left N inverseConstant_pos.le).trans
      (by nlinarith [mul_le_mul_of_nonneg_right constant_bounds.1 hM]))
  have h2T : 2≤T := (lt_of_not_ge hT2).le
  by_cases ht2 : t≤2
  · exact inner_profile_bound h2T ht2 hM hg hb
  have C : ContinuousOn (projected T g) (Icc 2 T) :=
    (PDELibNextR9.OrthogonalInverse.projected_continuous T hg).continuousOn
  have N : 0≤physicalConstant*M := mul_nonneg physicalConstant_pos.le hM
  have G (x : ℝ) (hx : x∈Ioo (2:ℝ) T) : |g x|≤M := by
    have P : profile x≤1 := (profile_le_exp_neg x).trans
      (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
    exact (hb x hx.2.le).trans ((mul_le_mul_of_nonneg_left P hM).trans_eq (mul_one _))
  have E (x : ℝ) (hx : x∈Ioo (2:ℝ) T) :
      deriv (deriv (projected T g)) x=(1-2*p x)*projected T g x+g x := by
    have H := PDELibNextR9.OrthogonalInverse.right_inverse T x hg
    have Z : source x=0 := PDELibNextR7.TranslationCutoff.source_zero
      (le_trans (by linarith [hx.1] : 1≤x) (le_abs_self x))
    rw [Z,mul_zero,sub_zero] at H
    linarith
  have A := PDELibNextR11.TranslationMaximum.translation_outer_bound C hM N G E
    (inner_profile_bound h2T le_rfl hM hg hb)
    (by simpa only [PDELibNextR9.OrthogonalInverse.trace,abs_zero] using N)
    (show t∈Icc (2:ℝ) T from ⟨(lt_of_not_ge ht2).le,ht⟩)
  exact A.trans (max_le le_rfl (mul_le_mul_of_nonneg_right constant_bounds.2.1 hM))

end PDELibNextR11.TranslationPhysical
