import PDELibNextR7.Bubble.TranslationProjection

/-!
# Compact translation projection with a scale-independent norm bound

Original private PDELib proofs, 2026. The continuous triangular cutoff is
supported on [-1,1] in the log-radius variable. It fixes the Gram normalization,
so that enlarging the radial interval changes neither the inverse constant nor
the projection constant. It also preserves vanishing forcing below the inner
endpoint. No smoothness beyond continuity is needed for the ODE right inverse.
-/
noncomputable section
open Set Real MeasureTheory
namespace PDELibNextR7.TranslationCutoff
open PDELibBubble.Jacobi PDELibNextR7.TranslationGreen

def cutoff (t : ℝ) := max 0 (1-|t|)
def source (t : ℝ) := w t*cutoff t
def gram := prim (-1) (w*source) 1

theorem cutoff_continuous : Continuous cutoff := continuous_const.max (continuous_const.sub continuous_abs)
theorem source_continuous : Continuous source := cw.mul cutoff_continuous

theorem cutoff_nonneg (t : ℝ) : 0≤cutoff t := le_max_left _ _
theorem cutoff_zero {t : ℝ} (ht : 1≤|t|) : cutoff t=0 := max_eq_left (by linarith)
theorem source_zero {t : ℝ} (ht : 1≤|t|) : source t=0 := by simp [source,cutoff_zero ht]

theorem gram_pos : 0<gram := by
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<1) (cw.mul source_continuous).continuousOn
  · intro t _
    exact mul_nonneg (w_pos t).le (mul_nonneg (w_pos t).le (cutoff_nonneg t))
  · refine ⟨0,by norm_num,?_⟩
    norm_num [source,cutoff,w,z]

private theorem integral_supported {v : ℝ → ℝ} (hv : Continuous v)
    (hz : ∀ t, 1≤|t| → v t=0) {L T : ℝ} (hL : L≤-1) (hT : 1≤T) :
    prim L v T=prim (-1) v 1 := by
  have A : prim L v (-1)=0 := by
    unfold prim
    calc
      _ = ∫ _ in L..(-1:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hL] at ht
        apply hz
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.2]
      _ = 0 := by simp
  have B : prim 1 v T=0 := by
    unfold prim
    calc
      _ = ∫ _ in (1:ℝ)..T, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT] at ht
        apply hz
        rw [abs_of_nonneg (by linarith [ht.1])]
        exact ht.1
      _ = 0 := by simp
  have I := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hv.intervalIntegrable L (-1))
    (hv.intervalIntegrable (-1) T)
  have J := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hv.intervalIntegrable (-1) 1)
    (hv.intervalIntegrable 1 T)
  change prim L v (-1)+prim (-1) v T=prim L v T at I
  change prim (-1) v 1+prim 1 v T=prim (-1) v T at J
  linarith

theorem gram_interval {L T : ℝ} (hL : L≤-1) (hT : 1≤T) : prim L (w*source) T=gram := by
  apply integral_supported (cw.mul source_continuous) _ hL hT
  intro t ht
  simp [source_zero ht]

def coefficient (L T : ℝ) (g : ℝ → ℝ) := prim L (w*g) T/gram
def project (L T : ℝ) (g : ℝ → ℝ) (t : ℝ) := g t-coefficient L T g*source t

theorem project_continuous (L T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (project L T g) := hg.sub (continuous_const.mul source_continuous)

theorem moment_zero {L T : ℝ} (hL : L≤-1) (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    prim L (w*project L T g) T=0 := by
  have E : w*project L T g=(w*g)-fun s => coefficient L T g*(w*source) s := by
    funext t;simp [project];ring
  rw [E]
  unfold prim
  simp only [Pi.sub_apply]
  have hi : IntervalIntegrable (fun s => coefficient L T g*(w*source) s) volume L T :=
    (continuous_const.mul (cw.mul source_continuous)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((cw.mul hg).intervalIntegrable _ _) hi,
    intervalIntegral.integral_const_mul]
  change prim L (w*g) T-coefficient L T g*prim L (w*source) T=0
  rw [gram_interval hL hT]
  unfold coefficient
  field_simp [gram_pos.ne']
  ring

theorem project_inner {L T : ℝ} (hL : L≤-1) {g : ℝ → ℝ} (hg : ∀ t≤L, g t=0) :
    ∀ t≤L, project L T g t=0 := by
  intro t ht
  have H : 1≤|t| := by rw [abs_of_nonpos (by linarith)];linarith
  simp [project,hg t ht,source_zero H]

theorem project_eq_self_of_moment (L T : ℝ) {g : ℝ → ℝ} (hm : prim L (w*g) T=0) :
    project L T g=g := by funext t;simp [project,coefficient,hm]

theorem idempotent {L T : ℝ} (hL : L≤-1) (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    project L T (project L T g)=project L T g :=
  project_eq_self_of_moment L T (moment_zero hL hT hg)

private theorem weight_continuous : Continuous weight := by unfold weight;fun_prop
private theorem weight_nonneg (t : ℝ) : 0≤weight t := by unfold weight;positivity

theorem moment_bound {L T : ℝ} (hLT : L≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    |prim L (w*g) T|≤TranslationGreen.size L T g := by
  have W (t : ℝ) : |w t|≤weight t := by
    apply (abs_w t).trans
    have E : 1≤Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    unfold weight;linarith [abs_nonneg t]
  unfold prim TranslationGreen.size
  refine (intervalIntegral.abs_integral_le_integral_abs hLT).trans ?_
  apply intervalIntegral.integral_mono_on hLT ((cw.mul hg).abs.intervalIntegrable _ _)
    ((weight_continuous.mul hg.abs).intervalIntegrable _ _)
  intro t _
  simpa [Pi.mul_apply,abs_mul] using mul_le_mul_of_nonneg_right (W t) (abs_nonneg (g t))

theorem coefficient_bound {L T : ℝ} (hLT : L≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    |coefficient L T g|≤TranslationGreen.size L T g/gram := by
  unfold coefficient
  rw [abs_div,abs_of_pos gram_pos]
  exact div_le_div_of_nonneg_right (moment_bound hLT hg) gram_pos.le

def sourceSize := TranslationGreen.size (-1) 1 source

theorem sourceSize_nonneg : 0≤sourceSize :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) fun t => mul_nonneg (weight_nonneg t) (abs_nonneg _)

theorem sourceSize_interval {L T : ℝ} (hL : L≤-1) (hT : 1≤T) :
    TranslationGreen.size L T source=sourceSize := by
  apply integral_supported (weight_continuous.mul source_continuous.abs) _ hL hT
  intro t ht
  simp [source_zero ht]

theorem project_bound {L T : ℝ} (hL : L≤-1) (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g) :
    TranslationGreen.size L T (project L T g)≤(1+sourceSize/gram)*TranslationGreen.size L T g := by
  have hLT : L≤T := by linarith
  have H : TranslationGreen.size L T (project L T g)≤
      TranslationGreen.size L T g+|coefficient L T g| *TranslationGreen.size L T source := by
    unfold TranslationGreen.size
    have i1 : IntervalIntegrable (fun s => weight s*|g s|) volume L T :=
      (weight_continuous.mul hg.abs).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => |coefficient L T g| * (weight s*|source s|)) volume L T :=
      (continuous_const.mul (weight_continuous.mul source_continuous.abs)).intervalIntegrable _ _
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add i1 i2]
    apply intervalIntegral.integral_mono_on hLT
      ((weight_continuous.mul (project_continuous L T hg).abs).intervalIntegrable _ _)
      (((weight_continuous.mul hg.abs).add
        (continuous_const.mul (weight_continuous.mul source_continuous.abs))).intervalIntegrable _ _)
    intro t _
    have A := mul_le_mul_of_nonneg_left (abs_sub (g t) (coefficient L T g*source t)) (weight_nonneg t)
    convert A using 1 <;> simp only [project,abs_mul,Pi.mul_apply,Pi.add_apply]; ring
  rw [sourceSize_interval hL hT] at H
  have C := mul_le_mul_of_nonneg_right (coefficient_bound hLT hg) sourceSize_nonneg
  calc
    _ ≤ TranslationGreen.size L T g+|coefficient L T g| * sourceSize := H
    _ ≤ TranslationGreen.size L T g+(TranslationGreen.size L T g/gram)*sourceSize := add_le_add_right C _
    _ = _ := by ring

/-- Concrete inverse with compactly supported finite-dimensional residual. -/
def inverse (L T : ℝ) (g : ℝ → ℝ) := TranslationGreen.inverse L T (project L T g)

theorem right_inverse (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (inverse L T g)) t+(2*p t-1)*inverse L T g t=
      g t-coefficient L T g*source t :=
  TranslationGreen.right_inverse L T t (project_continuous L T hg)

theorem trace (L T : ℝ) (g : ℝ → ℝ) : inverse L T g T=0 :=
  TranslationGreen.trace L T _

/-- Both source projection and inverse constants are independent of L and T. -/
theorem uniform_bound {L T t : ℝ} (hL : L≤-1) (hT : 1≤T) (hl : L≤t) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    |inverse L T g t|≤3*(1+sourceSize/gram)*TranslationGreen.size L T g := by
  have A := TranslationGreen.uniform_bound hl ht (project_continuous L T hg) (moment_zero hL hT hg)
  have B := project_bound hL hT hg
  unfold inverse
  nlinarith

end PDELibNextR7.TranslationCutoff
