import PDELibBubble.HalfLine
import PDELibNextR8.Bubble.TranslationHalfLine
import PDELibNextR7.Bubble.TranslationCutoff

/-!
# Constructed source correction for the genuine radial scale channel

Original private PDELib R12 proofs, 2026. Reuses PDELibBubble's actual radial
Green inverse and the attributed R7 continuous compact cutoff. The finite rank
source correction is constructed from its actual integral, not assumed zero.
This is source-moment projection, NOT solution-space orthogonality or the full
general-domain complementary inverse. All inherited authorship is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.ScaleSource
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total zeroTrace)
open PDELibNextR7.TranslationCutoff (cutoff cutoff_continuous cutoff_nonneg cutoff_zero)

def source (t : ℝ) := z t*cutoff t
def gram : ℝ := prim (-1) (z*source) 1

theorem source_continuous : Continuous source := cz.mul cutoff_continuous

theorem source_zero {t : ℝ} (ht : 1≤|t|) : source t=0 := by
  simp [source,cutoff_zero ht]

theorem z_pos {t : ℝ} (ht : 0<t) : 0<z t := by
  unfold z
  exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))) (by positivity)

theorem gram_pos : 0<gram := by
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<1) (cz.mul source_continuous).continuousOn
  · intro t _
    change 0≤z t*(z t*cutoff t)
    nlinarith [mul_nonneg (sq_nonneg (z t)) (cutoff_nonneg t)]
  · refine ⟨1/2,by norm_num,?_⟩
    change 0<z (1/2)*(z (1/2)*cutoff (1/2))
    rw [show cutoff (1/2)=1/2 by norm_num [cutoff]]
    exact mul_pos (z_pos (by norm_num)) (mul_pos (z_pos (by norm_num)) (by norm_num))

theorem compact_of_supported {v : ℝ → ℝ} (hz : ∀t, 1≤|t| → v t=0) :
    HasCompactSupport v := by
  apply HasCompactSupport.intro isCompact_Icc
  intro t ht
  apply hz
  by_contra H
  have A := abs_lt.mp (lt_of_not_ge H)
  exact ht ⟨A.1.le,A.2.le⟩

theorem integral_supported {v : ℝ → ℝ} (hv : Continuous v)
    (hz : ∀t, 1≤|t| → v t=0) {L T : ℝ} (hL : L≤-1) (hT : 1≤T) :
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
  have I := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hv.intervalIntegrable L (-1)) (hv.intervalIntegrable (-1) T)
  have J := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hv.intervalIntegrable (-1) 1) (hv.intervalIntegrable 1 T)
  change prim L v (-1)+prim (-1) v T=prim L v T at I
  change prim (-1) v 1+prim 1 v T=prim (-1) v T at J
  linarith

theorem from_left {T : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Iic T)) :
    Tendsto (fun l => prim l v T) atBot (𝓝 (total T v)) :=
  intervalIntegral_tendsto_integral_Iic T hv tendsto_id

theorem total_supported {v : ℝ → ℝ} (hv : Continuous v)
    (hz : ∀t, 1≤|t| → v t=0) {T : ℝ} (hT : 1≤T) :
    total T v=prim (-1) v 1 := by
  apply tendsto_nhds_unique (from_left ((hv.integrable_of_hasCompactSupport
    (compact_of_supported hz)).integrableOn))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (-1:ℝ)] with L hL
  exact (integral_supported hv hz hL hT).symm

theorem gram_total {T : ℝ} (hT : 1≤T) : total T (z*source)=gram :=
  total_supported (cz.mul source_continuous) (fun t ht => by simp [source_zero ht]) hT

theorem moment_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) : IntegrableOn (z*g) (Iic T) := by
  apply hi.mono' (cz.mul hg).aestronglyMeasurable
  refine ae_of_all _ fun s => ?_
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,weight]
  exact mul_le_mul_of_nonneg_right ((abs_z s).trans (by linarith [abs_nonneg s])) (abs_nonneg _)

def coefficient (T : ℝ) (g : ℝ → ℝ) := total T (z*g)/gram
def project (T : ℝ) (g : ℝ → ℝ) (t : ℝ) := g t-coefficient T g*source t

theorem project_continuous (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (project T g) := hg.sub (continuous_const.mul source_continuous)

theorem source_integrable (T : ℝ) : IntegrableOn (weight source) (Iic T) := by
  have C : Continuous (weight source) := (continuous_const.add continuous_abs).mul source_continuous.abs
  exact (C.integrable_of_hasCompactSupport
    (compact_of_supported (fun t ht => by simp [weight,source_zero ht]))).integrableOn

theorem project_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) : IntegrableOn (weight (project T g)) (Iic T) := by
  have C : Continuous (weight (project T g)) := by
    unfold weight
    exact (continuous_const.add continuous_abs).mul (project_continuous T hg).abs
  apply (hi.add ((source_integrable T).const_mul |coefficient T g|)).mono' C.aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold weight;positivity)]
  have A := mul_le_mul_of_nonneg_left (abs_sub (g t) (coefficient T g*source t))
    (show 0≤1+|t| by positivity)
  simpa only [Pi.add_apply,project,weight,abs_mul,mul_add,mul_left_comm] using A

theorem moment_zero {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) : total T (z*project T g)=0 := by
  have E : z*project T g=(z*g)-fun s => coefficient T g*(z*source) s := by
    funext t;simp [project];ring
  rw [E]
  unfold total
  simp only [Pi.sub_apply]
  rw [integral_sub (moment_integrable hg hi)
    ((moment_integrable source_continuous (source_integrable T)).const_mul _),integral_const_mul]
  change total T (z*g)-coefficient T g*total T (z*source)=0
  rw [gram_total hT]
  unfold coefficient
  field_simp [gram_pos.ne']
  ring

theorem coefficient_bound {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    |coefficient T g|≤total T (weight g)/gram := by
  unfold coefficient
  rw [abs_div,abs_of_pos gram_pos]
  apply div_le_div_of_nonneg_right _ gram_pos.le
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono ((moment_integrable hg hi).abs) hi
  intro t
  simp only [Pi.mul_apply,abs_mul,weight]
  exact mul_le_mul_of_nonneg_right ((abs_z t).trans (by linarith [abs_nonneg t])) (abs_nonneg _)

def sourceSize : ℝ := prim (-1) (weight source) 1

theorem sourceSize_nonneg : 0≤sourceSize :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => by unfold weight;positivity)

theorem sourceSize_total {T : ℝ} (hT : 1≤T) : total T (weight source)=sourceSize := by
  apply total_supported ((continuous_const.add continuous_abs).mul source_continuous.abs) _ hT
  intro t ht
  simp [source_zero ht]

theorem project_bound {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    total T (weight (project T g))≤(1+sourceSize/gram)*total T (weight g) := by
  have H : total T (weight (project T g))≤
      total T (weight g)+|coefficient T g| *total T (weight source) := by
    unfold total
    rw [←integral_const_mul,←integral_add hi ((source_integrable T).const_mul _)]
    apply integral_mono (project_integrable hg hi) (hi.add ((source_integrable T).const_mul _))
    intro t
    have A := mul_le_mul_of_nonneg_left (abs_sub (g t) (coefficient T g*source t))
      (show 0≤1+|t| by positivity)
    simpa only [Pi.add_apply,project,weight,abs_mul,mul_add,mul_left_comm] using A
  rw [sourceSize_total hT] at H
  have C := mul_le_mul_of_nonneg_right (coefficient_bound hg hi) sourceSize_nonneg
  calc
    _ ≤ total T (weight g)+|coefficient T g| *sourceSize := H
    _ ≤ total T (weight g)+(total T (weight g)/gram)*sourceSize := add_le_add_right C _
    _ = _ := by ring

def solution (T : ℝ) (g : ℝ → ℝ) := zeroTrace T (project T g)

theorem solution_equation (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (solution T g)) t+2*p t*solution T g t=g t-coefficient T g*source t :=
  PDELibBubble.HalfLine.right_inverse T t (project_continuous T hg)

theorem solution_trace (T : ℝ) (g : ℝ → ℝ) (hz : z T≠0) : solution T g T=0 :=
  PDELibBubble.HalfLine.boundary T _ hz

theorem solution_bound {T t : ℝ} (hT : 1≤T) (hz : 1/2≤z T) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |solution T g t|≤6*(1+sourceSize/gram)*total T (weight g) := by
  have A := PDELibBubble.HalfLine.uniform ht hz (project_continuous T hg)
    (project_integrable hg hi) (moment_zero hT hg hi)
  have B := project_bound hT hg hi
  exact A.trans ((mul_le_mul_of_nonneg_left B (by norm_num)).trans_eq (by ring))

theorem project_eq_self {T : ℝ} {g : ℝ → ℝ} (hm : total T (z*g)=0) : project T g=g := by
  funext t;simp [project,coefficient,hm]

theorem project_idempotent {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) : project T (project T g)=project T g :=
  project_eq_self (moment_zero hT hg hi)

end PDELibNextR12.ScaleSource
