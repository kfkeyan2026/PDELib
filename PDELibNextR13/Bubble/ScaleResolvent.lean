import PDELibNextR12.Bubble.ScaleInner
import PDELibNextR12.Bubble.ScaleProfile

/-!
# Actual scale response and its solution moment

Original private PDELib R13 proofs, 2026. The test source is the inherited
continuous compact source q = chi z. The response is the genuine half-line
Dirichlet Green inverse. Its moment is evaluated exactly as a function of the
outer logarithmic radius, yielding an explicit nonzero large-radius denominator.
No invertibility or solution orthogonality is assumed. Inherited authorship is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.ScaleResolvent
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total center zeroTrace)
open PDELibNextR12 ScaleSource

def moment (v : ℝ → ℝ) : ℝ := prim (-1) (source*v) 1

def response (T : ℝ) : ℝ → ℝ := zeroTrace T source

def denominator (T : ℝ) : ℝ := moment (response T)

def ratio (T : ℝ) : ℝ := h T/z T

theorem zeroTrace_continuous (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (zeroTrace T g) := by
  have CG : Continuous (green T g) := continuous_iff_continuousAt.mpr
    (fun t => (dgreen T t hg).continuousAt)
  exact ((CG.add (ch.mul continuous_const)).sub (cz.mul continuous_const)).sub
    (continuous_const.mul cz)

theorem response_continuous (T : ℝ) : Continuous (response T) :=
  zeroTrace_continuous T source_continuous

theorem source_h_total {T : ℝ} (hT : 1≤T) :
    total T (h*source)=prim (-1) (h*source) 1 := by
  apply total_supported (ch.mul source_continuous) _ hT
  intro t ht
  simp [source_zero ht]

theorem prim_after_support {v : ℝ → ℝ} (_hv : Continuous v)
    (hz : ∀t, 1≤|t| → v t=0) {T : ℝ} (hT : 1≤T) : prim 1 v T=0 := by
  unfold prim
  calc
    _ = ∫_ in (1:ℝ)..T, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT] at ht
      apply hz
      rw [abs_of_nonneg (by linarith [ht.1])]
      exact ht.1
    _ = 0 := by simp

theorem green_source_eq {T : ℝ} (hT : 1≤T) (t : ℝ) :
    green T source t=green 1 source t := by
  have A (v : ℝ → ℝ) (hv : Continuous v) (hz : ∀s,1≤|s| → v s=0) :
      prim T v t=prim 1 v t := by
    have H := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hv.intervalIntegrable 1 T) (hv.intervalIntegrable T t)
    change prim 1 v T+prim T v t=prim 1 v t at H
    rw [prim_after_support hv hz hT,zero_add] at H
    exact H
  rw [green,green,A (z*source) (cz.mul source_continuous)
    (fun s hs => by simp [source_zero hs]),
    A (h*source) (ch.mul source_continuous) (fun s hs => by simp [source_zero hs])]

theorem center_source_eq {T : ℝ} (hT : 1≤T) (t : ℝ) :
    center T source t=center 1 source t := by
  unfold PDELibBubble.HalfLine.center
  rw [green_source_eq hT,gram_total hT,gram_total le_rfl,
    source_h_total hT,source_h_total le_rfl]

theorem center_at_boundary (T : ℝ) (g : ℝ → ℝ) :
    center T g T=h T*total T (z*g)-z T*total T (h*g) := by
  simp [PDELibBubble.HalfLine.center,green,prim]

theorem response_formula {T : ℝ} (hT : 1≤T) (t : ℝ) :
    response T t=response 1 t+(ratio 1-ratio T)*gram*z t := by
  have ZT : z T≠0 := (PDELibNextR12.ScaleSource.z_pos (by linarith)).ne'
  have Z1 : z 1≠0 := (PDELibNextR12.ScaleSource.z_pos (by norm_num)).ne'
  unfold response zeroTrace
  rw [center_source_eq hT t,center_at_boundary T,center_at_boundary 1,
    gram_total hT,gram_total le_rfl,source_h_total hT,source_h_total le_rfl]
  unfold ratio
  field_simp
  ring

theorem moment_z : moment z=gram := by
  unfold moment gram
  congr 1
  funext t
  simp [mul_comm]

theorem moment_add {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    moment (u+v)=moment u+moment v := by
  unfold moment prim
  simp only [Pi.add_apply,mul_add]
  exact intervalIntegral.integral_add
    ((source_continuous.mul hu).intervalIntegrable _ _)
    ((source_continuous.mul hv).intervalIntegrable _ _)

theorem moment_const_mul (c : ℝ) (v : ℝ → ℝ) :
    moment (fun t => c*v t)=c*moment v := by
  unfold moment prim
  simp only [Pi.mul_apply]
  simp_rw [←mul_assoc, mul_comm (source _) c, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

theorem denominator_formula {T : ℝ} (hT : 1≤T) :
    denominator T=denominator 1+(ratio 1-ratio T)*gram^2 := by
  have E : response T=response 1+(fun t => ((ratio 1-ratio T)*gram)*z t) :=
    funext (response_formula hT)
  unfold denominator
  rw [E,moment_add (response_continuous 1) (show Continuous (fun t => ((ratio 1-ratio T)*gram)*z t) from continuous_const.mul cz),
    moment_const_mul,moment_z]
  ring

theorem ratio_eq {T : ℝ} (hT : 0<T) : ratio T=T-1/z T := by
  have H := (PDELibNextR12.ScaleSource.z_pos hT).ne'
  unfold ratio h
  field_simp

theorem ratio_upper_one : ratio 1≤1 := by
  rw [ratio_eq (by norm_num)]
  have H : 0≤1/z 1 := le_of_lt (div_pos (by norm_num) (ScaleSource.z_pos (by norm_num)))
  linarith

theorem ratio_lower {T : ℝ} (hT : 1≤T) : T-2≤ratio T := by
  rw [ratio_eq (by linarith)]
  have H := PDELibNextR12.ScaleProfile.z_half hT
  have Z : 0<z T := by linarith
  have A : 1/z T≤2 := (div_le_iff₀ Z).mpr (by linarith)
  linarith

/-- Explicit threshold; no unknown nonzero-denominator hypothesis. -/
def threshold : ℝ := 2*(4+|denominator 1|/gram^2)

theorem threshold_ge_eight : 8≤threshold := by
  unfold threshold
  have H : 0≤|denominator 1|/gram^2 := by positivity
  linarith

theorem denominator_upper {T : ℝ} (hT : threshold≤T) :
    denominator T≤ -(T/2)*gram^2 := by
  have HT : 1≤T := by linarith [threshold_ge_eight]
  have G : 0<gram^2 := sq_pos_of_pos gram_pos
  have A : denominator 1≤|denominator 1| := le_abs_self _
  have B := ratio_lower HT
  have C := ratio_upper_one
  have D : |denominator 1|≤(T/2-4)*gram^2 := by
    apply (div_le_iff₀ G).mp
    unfold threshold at hT
    linarith
  rw [denominator_formula HT]
  nlinarith [mul_le_mul_of_nonneg_right (show ratio 1-ratio T≤3-T by linarith) G.le]

theorem denominator_neg {T : ℝ} (hT : threshold≤T) : denominator T<0 := by
  have Tpos : 0<T := by linarith [threshold_ge_eight]
  have G : 0<gram^2 := sq_pos_of_pos gram_pos
  have P : 0<(T/2)*gram^2 := by positivity
  linarith [denominator_upper hT]

theorem denominator_ne {T : ℝ} (hT : threshold≤T) : denominator T≠0 :=
  (denominator_neg hT).ne

theorem denominator_abs_lower {T : ℝ} (hT : threshold≤T) :
    (T/2)*gram^2≤|denominator T| := by
  rw [abs_of_neg (denominator_neg hT)]
  linarith [denominator_upper hT]

end PDELibNextR13.ScaleResolvent
