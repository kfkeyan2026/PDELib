import PDELibNextR8.Bubble.HarmonicCenter

/-!
# Actual scale derivative of the general-domain harmonic bubble projection

Original private PDELib R13 proofs, 2026. Reuses the constructed Perron extension
and its maximum principle, and the proved logarithm Taylor bound. The parameter
is `a = δ²`. The harmonic derivative is constructed from its boundary data;
neither differentiability of the solver nor a projected-bubble derivative is
assumed. Inherited source and author attributions are retained.
-/
noncomputable section
open Set Real Filter Topology
namespace PDELibNextR13.ProjectionScale
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift
open PDELib.Elliptic.DomainPerron

def data (a : ℝ) (ξ z : ℂ) : ℝ := 2 * Real.log (a + sqDist ξ z)
def slope (a : ℝ) (ξ z : ℂ) : ℝ := 2 / (a + sqDist ξ z)

theorem denominator_pos {a : ℝ} (ha : 0 < a) (ξ z : ℂ) :
    0 < a + sqDist ξ z := by
  unfold sqDist
  positivity

theorem data_continuous {a : ℝ} (ha : 0 < a) (ξ : ℂ) : Continuous (data a ξ) := by
  apply continuous_const.mul
  apply Continuous.log
  · unfold sqDist
    fun_prop
  · intro z
    exact (denominator_pos ha ξ z).ne'

theorem slope_continuous {a : ℝ} (ha : 0 < a) (ξ : ℂ) : Continuous (slope a ξ) := by
  have hc : Continuous (fun z : ℂ => a + sqDist ξ z) := by
    unfold sqDist
    fun_prop
  exact continuous_const.div hc (fun z => (denominator_pos ha ξ z).ne')

/-- A uniform, genuinely quadratic boundary Taylor estimate. -/
theorem data_remainder {a h : ℝ} (ha : 0 < a) (hh : |h| ≤ a / 2) (ξ z : ℂ) :
    |data (a+h) ξ z - data a ξ z - h * slope a ξ z| ≤ (4/a^2) * |h|^2 := by
  let b := a + sqDist ξ z
  have hb : 0 < b := denominator_pos ha ξ z
  have hab : a ≤ b := by dsimp [b,sqDist]; nlinarith [sq_nonneg ‖z-ξ‖]
  have hu : |h / b| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hb]
    exact (div_le_iff₀ hb).mpr (by linarith)
  have hp : 0 < 1+h/b := by have := (abs_le.mp hu).1; linarith
  have he : a+h+sqDist ξ z = b*(1+h/b) := by
    calc
      _ = b+h := by dsimp [b]; ring
      _ = _ := by field_simp [hb.ne']
  have H := HarmonicCenter.log_remainder hu
  have hd : data (a+h) ξ z-data a ξ z-h*slope a ξ z =
      2*(Real.log (1+h/b)-h/b) := by
    unfold data slope
    rw [he,Real.log_mul hb.ne' hp.ne']
    change 2*(Real.log b+Real.log (1+h/b))-2*Real.log b-h*(2/b)=_
    ring
  rw [hd,abs_mul,show |(2:ℝ)|=2 by norm_num]
  calc
    2*|Real.log (1+h/b)-h/b| ≤ 4*(h/b)^2 := by linarith
    _ = 4*|h|^2/b^2 := by rw [sq_abs]; ring
    _ ≤ 4*|h|^2/a^2 := div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos ha) ((sq_le_sq₀ ha.le hb.le).mpr hab)
    _ = _ := by ring

def correction (D : Domain) (a : ℝ) (ξ : ℂ) := lift D (data a ξ)
def derivative (D : Domain) (a : ℝ) (ξ : ℂ) := lift D (slope a ξ)

theorem correction_remainder {D : Domain} {a h : ℝ} (ha : 0 < a)
    (hh : |h| ≤ a/2) (ξ : ℂ) : ∀ z ∈ closure D.region,
    |correction D (a+h) ξ z-correction D a ξ z-h*derivative D a ξ z|
      ≤ (4/a^2)*|h|^2 := by
  have hah : 0 < a+h := by have := (abs_le.mp hh).1; linarith
  have hc := (data_continuous ha ξ).continuousOn (s := frontier D.region)
  have hs := (slope_continuous ha ξ).continuousOn (s := frontier D.region)
  have he := envelope_eq D.isOpen D.compact
    ((lift_spec D hc).1.add ((lift_spec D hs).1.const_smul h))
    (g := fun z => data a ξ z+h*slope a ξ z) (fun z hz => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        (lift_spec D hc).2 hz,(lift_spec D hs).2 hz])
  have H := lift_stability D (h := fun z => data a ξ z+h*slope a ξ z)
    (C := (4/a^2)*|h|^2) (data_continuous hah ξ).continuousOn
    (hc.add (continuousOn_const.mul hs))
    (fun z _ => by simpa only [sub_add_eq_sub_sub] using data_remainder ha hh ξ z)
  intro z hz
  have HZ := H z hz
  change EqOn (lift D (fun z => data a ξ z+h*slope a ξ z)) _ _ at he
  rw [he hz] at HZ
  simpa only [correction,derivative,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sub_add_eq_sub_sub] using HZ

/-- A total Banach-valued family agreeing with the actual correction for a>0. -/
def family (D : Domain) (ξ : ℂ) (a : ℝ) : C(closure D.region,ℝ) := by
  classical
  exact if ha : 0<a then extend D
    ⟨fun z => data a ξ z, (data_continuous ha ξ).comp continuous_subtype_val⟩ else 0

def derivativeFunction (D : Domain) (ξ : ℂ) {a : ℝ} (ha : 0<a) :
    C(closure D.region,ℝ) := extend D
      ⟨fun z => slope a ξ z, (slope_continuous ha ξ).comp continuous_subtype_val⟩

theorem family_apply (D : Domain) (ξ : ℂ) {a : ℝ} (ha : 0<a)
    (z : closure D.region) : family D ξ a z = correction D a ξ z := by
  simp only [family,dite_eq_left ha]
  have hs := lift_spec D (data_continuous ha ξ).continuousOn
  apply (envelope_eq D.isOpen D.compact hs.1 (fun x hx => ?_)) z.property
  rw [hs.2 hx]
  simp [boundaryData,hx]

theorem derivativeFunction_apply (D : Domain) (ξ : ℂ) {a : ℝ} (ha : 0<a)
    (z : closure D.region) : derivativeFunction D ξ ha z = derivative D a ξ z := by
  have hs := lift_spec D (slope_continuous ha ξ).continuousOn
  apply (envelope_eq D.isOpen D.compact hs.1 (fun x hx => ?_)) z.property
  rw [hs.2 hx]
  simp [boundaryData,hx]

/-- Differentiability in the whole closed-domain uniform norm. -/
theorem family_hasDerivAt (D : Domain) (ξ : ℂ) {a : ℝ} (ha : 0<a) :
    HasDerivAt (family D ξ) (derivativeFunction D ξ ha) a := by
  change HasFDerivAt (family D ξ) _ a
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < min (a/2) (ε*a^2/4) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with h hh
  simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hh
  have hsmall : |h| ≤ a/2 := (hh.trans_le (min_le_left _ _)).le
  have hεsmall : |h| ≤ ε*a^2/4 := (hh.trans_le (min_le_right _ _)).le
  have hah : 0<a+h := by have := (abs_le.mp hsmall).1; linarith
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖family D ξ (a+h) z-family D ξ a z-h*derivativeFunction D ξ ha z‖ ≤ ε*‖h‖
  rw [family_apply D ξ hah,family_apply D ξ ha,derivativeFunction_apply,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply (correction_remainder ha hsmall ξ z z.property).trans
  have HK : (4/a^2)*|h| ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    linarith
  calc
    (4/a^2)*|h|^2 = ((4/a^2)*|h|)*|h| := by ring
    _ ≤ ε*|h| := mul_le_mul_of_nonneg_right HK (abs_nonneg _)

end PDELibNextR13.ProjectionScale
