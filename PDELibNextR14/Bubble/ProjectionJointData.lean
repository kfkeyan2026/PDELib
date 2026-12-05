import PDELibNextR13.Bubble.ProjectionScaleC1

/-!
# Joint squared-scale and centre expansion of actual bubble boundary data

Original private PDELib R14 proofs by OpenAI Codex, 2026. Reuses the verified
Perron/logarithm and real inner-product tools, retaining inherited attribution.
The joint Taylor remainder is proved from the actual logarithmic boundary data;
no parameter differentiability or harmonic-solver regularity is assumed.
-/
noncomputable section
open Set Real InnerProductSpace
namespace PDELibNextR14.ProjectionJointData
open PDELibNextR7.MovingProjection
open PDELibNextR13.ProjectionScale
open PDELibNextR8

/-- Genuine joint first variation, with `h.1` the squared-scale displacement. -/
def variation (p h : ℝ × ℂ) (z : ℂ) : ℝ :=
  2*(h.1-2*inner ℝ (z-p.2) h.2)/(p.1+sqDist p.2 z)

theorem variation_continuous {p : ℝ × ℂ} (ha : 0<p.1) (h : ℝ × ℂ) :
    Continuous (variation p h) := by
  have hc : Continuous (fun z : ℂ => p.1+sqDist p.2 z) := by
    unfold sqDist
    fun_prop
  apply Continuous.div
  · exact continuous_const.mul (continuous_const.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).inner continuous_const)))
  · exact hc
  · exact fun z => (denominator_pos ha p.2 z).ne'

theorem variation_bound {p h : ℝ × ℂ} {z : ℂ} {R : ℝ}
    (ha : 0<p.1) (hR : ‖z-p.2‖≤R) :
    |variation p h z| ≤ (2*(1+2*R)/p.1)*‖h‖ := by
  have hR0 : 0≤R := (norm_nonneg _).trans hR
  have h1 : |h.1|≤‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have h2 : ‖h.2‖≤‖h‖ := norm_snd_le h
  have hb : |inner ℝ (z-p.2) h.2|≤R*‖h‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul hR h2 (norm_nonneg _) hR0
  have hden := denominator_pos ha p.2 z
  have hbase : p.1≤p.1+sqDist p.2 z := by unfold sqDist; nlinarith [sq_nonneg ‖z-p.2‖]
  have hn : |h.1-2*inner ℝ (z-p.2) h.2|≤(1+2*R)*‖h‖ := by
    calc
      _ ≤ |h.1|+|2*inner ℝ (z-p.2) h.2| := abs_sub _ _
      _ = |h.1|+2*|inner ℝ (z-p.2) h.2| := by rw [abs_mul]; norm_num
      _ ≤ (1+2*R)*‖h‖ := by nlinarith
  unfold variation
  rw [abs_div,abs_mul,abs_of_pos hden,show |(2:ℝ)|=2 by norm_num]
  calc
    _ ≤ 2*((1+2*R)*‖h‖)/(p.1+sqDist p.2 z) := by gcongr
    _ ≤ 2*((1+2*R)*‖h‖)/p.1 := div_le_div_of_nonneg_left (by positivity) ha hbase
    _ = _ := by ring

/-- An explicit quadratic constant; its parameters are the base positive scale
and a bound for the distances of boundary points from the chosen centre. -/
def remainderConstant (a R : ℝ) : ℝ := 4*((2+2*R)/a)^2+2/a

/-- Joint boundary Taylor estimate, including simultaneous scale/centre changes. -/
theorem data_joint_remainder {p h : ℝ × ℂ} {z : ℂ} {R : ℝ}
    (ha : 0<p.1) (hR : ‖z-p.2‖≤R)
    (hh1 : ‖h‖≤1) (hh2 : ‖h‖≤p.1/(2*(2+2*R))) :
    |data (p.1+h.1) (p.2+h.2) z-data p.1 p.2 z-variation p h z|
      ≤ remainderConstant p.1 R*‖h‖^2 := by
  let B := p.1+sqDist p.2 z
  let b := inner ℝ (z-p.2) h.2
  let K := 2+2*R
  let u := (h.1-2*b+‖h.2‖^2)/B
  have hR0 : 0≤R := (norm_nonneg _).trans hR
  have hK : 0<K := by dsimp [K]; positivity
  have hB : 0<B := denominator_pos ha p.2 z
  have hbase : p.1≤B := by dsimp [B,sqDist]; nlinarith [sq_nonneg ‖z-p.2‖]
  have h1 : |h.1|≤‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have h2 : ‖h.2‖≤‖h‖ := norm_snd_le h
  have hb : |b|≤R*‖h‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul hR h2 (norm_nonneg _) hR0
  have hpow : ‖h.2‖^2≤‖h‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h2
  have hpow1 : ‖h.2‖^2≤‖h‖ := by nlinarith [norm_nonneg h]
  have hn : |h.1-2*b+‖h.2‖^2|≤K*‖h‖ := by
    calc
      _ ≤ |h.1-2*b|+|‖h.2‖^2| := abs_add_le _ _
      _ ≤ (|h.1|+|2*b|)+‖h.2‖^2 := by
        rw [abs_of_nonneg (sq_nonneg ‖h.2‖)]; linarith [abs_sub h.1 (2*b)]
      _ = |h.1|+2*|b|+‖h.2‖^2 := by rw [abs_mul]; norm_num
      _ ≤ K*‖h‖ := by dsimp [K]; nlinarith
  have huBound : |u|≤(K/p.1)*‖h‖ := by
    dsimp only [u]
    rw [abs_div,abs_of_pos hB]
    calc
      _ ≤ K*‖h‖/B := by gcongr
      _ ≤ K*‖h‖/p.1 := div_le_div_of_nonneg_left (by positivity) ha hbase
      _ = _ := by ring
  have huHalf : |u|≤1/2 := by
    apply huBound.trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha).mpr
    have HH : ‖h‖*(2*K)≤p.1 := (le_div_iff₀ (by positivity : 0<2*K)).mp hh2
    nlinarith
  have hgeom : p.1+h.1+sqDist (p.2+h.2) z = B*(1+u) := by
    unfold sqDist
    rw [show z-(p.2+h.2)=(z-p.2)-h.2 by abel,norm_sub_sq_real]
    change p.1+h.1+(‖z-p.2‖^2-2*b+‖h.2‖^2)=B*(1+u)
    dsimp [u,B,sqDist]
    field_simp
    ring
  have hlog : Real.log (p.1+h.1+sqDist (p.2+h.2) z)=Real.log B+Real.log (1+u) := by
    rw [hgeom,Real.log_mul hB.ne' (by have := (abs_le.mp huHalf).1; linarith)]
  have he : data (p.1+h.1) (p.2+h.2) z-data p.1 p.2 z-variation p h z=
      2*(Real.log (1+u)-u)+2*‖h.2‖^2/B := by
    unfold data variation
    rw [hlog]
    change 2*(Real.log B+Real.log (1+u))-2*Real.log B-2*(h.1-2*b)/B=_
    dsimp [u]
    ring
  have huSq : u^2≤(K/p.1)^2*‖h‖^2 := by
    calc
      _ = |u|^2 := (sq_abs _).symm
      _ ≤ ((K/p.1)*‖h‖)^2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr huBound
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ |2*(Real.log (1+u)-u)|+|2*‖h.2‖^2/B| := abs_add_le _ _
    _ = 2*|Real.log (1+u)-u|+2*‖h.2‖^2/B := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*‖h.2‖^2/B)]; norm_num
    _ ≤ 4*u^2+2*‖h.2‖^2/B := by linarith [HarmonicCenter.log_remainder huHalf]
    _ ≤ 4*((K/p.1)^2*‖h‖^2)+2*‖h‖^2/p.1 := by
      gcongr
    _ = remainderConstant p.1 R*‖h‖^2 := by dsimp [remainderConstant,K]; ring

end PDELibNextR14.ProjectionJointData
