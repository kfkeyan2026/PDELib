import PDELibNextR7.Bubble.ProjectionResidualExamples

/-!
# A genuine scale-small global weighted residual on regular planar domains
Original private PDELib proof. All estimates concern the actual projected
bubble and its original Gelfand PDE residual. The fixed geometry constants
are independent of the centre and scale when their geometric hypotheses
are uniform. This does NOT assert an inverse in the displayed weighted norm.
-/
noncomputable section
open Set Metric InnerProductSpace Real
namespace PDELibNextR7.MovingProjection

def gelfandResidual (D : Domain) (a : ℝ) (ξ z : ℂ) :=
  -Laplacian.laplacian (projected D a ξ) z-
    matchingLoad D a ξ*Real.exp (projected D a ξ z)

/-- Under x=ξ+δy and a=δ² this is δ²(1+|y|²)^(3/2). -/
def sourceWeight (a : ℝ) (ξ z : ℂ) :=
  (Real.sqrt (a+sqDist ξ z))^3/Real.sqrt a

def exponentCap (d R : ℝ) := 2*regularAmplitude d R+2/d^2

def residualConstant (d R r : ℝ) :=
  8*Real.exp (exponentCap d R)*
    (4*regularAmplitude d R/r+2/d^2+2*exponentCap d R/r)

theorem sourceWeight_nonneg {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    0≤sourceWeight a ξ z := by unfold sourceWeight; positivity

theorem weighted_density {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    sourceWeight a ξ z*(8*a/(a+sqDist ξ z)^2)=
      8*Real.sqrt a/Real.sqrt (a+sqDist ξ z) := by
  have hq : 0<a+sqDist ξ z := by unfold sqDist; positivity
  have hs := Real.sq_sqrt hq.le
  have hd := Real.sq_sqrt ha.le
  have hsp := Real.sqrt_pos.mpr hq
  have hdp := Real.sqrt_pos.mpr ha
  unfold sourceWeight
  generalize hsdef : Real.sqrt (a+sqDist ξ z)=s at *
  generalize hddef : Real.sqrt a=δ at *
  rw [← hs,← hd]
  field_simp

/-- Global exponent control follows from boundary bounds and the maximum
principle; it contains no assumed estimate for a harmonic gradient. -/
theorem exponent_defect_global {D : Domain} {a d R : ℝ} {ξ z : ℂ}
    (ha : 0≤a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (hz : z ∈ closure D.region) :
    |regularLift D ξ z-regularLift D ξ ξ+error D a ξ z|≤exponentCap d R := by
  have hH1 := regularLift_bound hd hsep houter z hz
  have hH2 := regularLift_bound hd hsep houter ξ hξ
  have hE := (error_harmonic_bounds ha hd hsep).2 z hz
  have hE1 : error D a ξ z≤2/d^2 := hE.2.trans (by gcongr; linarith)
  have H1 := abs_sub (regularLift D ξ z) (regularLift D ξ ξ)
  have H2 := abs_add_le (regularLift D ξ z-regularLift D ξ ξ) (error D a ξ z)
  rw [abs_of_nonneg hE.1] at H2
  unfold exponentCap
  linarith

/-- Global residual estimate before applying the physical source weight. -/
theorem projected_residual_global {D : Domain} {a d R : ℝ} {ξ z : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hξ : ξ ∈ closure D.region) (hz : z ∈ D.region) :
    |gelfandResidual D a ξ z|≤
      (8*a/(a+sqDist ξ z)^2)*Real.exp (exponentCap d R)*exponentCap d R := by
  unfold gelfandResidual
  rw [projected_gelfand_residual ha hd hsep hz,abs_mul,
    abs_of_nonneg (show 0≤8*a/(a+sqDist ξ z)^2 by positivity),abs_sub_comm]
  have H := exponential_difference_bound (exponent_defect_global ha.le ha1 hd hsep houter hξ (subset_closure hz))
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

/-- Uniform global smallness in the explicit physical σ=1 source weight.
The assumptions are geometric, not a residual estimate or PDE inverse. -/
theorem weighted_projected_residual {D : Domain} {a d R r : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) :
    ∀ z ∈ D.region, sourceWeight a ξ z*|gelfandResidual D a ξ z|≤
      residualConstant d R r*Real.sqrt a := by
  intro z hz
  have hξ : ξ ∈ closure D.region := subset_closure (hball (mem_closedBall_self hr.le))
  have hM := regularAmplitude_nonneg d R
  have hcap : 0≤exponentCap d R := by unfold exponentCap; positivity
  have hco : 0≤4*regularAmplitude d R/r+2/d^2 := by positivity
  have hextra : 0≤2*exponentCap d R/r := by positivity
  have hq : 0<a+sqDist ξ z := by unfold sqDist; positivity
  have hsp : 0<Real.sqrt (a+sqDist ξ z) := Real.sqrt_pos.mpr hq
  have hdp : 0<Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs := Real.sq_sqrt hq.le
  have hds := Real.sq_sqrt ha.le
  have hd1 : Real.sqrt a≤1 := Real.sqrt_le_one.mpr ha1
  have hδs : Real.sqrt a≤Real.sqrt (a+sqDist ξ z) := Real.sqrt_le_sqrt (by unfold sqDist; nlinarith [sq_nonneg ‖z-ξ‖])
  have has : a≤Real.sqrt (a+sqDist ξ z) := (show a≤Real.sqrt a by nlinarith).trans hδs
  have hρs : ‖z-ξ‖≤Real.sqrt (a+sqDist ξ z) := by
    apply (sq_le_sq₀ (norm_nonneg _) hsp.le).mp
    rw [hs]
    unfold sqDist
    linarith
  by_cases hnear : ‖z-ξ‖≤r/2
  · have hB := exponent_defect_bound ha.le hd hr hsep houter hball hnear
    have hBcap : residualFactor d R r a ξ z≤exponentCap d R := by
      have H1 := mul_le_mul_of_nonneg_left hnear (show 0≤4*regularAmplitude d R/r by positivity)
      have H2 : 2*a/d^2≤2/d^2 := by gcongr; linarith
      have he : (4*regularAmplitude d R/r)*(r/2)=2*regularAmplitude d R := by field_simp; ring
      unfold residualFactor exponentCap
      rw [he] at H1
      linarith
    have hBs : residualFactor d R r a ξ z≤
        Real.sqrt (a+sqDist ξ z)*(4*regularAmplitude d R/r+2/d^2) := by
      have H1 := mul_le_mul_of_nonneg_left hρs (show 0≤4*regularAmplitude d R/r by positivity)
      have H2 := mul_le_mul_of_nonneg_left has (show 0≤2/d^2 by positivity)
      unfold residualFactor
      calc
        _ = (4*regularAmplitude d R/r)*‖z-ξ‖+(2/d^2)*a := by ring
        _ ≤ (4*regularAmplitude d R/r)*Real.sqrt (a+sqDist ξ z)+(2/d^2)*Real.sqrt (a+sqDist ξ z) := add_le_add H1 H2
        _ = _ := by ring
    have H := mul_le_mul_of_nonneg_left
      (projected_residual_near_center ha hd hr hsep houter hball hnear) (sourceWeight_nonneg ha ξ z)
    change sourceWeight a ξ z*|gelfandResidual D a ξ z|≤_ at H
    have hmul : sourceWeight a ξ z*((8*a/(a+sqDist ξ z)^2)*
        Real.exp (residualFactor d R r a ξ z)*residualFactor d R r a ξ z)=
        (8*Real.sqrt a/Real.sqrt (a+sqDist ξ z))*
          Real.exp (residualFactor d R r a ξ z)*residualFactor d R r a ξ z := by
      rw [← weighted_density ha ξ z]
      ring
    rw [hmul] at H
    have hB0 := residualFactor_nonneg hd hr ha.le R ξ z
    have Hsmall : (8*Real.sqrt a/Real.sqrt (a+sqDist ξ z))*
        Real.exp (residualFactor d R r a ξ z)*residualFactor d R r a ξ z≤
        8*Real.sqrt a*Real.exp (exponentCap d R)*(4*regularAmplitude d R/r+2/d^2) := by
      calc
        _ ≤ (8*Real.sqrt a/Real.sqrt (a+sqDist ξ z))*Real.exp (exponentCap d R)*
            (Real.sqrt (a+sqDist ξ z)*(4*regularAmplitude d R/r+2/d^2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBcap) (by positivity)) hBs hB0 (by positivity)
        _ = _ := by field_simp
    apply (H.trans Hsmall).trans
    unfold residualConstant
    nlinarith [mul_nonneg (show 0≤8*Real.sqrt a*Real.exp (exponentCap d R) by positivity) hextra]
  · have hfar : r/2≤‖z-ξ‖ := le_of_not_ge hnear
    have hsr : r/2≤Real.sqrt (a+sqDist ξ z) := hfar.trans hρs
    have H := mul_le_mul_of_nonneg_left (projected_residual_global ha ha1 hd hsep houter hξ hz)
      (sourceWeight_nonneg ha ξ z)
    have hmul : sourceWeight a ξ z*((8*a/(a+sqDist ξ z)^2)*Real.exp (exponentCap d R)*exponentCap d R)=
        (8*Real.sqrt a/Real.sqrt (a+sqDist ξ z))*Real.exp (exponentCap d R)*exponentCap d R := by
      rw [← weighted_density ha ξ z]; ring
    rw [hmul] at H
    have hratio : 8*Real.sqrt a/Real.sqrt (a+sqDist ξ z)≤16*Real.sqrt a/r := by
      have HH := div_le_div_of_nonneg_left (show 0≤8*Real.sqrt a by positivity) (half_pos hr) hsr
      convert HH using 1; ring
    have Hsmall := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hratio (Real.exp_pos (exponentCap d R)).le) hcap
    apply (H.trans Hsmall).trans
    unfold residualConstant
    calc
      _ = 8*Real.sqrt a*Real.exp (exponentCap d R)*(2*exponentCap d R/r) := by ring
      _ ≤ 8*Real.sqrt a*Real.exp (exponentCap d R)*
          (4*regularAmplitude d R/r+2/d^2+2*exponentCap d R/r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring


/-- Verification of the physical weight under the actual moving and shrinking
coordinate change. No identification with a literature norm is assumed. -/
theorem sourceWeight_rescaled {δ : ℝ} (hδ : 0<δ) (ξ y : ℂ) :
    sourceWeight (δ^2) ξ (ξ+(δ:ℂ)*y)=
      δ^2*(Real.sqrt (1+‖y‖^2))^3 := by
  have hr : Real.sqrt (δ^2)=δ := Real.sqrt_sq hδ.le
  have hs : sqDist ξ (ξ+(δ:ℂ)*y)=δ^2*‖y‖^2 := by
    simp [sqDist,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,mul_pow]
  unfold sourceWeight
  rw [hs,show δ^2+δ^2*‖y‖^2=δ^2*(1+‖y‖^2) by ring,Real.sqrt_mul (sq_nonneg δ),hr]
  field_simp

def weightedResidualSize (D : Domain) (a : ℝ) (ξ : ℂ) :=
  sSup ((fun z => sourceWeight a ξ z*|gelfandResidual D a ξ z|) '' D.region)

/-- A supremum certificate for the explicitly defined physical weighted size. -/
theorem weightedResidualSize_le {D : Domain} {a d R r : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) :
    0≤weightedResidualSize D a ξ ∧
      weightedResidualSize D a ξ≤residualConstant d R r*Real.sqrt a := by
  have hb := weighted_projected_residual ha ha1 hd hr hsep houter hball
  have hξ : ξ ∈ D.region := hball (mem_closedBall_self hr.le)
  have hnon : ((fun z => sourceWeight a ξ z*|gelfandResidual D a ξ z|) '' D.region).Nonempty :=
    ⟨_,ξ,hξ,rfl⟩
  have hBdd : BddAbove ((fun z => sourceWeight a ξ z*|gelfandResidual D a ξ z|) '' D.region) := by
    refine ⟨residualConstant d R r*Real.sqrt a,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hb z hz
  constructor
  · exact (mul_nonneg (sourceWeight_nonneg ha ξ ξ) (abs_nonneg _)).trans
      (le_csSup hBdd (show sourceWeight a ξ ξ*|gelfandResidual D a ξ ξ| ∈
        ((fun z => sourceWeight a ξ z*|gelfandResidual D a ξ z|) '' D.region) from ⟨ξ,hξ,rfl⟩))
  · apply csSup_le hnon
    rintro _ ⟨z,hz,rfl⟩
    exact hb z hz

/-- Concrete all-domain, all-moving-centre annulus estimate. -/
theorem annulus_weighted_residual {a : ℝ} (ha : 0<a) (ha1 : a≤1) {ξ : ℂ}
    (hξ : ‖ξ‖=3/4) :
    0≤weightedResidualSize annulus a ξ ∧
      weightedResidualSize annulus a ξ≤residualConstant (1/4) 2 (1/8)*Real.sqrt a :=
  weightedResidualSize_le ha ha1 (by norm_num) (by norm_num)
    (annulus_center_separated hξ) (annulus_outer_distance hξ) (annulus_interior_ball hξ)

/-- Uniformity permits an ARBITRARY moving selection of centres on the circle;
no centre continuity is needed for the weighted residual to vanish. -/
theorem annulus_weighted_residual_tendsto_zero (ξ : ℝ → ℂ)
    (hξ : ∀ a, 0<a → a<1 → ‖ξ a‖=3/4) :
    Filter.Tendsto (fun a => weightedResidualSize annulus a (ξ a))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hpos : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), 0<a := self_mem_nhdsWithin
  have hone : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), a<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0),
      0≤weightedResidualSize annulus a (ξ a) ∧
      weightedResidualSize annulus a (ξ a)≤residualConstant (1/4) 2 (1/8)*Real.sqrt a := by
    filter_upwards [hpos,hone] with a ha ha1
    exact annulus_weighted_residual ha ha1.le (hξ a ha ha1)
  have hc : Continuous (fun a : ℝ => residualConstant (1/4) 2 (1/8)*Real.sqrt a) := by fun_prop
  have ht : Filter.Tendsto (fun a : ℝ => residualConstant (1/4) 2 (1/8)*Real.sqrt a)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hc.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=(0:ℝ))
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) ht


/-- The matching parameter is strictly on the positive side for a>0. -/
theorem matchingLoad_positive {a : ℝ} (ha : 0<a) (D : Domain) (ξ : ℂ) :
    0<matchingLoad D a ξ := by unfold matchingLoad; positivity

/-- Explicit comparability of the proposed parameter to the squared scale.
This estimates the parameter choice; it does not solve the reduced equation. -/
theorem matchingLoad_bounds {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0≤a) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R) (hξ : ξ ∈ closure D.region) :
    8*a*Real.exp (-regularAmplitude d R)≤matchingLoad D a ξ ∧
      matchingLoad D a ξ≤8*a*Real.exp (regularAmplitude d R) := by
  have H := abs_le.mp (regularLift_bound hd hsep houter ξ hξ)
  unfold matchingLoad
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem annulus_matchingLoad_tendsto_zero (ξ : ℝ → ℂ)
    (hξ : ∀ a, 0<a → a<1 → ‖ξ a‖=3/4) :
    Filter.Tendsto (fun a => matchingLoad annulus a (ξ a))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hpos : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), 0<a := self_mem_nhdsWithin
  have hone : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), a<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0),
      0≤matchingLoad annulus a (ξ a) ∧
      matchingLoad annulus a (ξ a)≤8*a*Real.exp (regularAmplitude (1/4) 2) := by
    filter_upwards [hpos,hone] with a ha ha1
    have hc := hξ a ha ha1
    exact ⟨(matchingLoad_positive ha annulus (ξ a)).le,
      (matchingLoad_bounds ha.le (by norm_num) (annulus_center_separated hc)
        (annulus_outer_distance hc) (subset_closure (annulus_center_inside hc))).2⟩
  have hc : Continuous (fun a : ℝ => 8*a*Real.exp (regularAmplitude (1/4) 2)) := by fun_prop
  have ht : Filter.Tendsto (fun a : ℝ => 8*a*Real.exp (regularAmplitude (1/4) 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hc.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=(0:ℝ))
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) ht

end PDELibNextR7.MovingProjection


