import PDELibNextR4.Elliptic.PerronExteriorDirichlet
import PDELibBubble.Disk
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moving Liouville bubbles: actual general-domain harmonic projection

Original Lean implementation for the user's private PDELib research project.
The harmonic extension is the already verified Perron envelope (R4), whose
comparison theory ultimately reuses mathlib and the attributed
DifferentialGeometry modules. No external source code is copied in this file.

For a centre separated from the boundary by d>0, the genuine harmonic projection
has expansion -2 log(a+|z-ξ|²)+Hξ+Ea,ξ, with 0≤Ea,ξ≤2a/d² on the WHOLE closed
regular planar domain. This is a projection estimate, not a nonlinear solution
or a uniform inverse theorem. Centre differentiability of the harmonic lift is
not presumed by these statements.
-/
noncomputable section
open Set Metric InnerProductSpace Real
namespace PDELibNextR7.MovingProjection
open PDELib.Elliptic DomainPerron

/-- Geometric regularity only; harmonic solvability is derived from R4. -/
structure Domain where
  region : Set ℂ
  isOpen : IsOpen region
  compact : IsCompact (closure region)
  regular : ∀ p ∈ frontier region, ∃ b : ℂ → ℝ, Barrier region p b

/-- The verified full Perron envelope, not a postulated solution operator. -/
def lift (D : Domain) (g : ℂ → ℝ) := envelope D.region g

theorem lift_spec (D : Domain) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier D.region)) :
    HarmonicContOnCl (lift D g) D.region ∧
      EqOn (lift D g) g (frontier D.region) :=
  classical_full_envelope_regular_planar D.isOpen D.compact D.regular hg

/-- Maximum-principle stability for the actual Perron harmonic extension. -/
theorem lift_bounds (D : Domain) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier D.region)) {m M : ℝ}
    (hb : ∀ z ∈ frontier D.region, m ≤ g z ∧ g z ≤ M) :
    ∀ z ∈ closure D.region, m ≤ lift D g z ∧ lift D g z ≤ M := by
  obtain ⟨hh,ht⟩ := lift_spec D hg
  have high := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier D.compact
    hh.2.upperSemicontinuousOn
    (fun z hz => (hh.1 z (D.isOpen.interior_eq ▸ hz)).1)
    (fun z hz => (hh.1 z (D.isOpen.interior_eq ▸ hz)).2.self_of_nhds.ge)
    (fun z hz => (ht hz).trans_le (hb z hz).2)
  have hn := hh.neg
  have low := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier D.compact
    hn.2.upperSemicontinuousOn
    (fun z hz => (hn.1 z (D.isOpen.interior_eq ▸ hz)).1)
    (fun z hz => (hn.1 z (D.isOpen.interior_eq ▸ hz)).2.self_of_nhds.ge)
    (fun z hz => show -lift D g z ≤ -m by rw [ht hz]; exact neg_le_neg (hb z hz).1)
  intro z hz
  exact ⟨neg_le_neg_iff.mp (low z hz),high z hz⟩

/-- Two extensions differ by no more than the difference of their boundary data. -/
theorem lift_stability (D : Domain) {g h : ℂ → ℝ}
    (hg : ContinuousOn g (frontier D.region)) (hh : ContinuousOn h (frontier D.region))
    {C : ℝ} (hb : ∀ z ∈ frontier D.region, |g z-h z| ≤ C) :
    ∀ z ∈ closure D.region, |lift D g z-lift D h z| ≤ C := by
  obtain ⟨hG,tG⟩ := lift_spec D hg
  obtain ⟨hH,tH⟩ := lift_spec D hh
  have he : EqOn (lift D (g-h)) (lift D g-lift D h) (closure D.region) :=
    envelope_eq D.isOpen D.compact (hG.sub hH) (fun z hz => by simp [tG hz,tH hz])
  have bounds := lift_bounds D (hg.sub hh) (fun z hz => abs_le.mp (hb z hz))
  intro z hz
  change |(lift D g-lift D h) z| ≤ C
  rw [← he hz]
  exact abs_le.mpr (bounds z hz)

/-- Squared physical distance from the moving centre. -/
def sqDist (ξ z : ℂ) : ℝ := ‖z-ξ‖^2

def regularData (ξ z : ℂ) := 2*Real.log (sqDist ξ z)
def defectData (a : ℝ) (ξ z : ℂ) := 2*Real.log (1+a/sqDist ξ z)
def core (a : ℝ) (ξ z : ℂ) := -2*Real.log (a+sqDist ξ z)
def regularLift (D : Domain) (ξ : ℂ) := lift D (regularData ξ)
def error (D : Domain) (a : ℝ) (ξ : ℂ) := lift D (defectData a ξ)
def projected (D : Domain) (a : ℝ) (ξ z : ℂ) :=
  core a ξ z + regularLift D ξ z + error D a ξ z

/-- Uniform separation is a geometric condition on the permitted centres. -/
def Separated (D : Domain) (d : ℝ) (ξ : ℂ) : Prop :=
  ∀ z ∈ frontier D.region, d ≤ ‖z-ξ‖

theorem distance_positive {D : Domain} {d : ℝ} {ξ z : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ frontier D.region) :
    0<sqDist ξ z := sq_pos_of_pos (hd.trans_le (hsep z hz))

theorem regularData_continuous {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    ContinuousOn (regularData ξ) (frontier D.region) := by
  have hc : Continuous (sqDist ξ) := by unfold sqDist; fun_prop
  exact continuousOn_const.mul (hc.continuousOn.log (fun z hz => (distance_positive hd hsep hz).ne'))

theorem defectData_continuous {D : Domain} {d a : ℝ} {ξ : ℂ}
    (hd : 0<d) (ha : 0≤a) (hsep : Separated D d ξ) :
    ContinuousOn (defectData a ξ) (frontier D.region) := by
  have hc : Continuous (sqDist ξ) := by unfold sqDist; fun_prop
  have hquot : ContinuousOn (fun z => a/sqDist ξ z) (frontier D.region) :=
    continuousOn_const.div hc.continuousOn (fun z hz => (distance_positive hd hsep hz).ne')
  exact continuousOn_const.mul ((continuousOn_const.add hquot).log
    (fun z hz => (show 0<1+a/sqDist ξ z by
      have hr := distance_positive hd hsep hz
      positivity).ne'))

/-- The raw boundary discrepancy has the expected O(a/d²) estimate. -/
theorem defectData_bounds {a d : ℝ} {ξ z : ℂ} (ha : 0≤a) (hd : 0<d)
    (hsep : d ≤ ‖z-ξ‖) :
    0 ≤ defectData a ξ z ∧ defectData a ξ z ≤ 2*a/d^2 := by
  have hr : 0<sqDist ξ z := sq_pos_of_pos (hd.trans_le hsep)
  have hq : 0≤a/sqDist ξ z := div_nonneg ha hr.le
  have hs : d^2 ≤ sqDist ξ z := (sq_le_sq₀ hd.le (norm_nonneg _)).2 hsep
  have hlog := Real.log_le_sub_one_of_pos (show 0<1+a/sqDist ξ z by linarith)
  have hrat : a/sqDist ξ z ≤ a/d^2 := div_le_div_of_nonneg_left ha (sq_pos_of_pos hd) hs
  unfold defectData
  constructor
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  · calc
      _ ≤ 2*(a/sqDist ξ z) := by linarith
      _ ≤ 2*(a/d^2) := by gcongr
      _ = _ := by ring

/-- Constructed harmonic expansion remainder, uniformly on the full closure. -/
theorem error_harmonic_bounds {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0≤a) (hd : 0<d) (hsep : Separated D d ξ) :
    HarmonicContOnCl (error D a ξ) D.region ∧
      (∀ z ∈ closure D.region, 0≤error D a ξ z ∧ error D a ξ z≤2*a/d^2) := by
  have hc := defectData_continuous hd ha hsep
  exact ⟨(lift_spec D hc).1,lift_bounds D hc (fun z hz => defectData_bounds ha hd (hsep z hz))⟩

theorem regularLift_harmonic {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    HarmonicContOnCl (regularLift D ξ) D.region :=
  (lift_spec D (regularData_continuous hd hsep)).1

/-- The projected bubble has exactly zero Dirichlet trace; no trace error remains. -/
theorem projected_boundary {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0≤a) (hd : 0<d) (hsep : Separated D d ξ) :
    ∀ z ∈ frontier D.region, projected D a ξ z=0 := by
  intro z hz
  have hr := distance_positive hd hsep hz
  have htH := (lift_spec D (regularData_continuous hd hsep)).2 hz
  have htE := (lift_spec D (defectData_continuous hd ha hsep)).2 hz
  change lift D (regularData ξ) z = _ at htH
  change lift D (defectData a ξ) z = _ at htE
  simp only [projected,regularLift,error,htH,htE,core,regularData,defectData]
  have hmul : a+sqDist ξ z = sqDist ξ z*(1+a/sqDist ξ z) := by field_simp; ring
  rw [hmul,Real.log_mul hr.ne' (by positivity : 1+a/sqDist ξ z≠0)]
  ring

/-- Precise projection expansion, in the same physical coordinates. -/
theorem projection_expansion {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0≤a) (hd : 0<d) (hsep : Separated D d ξ) :
    ∀ z ∈ closure D.region,
      |projected D a ξ z-(core a ξ z+regularLift D ξ z)| ≤ 2*a/d^2 := by
  intro z hz
  have he := (error_harmonic_bounds ha hd hsep).2 z hz
  simpa [projected,abs_of_nonneg he.1] using he.2


/-- Radial boundary discrepancy as a function of physical distance. -/
def radialDefect (a r : ℝ) := 2*Real.log (1+a/r^2)

theorem radialDefect_deriv {a r : ℝ} (ha : 0≤a) (hr : 0<r) :
    HasDerivAt (radialDefect a) (-4*a/(r*(a+r^2))) r := by
  have hd := (hasDerivAt_const r a).div ((hasDerivAt_id r).pow 2) (by positivity : r^2≠0)
  have hh := ((hd.const_add 1).log (by positivity : 1+a/r^2≠0)).const_mul 2
  convert hh using 1
  · rfl
  · simp [id]
    field_simp
    ring

theorem radialDefect_slope_bound {a d r : ℝ} (ha : 0≤a) (hd : 0<d) (hr : d≤r) :
    |-4*a/(r*(a+r^2))| ≤ 4*a/d^3 := by
  have hp : 0<r := hd.trans_le hr
  have hden : d^3 ≤ r*(a+r^2) := by nlinarith [mul_nonneg hp.le ha, pow_le_pow_left₀ hd.le hr 3]
  rw [abs_div,abs_mul,abs_of_nonneg ha,abs_of_pos (by positivity : 0<r*(a+r^2))]
  norm_num
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Crucially the constant is independent of the bubble scale and centre,
apart from the explicitly displayed a/d³. -/
theorem radialDefect_lipschitz {a d r s : ℝ} (ha : 0≤a) (hd : 0<d)
    (hr : d≤r) (hs : d≤s) :
    |radialDefect a r-radialDefect a s| ≤ (4*a/d^3)*|r-s| := by
  have H := (convex_Ici d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=radialDefect a) (f':=fun t => -4*a/(t*(a+t^2)))
    (fun t ht => (radialDefect_deriv ha (hd.trans_le ht)).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using radialDefect_slope_bound ha hd ht)
    (x:=s) (y:=r) hs hr
  simpa only [Real.norm_eq_abs] using H

/-- Boundary movement estimate requires only separation of the two centres;
there is no hidden convexity assumption on the allowed centre set. -/
theorem defectData_center_lipschitz {a d : ℝ} {ξ η z : ℂ}
    (ha : 0≤a) (hd : 0<d) (hξ : d≤‖z-ξ‖) (hη : d≤‖z-η‖) :
    |defectData a ξ z-defectData a η z| ≤ (4*a/d^3)*‖ξ-η‖ := by
  have H := radialDefect_lipschitz ha hd hξ hη
  have hn : |‖z-ξ‖-‖z-η‖| ≤ ‖ξ-η‖ := by
    simpa only [sub_sub_sub_cancel_left, norm_neg, norm_sub_rev] using abs_norm_sub_norm_le (z-ξ) (z-η)
  exact H.trans (mul_le_mul_of_nonneg_left hn (by positivity))

/-- The CONSTRUCTED harmonic projection error inherits the centre Lipschitz
bound in the full closed-domain supremum norm. -/
theorem error_center_lipschitz {D : Domain} {a d : ℝ} {ξ η : ℂ}
    (ha : 0≤a) (hd : 0<d) (hξ : Separated D d ξ) (hη : Separated D d η) :
    ∀ z ∈ closure D.region,
      |error D a ξ z-error D a η z| ≤ (4*a/d^3)*‖ξ-η‖ :=
  lift_stability D (defectData_continuous hd ha hξ) (defectData_continuous hd ha hη)
    (fun z hz => defectData_center_lipschitz ha hd (hξ z hz) (hη z hz))

end PDELibNextR7.MovingProjection

