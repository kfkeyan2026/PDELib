import PDELibNextR7.Bubble.ProjectionEquation

/-!
# Projection identification and the real Gelfand residual
Original private PDELib proofs. The projected function is identified with the
actual full-space bubble minus its Perron harmonic boundary lift. The final
formula displays the remaining nonlinear residual; it does not silently set
that residual to zero or assume a solved reduced equation.
-/
noncomputable section
open Set Metric InnerProductSpace Real
namespace PDELibNextR7.MovingProjection
open PDELib.Elliptic DomainPerron

/-- Standard Liouville bubble, with physical centre ξ and squared scale a. -/
def wholeBubble (a : ℝ) (ξ z : ℂ) := Real.log (8*a)+core a ξ z

theorem wholeBubble_continuous {a : ℝ} (ha : 0<a) (ξ : ℂ) :
    Continuous (wholeBubble a ξ) := by
  apply continuous_const.add
  exact continuous_iff_continuousAt.mpr (fun z => (core_smooth ha ξ z).continuousAt)

/-- Identification with the usual harmonic Dirichlet projection of the bubble. -/
theorem actual_projection {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ∀ z ∈ closure D.region,
      projected D a ξ z=wholeBubble a ξ z-lift D (wholeBubble a ξ) z := by
  have hH := regularLift_harmonic hd hsep
  have hE := (error_harmonic_bounds ha.le hd hsep).1
  let b := (fun _ : ℂ => Real.log (8*a))-(regularLift D ξ+error D a ξ)
  have hb : HarmonicContOnCl b D.region := (hH.add hE).const_sub _
  have ht : EqOn b (wholeBubble a ξ) (frontier D.region) := by
    intro z hz
    have hp := projected_boundary ha.le hd hsep z hz
    dsimp [b,wholeBubble,projected] at *
    linarith
  have he : EqOn (lift D (wholeBubble a ξ)) b (closure D.region) :=
    envelope_eq D.isOpen D.compact hb ht
  intro z hz
  rw [he hz]
  dsimp [b,wholeBubble,projected]
  ring

theorem wholeBubble_density {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    Real.exp (wholeBubble a ξ z)=8*a/(a+sqDist ξ z)^2 := by
  have hq : 0<a+sqDist ξ z := by unfold sqDist; positivity
  unfold wholeBubble core
  rw [Real.exp_add,Real.exp_log (by positivity : 0<8*a)]
  rw [show -2*Real.log (a+sqDist ξ z)=-(Real.log (a+sqDist ξ z)+Real.log (a+sqDist ξ z)) by ring]
  rw [Real.exp_neg,Real.exp_add,Real.exp_log hq]
  ring

/-- Its source really is the exponential of the physical full-plane bubble. -/
theorem projected_equation_exp {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ D.region) :
    -Laplacian.laplacian (projected D a ξ) z=Real.exp (wholeBubble a ξ z) := by
  rw [projected_equation ha hd hsep hz,wholeBubble_density ha]

theorem projected_density {D : Domain} {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    Real.exp (projected D a ξ z)=
      Real.exp (regularLift D ξ z+error D a ξ z)/(a+sqDist ξ z)^2 := by
  have hq : 0<a+sqDist ξ z := by unfold sqDist; positivity
  unfold projected core
  rw [show -2*Real.log (a+sqDist ξ z)+regularLift D ξ z+error D a ξ z=
    (regularLift D ξ z+error D a ξ z)-(Real.log (a+sqDist ξ z)+Real.log (a+sqDist ξ z)) by ring]
  simp only [Real.exp_sub,Real.exp_add,Real.exp_log hq,pow_two]

/-- Leading scale choice, explicitly depending on the regular harmonic value
at the bubble centre. The parameter equation is not asserted to be solved. -/
def matchingLoad (D : Domain) (a : ℝ) (ξ : ℂ) :=
  8*a*Real.exp (-regularLift D ξ ξ)

/-- Exact residual in the ORIGINAL nonlinear PDE after harmonic projection. -/
theorem projected_gelfand_residual {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ D.region) :
    -Laplacian.laplacian (projected D a ξ) z-
      matchingLoad D a ξ*Real.exp (projected D a ξ z)=
      (8*a/(a+sqDist ξ z)^2)*
        (1-Real.exp (regularLift D ξ z-regularLift D ξ ξ+error D a ξ z)) := by
  rw [projected_equation ha hd hsep hz,projected_density ha]
  unfold matchingLoad
  rw [show regularLift D ξ z-regularLift D ξ ξ+error D a ξ z=
    -regularLift D ξ ξ+(regularLift D ξ z+error D a ξ z) by ring]
  simp only [Real.exp_add]
  ring

/-- The harmonic expansion error enters the nonlinear density multiplicatively,
with an explicitly controlled factor. -/
theorem projected_density_comparison {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ closure D.region) :
    Real.exp (regularLift D ξ z)/(a+sqDist ξ z)^2 ≤ Real.exp (projected D a ξ z) ∧
    Real.exp (projected D a ξ z) ≤
      Real.exp (2*a/d^2)*(Real.exp (regularLift D ξ z)/(a+sqDist ξ z)^2) := by
  have he := (error_harmonic_bounds ha.le hd hsep).2 z hz
  rw [projected_density ha,Real.exp_add]
  have hlow : 1≤Real.exp (error D a ξ z) := Real.one_le_exp_iff.mpr he.1
  have hhigh := Real.exp_le_exp.mpr he.2
  have hq : 0<(a+sqDist ξ z)^2 := by unfold sqDist; positivity
  constructor
  · apply (div_le_div_iff_of_pos_right hq).mpr
    nlinarith [Real.exp_pos (regularLift D ξ z)]
  · calc
      _ ≤ (Real.exp (regularLift D ξ z)*Real.exp (2*a/d^2))/(a+sqDist ξ z)^2 := by
        gcongr
      _ = _ := by ring

end PDELibNextR7.MovingProjection
