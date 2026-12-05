import PDELibNextR7.Bubble.ProjectedDipole
import PDELibNextR7.Bubble.DipoleRegularity
import PDELibNextR7.Bubble.QuadrupoleCenter
import PDELibNextR7.Nonlinear.ClassicalCorrection

/-!
# Classical finite-mode projected inverse on the complete physical disk

Original PDELib Lean implementation, private research only, 2026.
We assemble the constructed x/y translation projections and regular quadrupole
inverse. All equations use the actual Cartesian Laplacian. The source subtractions,
whole-disk bounds, and regularity through the centre are explicit. This finite
three-mode theorem does not establish infinite Fourier synthesis, closure of a
nonlinear source class, or a general-domain moving-centre inverse.
-/
noncomputable section
open Real Set
open scoped ContDiff
namespace PDELibNextR7.FiniteModeInverse
open PDELibBubble.Disk PDELibBubble.Physical
open PDELibNextR6
open Nonlinear.Exponential

/-- Joint C² regularity supplies the coordinate derivatives used by `lap`. -/
theorem cartesianC2_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2)) : CartesianC2 f := by
  have hx (y : ℝ) : ContDiff ℝ 2 (fun x => f x y) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hy (x : ℝ) : ContDiff ℝ 2 (fun y => f x y) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun x y => ((hx y).differentiable (by norm_num)).differentiableAt,
    fun x y => ((hy x).differentiable (by norm_num)).differentiableAt,?_,?_⟩
  · intro x y
    have h : ContDiff ℝ 1 (deriv (fun x => f x y)) := (hx y).deriv'
    exact (h.differentiable (by norm_num)).differentiableAt
  · intro x y
    have h : ContDiff ℝ 1 (deriv (fun y => f x y)) := (hy x).deriv'
    exact (h.differentiable (by norm_num)).differentiableAt

def inverse (a L : ℝ) (gx gy g2 : ℝ → ℝ) (x y : ℝ) :=
  Dipole.projectedLift a L gx x y+Dipole.projectedLift a L gy y x+
    Quadrupole.solution a L g2 x y

/-- Original three-mode source before removing its two translation moments. -/
def source (a : ℝ) (gx gy g2 : ℝ → ℝ) (x y : ℝ) :=
  Dipole.forcing a gx x y+Dipole.forcing a gy y x+QuadrupoleCenter.forcing a g2 x y

/-- The finite-rank correction removes two actual translation moments. -/
def projectedSource (a L : ℝ) (gx gy g2 : ℝ → ℝ) (x y : ℝ) :=
  source a gx gy g2 x y-
    TranslationCutoff.coefficient L (outer a) gx*Dipole.forcing a TranslationCutoff.source x y-
    TranslationCutoff.coefficient L (outer a) gy*Dipole.forcing a TranslationCutoff.source y x

theorem projectedX_contDiff {a L : ℝ} (ha : 0<a) (hL : L≤-1)
    {g : ℝ → ℝ} (hg : Continuous g) (hv : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Dipole.projectedLift a L g z.1 z.2) :=
  DipoleRegularity.lift_contDiff ha (TranslationCutoff.project_continuous L (outer a) hg)
    (TranslationCutoff.project_inner hL hv)

theorem projectedY_contDiff {a L : ℝ} (ha : 0<a) (hL : L≤-1)
    {g : ℝ → ℝ} (hg : Continuous g) (hv : ∀ t≤L, g t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => Dipole.projectedLift a L g z.2 z.1) :=
  (projectedX_contDiff ha hL hg hv).comp (contDiff_snd.prodMk contDiff_fst)

theorem inverse_contDiff {a L : ℝ} (ha : 0<a) (hL : L≤-1)
    {gx gy g2 : ℝ → ℝ} (hx : Continuous gx) (hy : Continuous gy) (h2 : Continuous g2)
    (vx : ∀ t≤L, gx t=0) (vy : ∀ t≤L, gy t=0) (v2 : ∀ t≤L, g2 t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => inverse a L gx gy g2 z.1 z.2) :=
  ((projectedX_contDiff ha hL hx vx).add (projectedY_contDiff ha hL hy vy)).add
    (QuadrupoleCenter.solution_contDiff ha h2 v2)

/-- A genuine three-mode projected right inverse at every Cartesian point. -/
theorem equation {a L : ℝ} (ha : 0<a) (hL : L≤-1)
    {gx gy g2 : ℝ → ℝ} (hx : Continuous gx) (hy : Continuous gy) (h2 : Continuous g2)
    (vx : ∀ t≤L, gx t=0) (vy : ∀ t≤L, gy t=0) (v2 : ∀ t≤L, g2 t=0) (x y : ℝ) :
    lap (inverse a L gx gy g2) x y+Bubble.potential a x y*inverse a L gx gy g2 x y=
      projectedSource a L gx gy g2 x y := by
  have CX := projectedX_contDiff ha hL hx vx
  have CY := projectedY_contDiff ha hL hy vy
  have C2 := QuadrupoleCenter.solution_contDiff ha h2 v2
  have EX := Dipole.projected_equation ha hL hx vx x y
  have EY := Dipole.projected_equation ha hL hy vy y x
  have E2 := QuadrupoleCenter.equation ha L h2 x y
  have P : Bubble.potential a y x=Bubble.potential a x y := by
    simp [Bubble.potential,radiusSq,add_comm]
  have Ylap : lap (fun s t => Dipole.projectedLift a L gy t s) x y=
      lap (Dipole.projectedLift a L gy) y x := by simp only [lap,add_comm]
  unfold inverse
  rw [lap_add (cartesianC2_of_contDiff (CX.add CY)) (cartesianC2_of_contDiff C2),
    lap_add (cartesianC2_of_contDiff CX) (cartesianC2_of_contDiff CY),Ylap]
  rw [P] at EY
  unfold projectedSource source Bubble.potential at *
  linarith

theorem trace {a L x y : ℝ} (gx gy g2 : ℝ → ℝ) (hb : radiusSq x y=1) :
    inverse a L gx gy g2 x y=0 := by
  have hy : radiusSq y x=1 := by simpa [radiusSq,add_comm] using hb
  simp [inverse,Dipole.projected_trace gx hb,Dipole.projected_trace gy hy,Quadrupole.outer_zero hb]

/-- Explicit sum of the scale-independent translation and quadrupole bounds. -/
theorem uniform_bound {a L x y : ℝ} (ha : 0<a) (hL : L≤-1) (hT : 1≤outer a)
    (hb : radiusSq x y≤1) {gx gy g2 : ℝ → ℝ}
    (hx : Continuous gx) (hy : Continuous gy) (h2 : Continuous g2)
    (vx : ∀ t≤L, gx t=0) (vy : ∀ t≤L, gy t=0) (v2 : ∀ t≤L, g2 t=0) :
    |inverse a L gx gy g2 x y|≤
      3*(1+TranslationCutoff.sourceSize/TranslationCutoff.gram)*
        (TranslationGreen.size L (outer a) gx+TranslationGreen.size L (outer a) gy)+
      3*AngularGreen.mass L (outer a) g2 := by
  have hby : radiusSq y x≤1 := by simpa [radiusSq,add_comm] using hb
  have X := Dipole.projected_bound ha hL hT hb hx vx
  have Y := Dipole.projected_bound ha hL hT hby hy vy
  have Q := QuadrupoleCenter.uniform_bound ha (by linarith) hb h2 v2
  unfold inverse
  have A := abs_add_le (Dipole.projectedLift a L gx x y+Dipole.projectedLift a L gy y x)
    (Quadrupole.solution a L g2 x y)
  have B := abs_add_le (Dipole.projectedLift a L gx x y) (Dipole.projectedLift a L gy y x)
  nlinarith

/-- The three-mode classical Dirichlet certificate is constructed from source data. -/
theorem classical_solution {a L : ℝ} (ha : 0<a) (hL : L≤-1)
    {gx gy g2 : ℝ → ℝ} (hx : Continuous gx) (hy : Continuous gy) (h2 : Continuous g2)
    (vx : ∀ t≤L, gx t=0) (vy : ∀ t≤L, gy t=0) (v2 : ∀ t≤L, g2 t=0) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => inverse a L gx gy g2 z.1 z.2) ∧
    (∀ x y, lap (inverse a L gx gy g2) x y+
      Bubble.potential a x y*inverse a L gx gy g2 x y=projectedSource a L gx gy g2 x y) ∧
    (∀ x y, radiusSq x y=1 → inverse a L gx gy g2 x y=0) :=
  ⟨inverse_contDiff ha hL hx hy h2 vx vy v2,equation ha hL hx hy h2 vx vy v2,
    fun _ _ hb => trace gx gy g2 hb⟩

end PDELibNextR7.FiniteModeInverse
