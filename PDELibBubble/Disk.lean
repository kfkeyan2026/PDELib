import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! PDELib, private research. The classical radial Gelfand profile in the unit disk.
The two Cartesian derivatives are evaluated also at the centre. -/
noncomputable section
open Real Filter Topology
namespace PDELibBubble.Disk

def radiusSq (x y : ℝ) := x^2 + y^2
def whole (a x y : ℝ) := Real.log (8*a) - 2*Real.log (a+radiusSq x y)
def profile (a x y : ℝ) := 2*Real.log (1+a) - 2*Real.log (a+radiusSq x y)
def load (a : ℝ) := 8*a/(1+a)^2
def lap (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  deriv (fun t => deriv (fun s => f s y) t) x +
  deriv (fun t => deriv (fun s => f x s) t) y

theorem projection (a x y : ℝ) : profile a x y = whole a x y - whole a 1 0 := by
  simp [profile, whole, radiusSq]; ring_nf

theorem boundary {a x y : ℝ} (h : radiusSq x y = 1) : profile a x y = 0 := by
  simp [profile,h,add_comm]

private theorem d1 {a : ℝ} (ha : 0<a) (x y : ℝ) :
    HasDerivAt (fun t => profile a t y) (-4*x/(a+radiusSq x y)) x := by
  have h := (hasDerivAt_const x a).add (((hasDerivAt_id x).pow 2).add_const (y^2))
  have hp : 0<a+radiusSq x y := by unfold radiusSq; positivity
  change HasDerivAt ((fun _ : ℝ => 2*Real.log (1+a)) - (fun t : ℝ => 2*Real.log (a+(t^2+y^2)))) _ x
  convert (hasDerivAt_const x (2*Real.log (1+a))).sub ((h.log hp.ne').const_mul 2) using 1
  · rfl
  · simp [radiusSq,id]; ring

private theorem d2 {a : ℝ} (ha : 0<a) (x y : ℝ) :
    deriv (fun t => deriv (fun s => profile a s y) t) x =
      (-4*(a+radiusSq x y)+8*x^2)/(a+radiusSq x y)^2 := by
  simp_rw [(d1 ha _ _).deriv]
  have h := (hasDerivAt_const x a).add (((hasDerivAt_id x).pow 2).add_const (y^2))
  have hp : 0<a+radiusSq x y := by unfold radiusSq; positivity
  have hd : HasDerivAt (fun t : ℝ => -4*t/(a+radiusSq t y)) _ x :=
    (((hasDerivAt_id x).const_mul (-4)).div h hp.ne')
  rw [hd.deriv]; simp [radiusSq,id]; ring

theorem density {a : ℝ} (ha : 0<a) (x y : ℝ) :
    Real.exp (profile a x y) = (1+a)^2 / (a+radiusSq x y)^2 := by
  have hp : 0<a+radiusSq x y := by unfold radiusSq; positivity
  simp [profile,Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hp,Real.exp_log (show 0<1+a by linarith),pow_two]

theorem classical_equation {a : ℝ} (ha : 0<a) (x y : ℝ) :
    -lap (profile a) x y = load a * Real.exp (profile a x y) := by
  have symm (s t : ℝ) : profile a s t = profile a t s := by simp [profile,radiusSq,add_comm]
  unfold lap
  simp_rw [show (fun s => profile a x s)=(fun s => profile a s x) from funext (symm x)]
  rw [d2 ha, d2 ha,density ha]
  have hp : a+(x^2+y^2) ≠ 0 := by positivity
  have h1 : 1+a ≠ 0 := by positivity
  unfold load radiusSq
  rw [show y^2+x^2=x^2+y^2 by ring]
  field_simp
  ring

def branchScale (l : ℝ) := l / (4-l + Real.sqrt (16-8*l))

theorem scale_spec {l : ℝ} (hl : 0<l) (h2 : l<2) :
    0<branchScale l ∧ branchScale l<1 ∧ load (branchScale l)=l := by
  have hs := Real.sq_sqrt (show 0≤16-8*l by linarith)
  have hn := Real.sqrt_nonneg (16-8*l)
  have hd : 0<4-l+Real.sqrt (16-8*l) := by linarith
  unfold branchScale load
  refine ⟨div_pos hl hd, (div_lt_one hd).2 (by linarith), ?_⟩
  have hplus : 4-l+Real.sqrt (16-8*l)+l ≠ 0 := by linarith
  field_simp
  nlinarith [hs, mul_self_nonneg l]

theorem solution {l : ℝ} (hl : 0<l) (h2 : l<2) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, load a = l ∧
      (∀ x y, radiusSq x y < 1 → -lap (profile a) x y = l * Real.exp (profile a x y)) ∧
      (∀ x y, radiusSq x y = 1 → profile a x y = 0) := by
  obtain ⟨hp,hlt,eqn⟩ := scale_spec hl h2
  exact ⟨_, ⟨hp,hlt⟩,eqn,fun x y _ => (classical_equation hp x y).trans (by rw [eqn]),fun _ _ h => boundary h⟩

end PDELibBubble.Disk
