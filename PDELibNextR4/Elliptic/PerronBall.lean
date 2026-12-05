module
public import PDELibNextR4.Elliptic.PerronPoissonLimit
public import PDELibNextR2.Elliptic.ConformalDirichlet

/-! # Poisson extension and convergence on arbitrary planar balls
Affine disk coordinates transfer the explicitly constructed unit-disk Poisson
solution, and the bounded pointwise limit theorem, to each physical test ball. -/
@[expose] public noncomputable section
open Set Metric Complex InnerProductSpace Filter
open scoped Topology
namespace PDELib.Elliptic.DomainPerron
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

private def fromUnit (c : ℂ) (r : ℝ) (z : ℂ) := c + (r:ℂ)*z
private def toUnit (c : ℂ) (r : ℝ) (z : ℂ) := (z-c)/(r:ℂ)

private theorem from_to {c : ℂ} {r : ℝ} (hr : 0 < r) (z : ℂ) :
    fromUnit c r (toUnit c r z) = z := by
  unfold fromUnit toUnit
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hn]
  ring
private theorem norm_from (c : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ‖fromUnit c r x-c‖ = r*‖x‖ := by
  simp [fromUnit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
private theorem norm_to (c : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ‖toUnit c r x‖ = ‖x-c‖ / r := by
  simp [toUnit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
private theorem ani_from (c : ℂ) (r : ℝ) (x : ℂ) : AnalyticAt ℂ (fromUnit c r) x :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)
private theorem ani_to (c : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) : AnalyticAt ℂ (toUnit c r) x :=
  (analyticAt_id.sub analyticAt_const).div analyticAt_const (by exact_mod_cast hr.ne')
private theorem from_mem {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ D) :
    fromUnit c r x ∈ ball c r := by
  rw [mem_ball_iff_norm,norm_from _ hr]
  simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
private theorem from_closed {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ K) :
    fromUnit c r x ∈ closedBall c r := by
  rw [mem_closedBall_iff_norm,norm_from _ hr]
  simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hr.le
private theorem from_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ S) :
    fromUnit c r x ∈ sphere c r := by
  have h : ‖x‖ = 1 := by simpa using mem_sphere.mp hx
  simp [norm_from _ hr,h]
private theorem to_mem {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ ball c r) :
    toUnit c r x ∈ D := by
  rw [mem_ball_zero_iff,norm_to _ hr,div_lt_one hr]
  exact mem_ball_iff_norm.mp hx
private theorem to_closed {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ closedBall c r) :
    toUnit c r x ∈ K := by
  rw [mem_closedBall_zero_iff,norm_to _ hr,div_le_one hr]
  exact mem_closedBall_iff_norm.mp hx
private theorem to_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ sphere c r) :
    toUnit c r x ∈ S := by
  have h : ‖x-c‖ = r := by simpa only [dist_eq_norm] using mem_sphere.mp hx
  simp [norm_to _ hr,h,hr.ne']

/-- The Poisson solution on a positive-radius disk with arbitrary center and
continuous boundary data. -/
theorem exists_harmonic_ball (c : ℂ) {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere c r)) :
    ∃ H : ℂ → ℝ, HarmonicContOnCl H (ball c r) ∧ EqOn H g (sphere c r) := by
  let v := DiskDirichlet.solution (g ∘ fromUnit c r)
  have hf : ContinuousOn (g ∘ fromUnit c r) S :=
    hg.comp (fun z _ => (ani_from c r z).continuousAt.continuousWithinAt) (fun _ hz => from_sphere hr hz)
  have h : HarmonicContOnCl v D := DiskDirichlet.classical_solution hf
  refine ⟨v ∘ toUnit c r,⟨fun z hz => ConformalDirichlet.harmonic_comp
    (h.1 _ (to_mem hr hz)) (ani_to c hr z),?_⟩,?_⟩
  · rw [closure_ball _ hr.ne']
    exact h.continuousOn_ball.comp (fun z _ => (ani_to c hr z).continuousAt.continuousWithinAt)
      (fun _ hz => to_closed hr hz)
  · intro z hz
    exact (DiskDirichlet.solution_boundary _ (to_sphere hr hz)).trans (congrArg g (from_to hr z))

/-- A bounded pointwise limit of harmonic functions continuous up to the ball
is harmonic inside, including when the limiting boundary trace is discontinuous. -/
theorem harmonic_ball_of_bounded_pointwise_limit {c : ℂ} {r : ℝ} (hr : 0 < r)
    {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ} (hu : ∀ n, HarmonicContOnCl (u n) (ball c r))
    {M : ℝ} (hb : ∀ n z, z ∈ sphere c r → ‖u n z‖ ≤ M)
    (ht : ∀ z ∈ closedBall c r, Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    HarmonicOnNhd f (ball c r) := by
  have hU (n : ℕ) : HarmonicContOnCl (u n ∘ fromUnit c r) D := by
    refine ⟨fun z hz => ConformalDirichlet.harmonic_comp ((hu n).1 _ (from_mem hr hz)) (ani_from _ _ _),?_⟩
    rw [closure_ball _ one_ne_zero]
    exact (hu n).continuousOn_ball.comp (fun z _ => (ani_from c r z).continuousAt.continuousWithinAt)
      (fun _ hz => from_closed hr hz)
  have h := harmonic_disk_of_bounded_pointwise_limit (f := f ∘ fromUnit c r) hU
    (fun n z hz => hb n _ (from_sphere hr hz)) (fun z hz => ht _ (from_closed hr hz))
  have he : (f ∘ fromUnit c r) ∘ toUnit c r = f := by
    funext z
    exact congrArg f (from_to hr z)
  intro z hz
  exact he ▸ ConformalDirichlet.harmonic_comp (h _ (to_mem hr hz)) (ani_to c hr z)

end PDELib.Elliptic.DomainPerron
