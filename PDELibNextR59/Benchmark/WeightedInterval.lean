module

public import PDELib.Examples.PrincipalEigenvalue

/-!
# A spatially varying weighted Dirichlet eigenproblem

On `(0,L)` put `w(x) = (1+b*x)⁻²`.  The equation is
`-(a*(1+b*x)^2*u')' + q*w*u = μ*w*u`.  The change of variable
`y=x/(1+b*x)` gives an equivalence of the classical Dirichlet spectra.
This works for either sign of `b`, as long as the coordinate has no pole
on the closed interval. The parameter varies the diffusion and density together.

Original PDELib research extension. The constant-coefficient spectral theorem is
from the PDELib principal-eigenvalue benchmark. Calculus, trigonometry and tactics
are from the Lean and mathlib communities. Subject to the project's research-use terms.
-/

@[expose] public noncomputable section

open Set Real Filter
open scoped Topology
open PDELib.Examples.PrincipalEigenvalue

namespace PDELibNextR59.WeightedInterval

def coord (b x : ℝ) : ℝ := x / (1 + b*x)

def weight (b x : ℝ) : ℝ := 1 / (1 + b*x)^2

/-- The second unknown is flux divided by the constant reference diffusivity `a`. -/
def Mode (L b a q μ : ℝ) (u v : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u L = 0 ∧
    ∀ x ∈ Icc 0 L, HasDerivAt u (weight b x * v x) x ∧
      HasDerivAt v (((q-μ)/a) * weight b x * u x) x

def eigenvalues (L b a q : ℝ) : Set ℝ :=
  {μ | ∃ u v : ℝ → ℝ, Mode L b a q μ u v ∧ ∃ x ∈ Ioo 0 L, u x ≠ 0}

def firstValue (L b a q : ℝ) : ℝ := q + a*(π*(L⁻¹+b))^2

private theorem denom_pos {L b x : ℝ} (h : 0 < 1+b*L) (hx : x ∈ Icc 0 L) :
    0 < 1+b*x := by
  rcases le_or_gt 0 b with hb | hb
  · linarith [mul_nonneg hb hx.1]
  · linarith [mul_le_mul_of_nonpos_left hx.2 hb.le]

private theorem reciprocal {b x : ℝ} (h : 1+b*x ≠ 0) :
    1+(-b)*coord b x = (1+b*x)⁻¹ := by
  unfold coord
  field_simp [h]
  ring

private theorem cancel_coord {b x : ℝ} (h : 1+b*x ≠ 0) :
    coord (-b) (coord b x) = x := by
  change x/(1+b*x)/(1+(-b)*coord b x) = x
  rw [reciprocal h, div_inv_eq_mul, div_mul_cancel₀ _ h]

private theorem cancel_weight {b x : ℝ} (h : 1+b*x ≠ 0) :
    weight (-b) (coord b x) * weight b x = 1 := by
  unfold weight
  rw [reciprocal h]
  field_simp [h]

private theorem coord_deriv {b x : ℝ} (h : 1+b*x ≠ 0) :
    HasDerivAt (coord b) (weight b x) x := by
  have hd : HasDerivAt (fun t : ℝ => 1+b*t) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add 1
  convert (hasDerivAt_id x).div hd h using 1
  · rfl
  change 1/(1+b*x)^2 = (1*(1+b*x)-x*b)/(1+b*x)^2
  ring

private theorem coord_closed {L b x : ℝ} (h : 0 < 1+b*L) (hx : x ∈ Icc 0 L) :
    coord b x ∈ Icc 0 (coord b L) := by
  have hp := denom_pos h hx
  refine ⟨div_nonneg hx.1 hp.le,(div_le_div_iff₀ hp h).2 ?_⟩
  nlinarith [hx.2]

private theorem coord_open {L b x : ℝ} (h : 0 < 1+b*L) (hx : x ∈ Ioo 0 L) :
    coord b x ∈ Ioo 0 (coord b L) := by
  have hp := denom_pos h ⟨hx.1.le, hx.2.le⟩
  refine ⟨div_pos hx.1 hp,(div_lt_div_iff₀ hp h).2 ?_⟩
  nlinarith [hx.2]

/-- Pull a classical Dirichlet mode back to the physical variable with its actual flux. -/
theorem pullback {L b a q μ : ℝ} (h : 0 < 1+b*L) {u v : ℝ → ℝ}
    (H : DirichletMode (coord b L) a q μ u v) :
    Mode L b a q μ (u ∘ coord b) (v ∘ coord b) := by
  refine ⟨by simpa [coord] using H.1, H.2.1, ?_⟩
  intro x hx
  have hd := coord_deriv (denom_pos h hx).ne'
  obtain ⟨hu,hv⟩ := H.2.2 (coord b x) (coord_closed h hx)
  exact ⟨by simpa only [Function.comp_apply,mul_comm] using hu.comp x hd,
    by convert hv.comp x hd using 1; dsimp; ring⟩

/-- Push every classical physical mode forward. The conclusion imposes no sign
or normalization condition on its eigenfunction. -/
theorem pushforward {L b a q μ : ℝ} (h : 0 < 1+b*L) {u v : ℝ → ℝ}
    (H : Mode L b a q μ u v) :
    DirichletMode (coord b L) a q μ (u ∘ coord (-b)) (v ∘ coord (-b)) := by
  have hInv : 0 < 1+(-b)*coord b L := by rw [reciprocal h.ne']; exact inv_pos.mpr h
  refine ⟨by simpa [coord] using H.1, by simpa only [Function.comp_apply,cancel_coord h.ne'] using H.2.1, ?_⟩
  intro y hy
  have hy' : coord (-b) y ∈ Icc 0 L := by
    simpa only [cancel_coord h.ne'] using coord_closed hInv hy
  have hd := coord_deriv (denom_pos hInv hy).ne'
  have hw : weight b (coord (-b) y) * weight (-b) y = 1 := by
    simpa only [neg_neg] using cancel_weight (denom_pos hInv hy).ne'
  obtain ⟨hu,hv⟩ := H.2.2 _ hy'
  constructor
  · convert hu.comp y hd using 1
    dsimp
    linear_combination -(v (coord (-b) y))*hw
  · convert hv.comp y hd using 1
    dsimp
    linear_combination -((q-μ)/a*u (coord (-b) y))*hw

/-- The weighted spectrum in the physical open interval is precisely the ordinary
spectrum on the transformed interval. Nonzero eigenfunctions are witnessed inside. -/
theorem spectrum_iff {L b a q μ : ℝ} (h : 0 < 1+b*L) :
    μ ∈ eigenvalues L b a q ↔
      ∃ u v : ℝ → ℝ, DirichletMode (coord b L) a q μ u v ∧
        ∃ y ∈ Ioo 0 (coord b L), u y ≠ 0 := by
  have hi : 0 < 1+(-b)*coord b L := by rw [reciprocal h.ne']; exact inv_pos.mpr h
  constructor
  · rintro ⟨u,v,H,x,hx,hne⟩
    refine ⟨_,_,pushforward h H,coord b x,coord_open h hx,?_⟩
    simpa only [Function.comp_apply,cancel_coord (denom_pos h ⟨hx.1.le,hx.2.le⟩).ne'] using hne
  · rintro ⟨u,v,H,y,hy,hne⟩
    refine ⟨_,_,pullback h H,coord (-b) y,?_,?_⟩
    · simpa only [cancel_coord h.ne'] using coord_open hi hy
    · have hinv := cancel_coord (denom_pos hi ⟨hy.1.le,hy.2.le⟩).ne'
      simp only [neg_neg] at hinv
      simpa only [Function.comp_apply,hinv] using hne

private theorem principal_formula {L b : ℝ} (hL : 0 < L) (a q : ℝ) :
    principal (coord b L) a q = firstValue L b a q := by
  unfold PDELib.Examples.PrincipalEigenvalue.principal coord firstValue
  field_simp [hL.ne']

/-- Least over all classical eigenvalues of the variable-coefficient Dirichlet problem. -/
theorem isLeast_first {L b a q : ℝ} (hL : 0 < L) (h : 0 < 1+b*L) (ha : 0 < a) :
    IsLeast (eigenvalues L b a q) (firstValue L b a q) := by
  have lo : 0 < coord b L := div_pos hL h
  have H := isLeast_eigenvalue lo ha q
  rw [← principal_formula (b := b) hL]
  exact ⟨(spectrum_iff h).2 H.1, fun _ hm => H.2 ((spectrum_iff h).1 hm)⟩

/-- A positive principal eigenfunction in the original spatial variable. -/
theorem physical_ground_mode {L b a q : ℝ} (hL : 0 < L) (h : 0 < 1+b*L) (ha : 0 < a) :
    let k := π/(coord b L)
    Mode L b a q (firstValue L b a q) (fun x => sin (k*coord b x))
      (fun x => k*cos (k*coord b x)) ∧ ∀ x ∈ Ioo 0 L, 0 < sin (k*coord b x) := by
  have lo : 0 < coord b L := div_pos hL h
  obtain ⟨H,Hp⟩ := sine_mode lo ha q
  rw [← principal_formula (b := b) hL]
  exact ⟨pullback h H, fun x hx => Hp _ (coord_open h hx)⟩

/-- Simplicity in physical coordinates, with the multiplier determined by the boundary flux. -/
theorem simple_first {L b a q : ℝ} (hL : 0 < L) (h : 0 < 1+b*L) (ha : 0 < a)
    {u v : ℝ → ℝ} (H : Mode L b a q (firstValue L b a q) u v) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    u x = (v 0/(π/coord b L))*sin ((π/coord b L)*coord b x) := by
  have hf := pushforward h H
  rw [← principal_formula (b := b) hL] at hf
  have hS : 0 < coord b L := div_pos hL h
  have hs := principal_mode_simple hS ha hf _ (coord_closed h hx)
  simpa only [Function.comp_apply,cancel_coord (denom_pos h hx).ne',
    show coord (-b) 0 = 0 by simp [coord]] using hs

/-- The physical flux is exactly `a*(1+b*x)^2*u'`; its derivative gives the
variable-density Sturm–Liouville equation against the same physical mode. -/
theorem flux_law {L b a q μ : ℝ} {u v : ℝ → ℝ} (H : Mode L b a q μ u v)
    (h : 0 < 1+b*L) (ha : 0 < a) {x : ℝ} (hx : x ∈ Icc 0 L) :
    a*(1+b*x)^2*deriv u x = a*v x ∧
      HasDerivAt (fun t => a*v t) ((q-μ)*weight b x*u x) x := by
  obtain ⟨hu,hv⟩ := H.2.2 x hx
  constructor
  · rw [hu.deriv]
    unfold weight
    field_simp [(denom_pos h hx).ne']
  · convert hv.const_mul a using 1
    field_simp [ha.ne']

/-- Classical divergence-form equation for the physical function itself. -/
theorem physical_equation {L b a q μ : ℝ} {u v : ℝ → ℝ} (H : Mode L b a q μ u v)
    (h : 0 < 1+b*L) (ha : 0 < a) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    -deriv (fun y => a*(1+b*y)^2*deriv u y) x + q*weight b x*u x =
      μ*weight b x*u x := by
  have eqn : (fun y => a*(1+b*y)^2*deriv u y) =ᶠ[𝓝 x] (fun y => a*v y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (flux_law H h ha ⟨hy.1.le,hy.2.le⟩).1
  rw [eqn.deriv_eq, (flux_law H h ha ⟨hx.1.le,hx.2.le⟩).2.deriv]
  ring

/-- Joint real analyticity in physical length, distortion, reference diffusivity
and potential, at every admissible interval. -/
theorem analytic_first (z : (ℝ × ℝ) × (ℝ × ℝ)) (hL : 0 < z.1.1) :
    AnalyticAt ℝ (fun t : (ℝ × ℝ) × (ℝ × ℝ) =>
      firstValue t.1.1 t.1.2 t.2.1 t.2.2) z := by
  have hl : AnalyticAt ℝ (fun t : (ℝ × ℝ) × (ℝ × ℝ) => t.1.1) z :=
    analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℝ (fun t : (ℝ × ℝ) × (ℝ × ℝ) => t.1.2) z :=
    analyticAt_snd.comp analyticAt_fst
  have ha : AnalyticAt ℝ (fun t : (ℝ × ℝ) × (ℝ × ℝ) => t.2.1) z :=
    analyticAt_fst.comp analyticAt_snd
  have hq : AnalyticAt ℝ (fun t : (ℝ × ℝ) × (ℝ × ℝ) => t.2.2) z :=
    analyticAt_snd.comp analyticAt_snd
  exact hq.add (ha.mul ((analyticAt_const.mul ((hl.inv hL.ne').add hb)).pow 2))

/-- Exact coefficient sensitivity, including its quadratic remainder. -/
theorem distortion_increment (L b a q t : ℝ) :
    firstValue L (b+t) a q - firstValue L b a q =
      2*a*π^2*(L⁻¹+b)*t + a*π^2*t^2 := by
  unfold firstValue
  ring

end PDELibNextR59.WeightedInterval
