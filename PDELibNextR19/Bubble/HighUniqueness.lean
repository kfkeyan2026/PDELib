import PDELibNextR19.Bubble.HighUniquenessBasis
import PDELibNextR10.Bubble.HighHalfLine

/-!
# Bounded classical uniqueness for actual high angular Jacobi channels

Original private PDELib R19 proofs by OpenAI Codex, 2026, reusing the explicitly
proved fundamental solutions of PDELib R6 and the actual improper inverse of
PDELib R10. Their original authorship and mathlib acknowledgments are retained.
Constancy of the fundamental coefficients is derived from the equation.
Boundedness alone removes the inward growing solution; no endpoint slope,
Wronskian limit, or representation is an assumption. These are classical modal
ODE results, not an unproved uniqueness assertion for arbitrary weak PDE data.
Private research use; no external publication.
-/

noncomputable section
open Real Set Filter Topology
namespace PDELibNextR19.HighUniqueness
open PDELibBubble.Jacobi (p z abs_z)
open PDELibNextR6.AngularGreen (q dq W q_deriv dq_deriv q_positive wronskian)
open PDELibNextR19.ODEBasis

/-- The logarithmic bubble coordinate has its actual inward limit. -/
theorem z_inward_limit : Tendsto z atBot (𝓝 (-1)) := by
  have H : Tendsto (fun t : ℝ => Real.exp (2*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)
  change Tendsto (fun t => (Real.exp (2*t)-1)/(Real.exp (2*t)+1)) atBot (𝓝 (-1))
  convert (H.sub_const 1).div (H.add_const 1) (by norm_num : (0:ℝ)+1≠0) using 1
  norm_num

/-- Exponential weighting kills any bounded half-line function. No slope bound. -/
theorem exp_mul_bounded_limit {a T M : ℝ} (ha : 0<a) {u : ℝ → ℝ}
    (hb : ∀ t≤T, |u t|≤M) :
    Tendsto (fun t => Real.exp (a*t)*u t) atBot (𝓝 0) := by
  have H : Tendsto (fun t : ℝ => Real.exp (a*t)*M) atBot (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_pos ha).mpr tendsto_id)).mul_const M
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_le_atBot T] with t ht
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
    mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos (a*t)).le

/-- Exact inward asymptotics of the growing fundamental solution. -/
theorem weighted_growing_limit (n : ℝ) :
    Tendsto (fun t => Real.exp (n*t)*q (-n) t) atBot (𝓝 (1-n)) := by
  have E (t : ℝ) : Real.exp (n*t)*q (-n) t = -n-z t := by
    dsimp [q]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  simp_rw [E]
  have H := (tendsto_const_nhds.sub z_inward_limit :
    Tendsto (fun t => -n-z t) atBot (𝓝 (-n- -1)))
  convert H using 1
  congr 1
  ring

/-- The regular solution becomes even smaller under the same exponential weight. -/
theorem weighted_regular_limit {n : ℝ} (hn : 0<n) :
    Tendsto (fun t => Real.exp (n*t)*q n t) atBot (𝓝 0) := by
  have H := exp_mul_bounded_limit (a := 2*n) (T := 0) (M := n+1)
    (by positivity) (u := fun t => n-z t) (by
      intro t _
      calc
        |n-z t| ≤ |n|+|z t| := abs_sub _ _
        _ ≤ n+1 := by rw [abs_of_pos hn]; exact add_le_add_right (abs_z t) _)
  convert H using 1
  ext t
  dsimp [q]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Both fundamental coefficients are computed at the outer endpoint and are
derived from the equation, with no representation hypothesis. -/
theorem homogeneous_identity {n T : ℝ} {u v : ℝ → ℝ}
    (hu : ∀ t≤T, HasDerivAt u (v t) t)
    (hv : ∀ t≤T, HasDerivAt v ((n^2-2*p t)*u t) t)
    {t : ℝ} (ht : t≤T) :
    W n*u t = (u T*dq (-n) T-v T*q (-n) T)*q n t +
      (q n T*v T-dq n T*u T)*q (-n) t := by
  have Hneg (s : ℝ) : HasDerivAt (dq (-n)) ((n^2-2*p s)*q (-n) s) s := by
    convert dq_deriv (-n) s using 1
    ring
  have A := mixed_wronskian_const hu hv (fun s _ => q_deriv (-n) s)
    (fun s _ => Hneg s) ht
  have B := mixed_wronskian_const (fun s _ => q_deriv n s)
    (fun s _ => dq_deriv n s) hu hv ht
  rw [← A, ← B]
  dsimp [W]
  linear_combination -u t*wronskian n t

/-- Every bounded classical homogeneous high-mode solution is the regular
fundamental solution fixed by its actual outer trace. -/
theorem bounded_homogeneous_regular {n T M : ℝ} (hn : 1<n) {u v : ℝ → ℝ}
    (hu : ∀ t≤T, HasDerivAt u (v t) t)
    (hv : ∀ t≤T, HasDerivAt v ((n^2-2*p t)*u t) t)
    (hb : ∀ t≤T, |u t|≤M) {t : ℝ} (ht : t≤T) :
    u t = (u T/q n T)*q n t := by
  let A := u T*dq (-n) T-v T*q (-n) T
  let B := q n T*v T-dq n T*u T
  have HI (s : ℝ) (hs : s≤T) : W n*u s=A*q n s+B*q (-n) s :=
    homogeneous_identity hu hv hs
  have H0 : Tendsto (fun s => W n*(Real.exp (n*s)*u s)) atBot (𝓝 0) := by
    simpa only [mul_zero] using
      (exp_mul_bounded_limit (a := n) (by linarith) hb).const_mul (W n)
  have Heq : (fun s => W n*(Real.exp (n*s)*u s)) =ᶠ[atBot]
      (fun s => A*(Real.exp (n*s)*q n s)+B*(Real.exp (n*s)*q (-n) s)) := by
    filter_upwards [eventually_le_atBot T] with s hs
    linear_combination Real.exp (n*s)*HI s hs
  have H1 : Tendsto
      (fun s => A*(Real.exp (n*s)*q n s)+B*(Real.exp (n*s)*q (-n) s))
      atBot (𝓝 (B*(1-n))) := by
    simpa only [mul_zero, zero_add] using
      ((weighted_regular_limit (by linarith : 0<n)).const_mul A).add
        ((weighted_growing_limit n).const_mul B)
  have HB : B*(1-n)=0 := tendsto_nhds_unique H1 (H0.congr' Heq)
  have hB : B=0 := (mul_eq_zero.mp HB).resolve_right (by linarith)
  have hW : W n≠0 := by
    dsimp [W]
    have : 0<n^2-1 := by nlinarith
    positivity
  have heq (s : ℝ) (hs : s≤T) : u s=(A/W n)*q n s := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hW).mpr
    have HH := HI s hs
    rw [hB, zero_mul, add_zero] at HH
    nlinarith [HH]
  have hq : q n T≠0 := (q_positive hn T).ne'
  have hA : A/W n=u T/q n T := by
    apply (eq_div_iff hq).mpr
    exact (heq T le_rfl).symm
  rw [heq t ht, hA]

/-- Boundedness and the Dirichlet trace alone force a homogeneous high mode to
vanish; no inward derivative or Wronskian condition is present. -/
theorem bounded_homogeneous_zero {n T M : ℝ} (hn : 1<n) {u v : ℝ → ℝ}
    (hu : ∀ t≤T, HasDerivAt u (v t) t)
    (hv : ∀ t≤T, HasDerivAt v ((n^2-2*p t)*u t) t)
    (hb : ∀ t≤T, |u t|≤M) (hT : u T=0) {t : ℝ} (ht : t≤T) : u t=0 := by
  rw [bounded_homogeneous_regular hn hu hv hb ht, hT, zero_div, zero_mul]

/-- Two bounded classical solutions of the same actual forced high-mode ODE
with the same terminal value coincide. Both slopes are unrestricted in size. -/
theorem bounded_source_unique {n T Mu Mw : ℝ} (hn : 1<n)
    {u du w dw g : ℝ → ℝ}
    (hu : ∀ t≤T, HasDerivAt u (du t) t)
    (hdu : ∀ t≤T, HasDerivAt du ((n^2-2*p t)*u t+g t) t)
    (hw : ∀ t≤T, HasDerivAt w (dw t) t)
    (hdw : ∀ t≤T, HasDerivAt dw ((n^2-2*p t)*w t+g t) t)
    (hbu : ∀ t≤T, |u t|≤Mu) (hbw : ∀ t≤T, |w t|≤Mw)
    (hT : u T=w T) {t : ℝ} (ht : t≤T) : u t=w t := by
  have D (s : ℝ) (hs : s≤T) :
      HasDerivAt (fun x => u x-w x) (du s-dw s) s :=
    (hu s hs).sub (hw s hs)
  have DD (s : ℝ) (hs : s≤T) : HasDerivAt (fun x => du x-dw x)
      ((n^2-2*p s)*(u s-w s)) s := by
    convert (hdu s hs).sub (hdw s hs) using 1
    ring
  have hb (s : ℝ) (hs : s≤T) : |u s-w s|≤Mu+Mw :=
    (abs_sub _ _).trans (add_le_add (hbu s hs) (hbw s hs))
  exact sub_eq_zero.mp
    (bounded_homogeneous_zero hn D DD hb (sub_eq_zero.mpr hT) ht)

/-- Characterization of the actual R10 improper inverse by the equation,
boundedness, and the outer zero trace. No prescribed inward moments. -/
theorem actual_inverse_unique {n T Mu Mg : ℝ} (hn : 2≤n) (hMg : 0≤Mg)
    {u du g : ℝ → ℝ} (hg : Continuous g) (hbg : ∀ t≤T, |g t|≤Mg)
    (hu : ∀ t≤T, HasDerivAt u (du t) t)
    (hdu : ∀ t≤T, HasDerivAt du ((n^2-2*p t)*u t+g t) t)
    (hbu : ∀ t≤T, |u t|≤Mu) (hT : u T=0)
    {t : ℝ} (ht : t≤T) : u t=PDELibNextR10.HighHalfLine.inverse T n g t := by
  have hn1 : 1<n := by linarith
  apply bounded_source_unique hn1 hu hdu
    (fun s _ => PDELibNextR10.HighHalfLine.inverse_deriv T n s hg)
    (fun s _ => PDELibNextR10.HighHalfLine.inverse_second_deriv hn1 T s hg)
    hbu (fun s hs => PDELibNextR10.HighHalfLine.inverse_bound hn hs hMg hg hbg)
    ?_ ht
  rw [hT, PDELibNextR10.HighHalfLine.trace hn1 T g]

end PDELibNextR19.HighUniqueness
