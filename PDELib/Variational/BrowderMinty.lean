module

public import PDELib.External.DifferentialGeometry.Topology.FixedPoint.Brouwer
public import PDELib.Analysis.WeakCompactness
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic

/-! # Browder–Minty surjectivity on real Hilbert spaces

Finite-dimensional compression and Brouwer give the Galerkin solutions. Weak
compactness and the finite intersection property give a simultaneous solution
of the Minty inequalities. Testing along rays identifies the original operator. 
用有限维 Galerkin 逼近与弱紧性证明实 Hilbert 空间上单调算子的满射性。
-/

@[expose] public noncomputable section
open Metric Set Filter InnerProductSpace
open scoped Topology InnerProductSpace

namespace PDELib.Variational.BrowderMinty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous outward-pointing field has a zero in the closed ball. -/
theorem exists_zero_closedBall [FiniteDimensional ℝ H] (A : H → H) {R : ℝ} (hR : 0 < R)
    (hA : Continuous A) (hb : ∀ x, ‖x‖ = R → 0 ≤ inner ℝ (A x) x) :
    ∃ x : H, ‖x‖ ≤ R ∧ A x = 0 := by
  classical
  by_contra! hn
  let B := closedBall (0 : H) 1
  let xR (x : B) := R • (x : H)
  have hnorm (x : B) : ‖xR x‖ ≤ R := by
    have hx : ‖(x : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    simpa [xR, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using
      mul_le_mul_of_nonneg_left hx hR.le
  have ha (x : B) : 0 < ‖A (xR x)‖ := norm_pos_iff.mpr (hn _ (hnorm x))
  let F (x : B) : H := -(‖A (xR x)‖)⁻¹ • A (xR x)
  have hF (x : B) : ‖F x‖ = 1 := by
    simp [F, norm_smul, (ha x).ne']
  let G (x : B) : B := ⟨F x, by simp [B, mem_closedBall, hF x]⟩
  have hxc : Continuous xR := continuous_const.smul continuous_subtype_val
  have hGc : Continuous G := Continuous.subtype_mk
    (((hA.comp hxc).norm.inv₀ (fun x => (ha x).ne')).neg.smul (hA.comp hxc)) _
  obtain ⟨x, hx⟩ := PDELib.External.DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous
    G hGc
  have he : F x = (x : H) := congrArg Subtype.val hx
  have hs : ‖xR x‖ = R := by simp [xR, ← he, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hF x]
  have hout := hb (xR x) hs
  have hx' : inner ℝ (A (xR x)) (x : H) < 0 := by
    rw [← he]
    change inner ℝ (A (xR x)) (-(‖A (xR x)‖)⁻¹ • A (xR x)) < 0
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr (ha x))) (sq_pos_of_pos (ha x))
  change 0 ≤ inner ℝ (A (xR x)) (R • (x : H)) at hout
  rw [real_inner_smul_right] at hout
  exact (mul_neg_of_pos_of_neg hR hx').not_ge hout

/-- Scalar continuity is norm-to-weak continuity (demicontinuity). It suffices
to prove continuity of every finite-dimensional compression. -/
private theorem continuous_compression (A : H → H) (hA : ∀ y : H, Continuous (fun x => inner ℝ (A x) y))
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    Continuous (fun x : V => V.orthogonalProjectionOnto (A x)) := by
  let b := stdOrthonormalBasis ℝ V
  have hc (i) : Continuous (fun x : V => inner ℝ (b i) (V.orthogonalProjectionOnto (A x))) := by
    apply ((hA (b i)).comp continuous_subtype_val).congr
    intro x
    simp only [Function.comp_apply, V.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact real_inner_comm _ _
  exact (continuous_finsetSum Finset.univ (fun i _ => (hc i).smul (continuous_const (y := b i)))).congr
    (fun x => b.sum_repr' _)

/-- A finite-dimensional Galerkin space contains an exact zero of the
compressed residual with the same radius as the original coercivity bound. -/
theorem galerkin (A : H → H) (hA : ∀ y : H, Continuous (fun x => inner ℝ (A x) y))
    {R : ℝ} (hR : 0 < R) (hb : ∀ x, ‖x‖ = R → 0 ≤ inner ℝ (A x) x)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    ∃ u : V, ‖u‖ ≤ R ∧ ∀ y : V, inner ℝ (A u) (y : H) = 0 := by
  obtain ⟨u, hu, he⟩ := exists_zero_closedBall (fun x : V => V.orthogonalProjectionOnto (A x)) hR
    (continuous_compression A hA V) (fun v hv => by
      rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]; exact hb v hv)
  refine ⟨u, hu, fun y => ?_⟩
  rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_right y, he, inner_zero_left]

/-- A ball satisfying the outward-pointing condition contains a zero of a
monotone demicontinuous field on a real Hilbert space. Finite-dimensional
Galerkin solutions give all finite intersections of the weakly closed Minty
half-spaces. -/
private theorem zero_of_finite_tests [CompleteSpace H] (A : H → H)
    (hhemi : ∀ x v : H, Tendsto (fun t : ℝ => inner ℝ (A (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (A x) v)))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    {R : ℝ} (hgal : ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V],
      ∃ u : V, ‖u‖ ≤ R ∧ ∀ y : V, inner ℝ (A u) (y : H) = 0) :
    ∃ x : H, ‖x‖ ≤ R ∧ A x = 0 := by
  classical
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' closedBall 0 R
  let T (y : H) : Set (WeakDual ℝ H) := {z | z (A y) ≤ inner ℝ (A y) y}
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 R
  have hclosed (y : H) : IsClosed (T y) := isClosed_le (WeakDual.eval_continuous (A y)) continuous_const
  have hfin (s : Finset H) : (K ∩ ⋂ y ∈ s, T y).Nonempty := by
    let V := Submodule.span ℝ (s : Set H)
    obtain ⟨u, hu, he⟩ := hgal V
    refine ⟨StrongDual.toWeakDual (toDual ℝ H (u : H)), ?_, ?_⟩
    · change toDual ℝ H (u : H) ∈ closedBall 0 R
      simpa using hu
    simp only [mem_iInter]
    intro y hy
    let v : V := ⟨y, Submodule.subset_span hy⟩
    have h := hmono (u : H) y
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at h
    have h1 := he u
    have h2 := he v
    change inner ℝ (A u) y = 0 at h2
    change (toDual ℝ H (u : H)) (A y) ≤ inner ℝ (A y) y
    rw [toDual_apply_apply, real_inner_comm (A y) (u : H)]
    linarith
  obtain ⟨z, hz, ht⟩ := hK.inter_iInter_nonempty T hclosed hfin
  let u := (toDual ℝ H).symm (WeakDual.toStrongDual z)
  have hnorm : ‖u‖ ≤ R := by
    change WeakDual.toStrongDual z ∈ closedBall 0 R at hz
    simpa [u] using hz
  have hm (y : H) : 0 ≤ inner ℝ (A y) (y - u) := by
    have h := mem_iInter.mp ht y
    change z (A y) ≤ inner ℝ (A y) y at h
    rw [inner_sub_right, sub_nonneg, real_inner_comm u (A y)]
    change (toDual ℝ H u) (A y) ≤ _
    simpa [u] using h
  refine ⟨u, hnorm, ?_⟩
  have hdir (v : H) : 0 ≤ inner ℝ (A u) v := by
    let φ (t : ℝ) := inner ℝ (A (u + t • v)) v
    have lim : Tendsto φ (𝓝[>] 0) (𝓝 (inner ℝ (A u) v)) := hhemi u v
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hm (u + t • v)
    rw [add_sub_cancel_left, real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right h ht
  have h := hdir (-(A u))
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (A u)]

/-- A bounded-radius zero under demicontinuity and outwardness. -/
theorem exists_zero [CompleteSpace H] (A : H → H)
    (hA : ∀ y : H, Continuous (fun x => inner ℝ (A x) y))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    {R : ℝ} (hR : 0 < R) (hb : ∀ x, ‖x‖ = R → 0 ≤ inner ℝ (A x) x) :
    ∃ x : H, ‖x‖ ≤ R ∧ A x = 0 := by
  apply zero_of_finite_tests A _ hmono (fun V _ => galerkin A hA hR hb V)
  intro x v
  have hφ : Continuous (fun t : ℝ => inner ℝ (A (x+t•v)) v) :=
    (hA v).comp (continuous_const.add (continuous_id.smul continuous_const))
  simpa using (hφ.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- Browder–Minty for monotone demicontinuous coercive operators. Coercivity
means that the radial pairing divided by the norm eventually exceeds any
prescribed constant. The Hilbert space need not be separable. -/
theorem surjective [CompleteSpace H] (A : H → H)
    (hA : ∀ y : H, Continuous (fun x => inner ℝ (A x) y))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, ∀ x : H, r ≤ ‖x‖ → M * ‖x‖ ≤ inner ℝ (A x) x) :
    Function.Surjective A := by
  intro f
  obtain ⟨r, hr⟩ := hcoerc ‖f‖
  let R := max 1 r
  obtain ⟨x, _, he⟩ := exists_zero (fun y => A y - f)
    (fun v => (hA v).sub continuous_const |> fun h => h.congr (fun y => (inner_sub_left ..).symm))
    (fun x y => by simpa only [sub_sub_sub_cancel_right] using hmono x y)
    (show 0 < R from zero_lt_one.trans_le (le_max_left _ _))
    (fun y hy => by
      rw [inner_sub_left, sub_nonneg]
      exact (real_inner_le_norm f y).trans (hr y (hy ▸ le_max_right _ _)))
  exact ⟨x, sub_eq_zero.mp he⟩

/-- Upper semicontinuity of one scalar pairing. Monotonicity compares a nearby
point with one fixed point on a short ray; a local norm bound controls the
error transverse to that ray. -/
private theorem eventually_inner_lt (A : H → H)
    (hhemi : ∀ x v : H, Tendsto (fun t : ℝ => inner ℝ (A (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (A x) v)))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (hbound : ∀ x : H, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖A y‖ ≤ M)
    (x v : H) {b : ℝ} (hb : inner ℝ (A x) v < b) :
    ∀ᶠ z in 𝓝 x, inner ℝ (A z) v < b := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hpos.and
    ((hhemi x v).eventually (Iio_mem_nhds hb))).exists
  have htpos : 0 < t := ht
  let y := x + t • v
  have hy : inner ℝ (A y) v < b := ht'
  obtain ⟨M, hM⟩ := hbound x
  let e := t * (b - inner ℝ (A y) v)
  have he : 0 < e := mul_pos htpos (sub_pos.mpr hy)
  have herr : ∀ᶠ z in 𝓝 x, (M + ‖A y‖) * ‖z - x‖ < e := by
    have hc : Continuous (fun z : H => (M + ‖A y‖) * ‖z - x‖) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm)
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using he :
      (M + ‖A y‖) * ‖x - x‖ < e))
  filter_upwards [hM, herr] with z hMz hz
  have h := hmono z y
  have hdiff : z - y = (z - x) - t • v := by dsimp [y]; abel
  rw [hdiff, inner_sub_right, real_inner_smul_right, inner_sub_left _ _ _] at h
  have hh : inner ℝ (A z - A y) (z - x) ≤ (M + ‖A y‖) * ‖z-x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le ..).trans (add_le_add_left hMz _)) (norm_nonneg _))
  dsimp [e] at hz
  simp only [inner_sub_left, mul_sub] at h hh hz
  exact (mul_lt_mul_iff_right₀ htpos).mp (by linarith)

/-- A monotone, locally bounded field that is hemicontinuous along each ray is
demicontinuous. Only the pairing with the ray direction is required in the
hemicontinuity hypothesis. -/
theorem demicontinuous_of_hemicontinuous (A : H → H)
    (hhemi : ∀ x v : H, Tendsto (fun t : ℝ => inner ℝ (A (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (A x) v)))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (hbound : ∀ x : H, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖A y‖ ≤ M) :
    ∀ v : H, Continuous (fun x => inner ℝ (A x) v) := by
  intro v
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_, fun b hb => eventually_inner_lt A hhemi hmono hbound x v hb⟩
  have h : inner ℝ (A x) (-v) < -a := by simpa using ha
  simpa only [inner_neg_right, neg_lt_neg_iff] using eventually_inner_lt A hhemi hmono hbound x (-v) h

/-- Hemicontinuous Browder–Minty on a real Hilbert space with an operator
bounded locally in norm. In particular, boundedness on bounded sets suffices. -/
theorem surjective_of_hemicontinuous [CompleteSpace H] (A : H → H)
    (hhemi : ∀ x v : H, Tendsto (fun t : ℝ => inner ℝ (A (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (A x) v)))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (hbound : ∀ x : H, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖A y‖ ≤ M)
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, ∀ x : H, r ≤ ‖x‖ → M * ‖x‖ ≤ inner ℝ (A x) x) :
    Function.Surjective A :=
  surjective A (demicontinuous_of_hemicontinuous A hhemi hmono hbound) hmono hcoerc

/-- A monotone field on all of a finite-dimensional real Hilbert space is
locally bounded. If the norms blew up near `x`, their normalized directions would
have a unit cluster point `v`. Monotonicity tested at `x+v` rules this out. -/
theorem locally_bounded_finite [FiniteDimensional ℝ H] (A : H → H)
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y)) (x : H) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖A y‖ ≤ M := by
  by_contra! hn
  have hchoose (n : ℕ) : ∃ z : H, dist z x < 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < ‖A z‖ := by
    have hnear : ∀ᶠ z in 𝓝 x, dist z x < 1 / ((n : ℝ) + 1) := ball_mem_nhds x (by positivity)
    exact ((hn (n : ℝ)).and_eventually hnear).exists.imp (fun _ hz => hz.symm)
  choose z hz hAz using hchoose
  have hzx : Tendsto z atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hz n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hdiv : Tendsto (fun n => ‖A (z n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hAz n).le) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n => ‖A (z n)‖⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hdiv
  let W (n : ℕ) := ‖A (z n)‖⁻¹ • A (z n)
  have hunit (n : ℕ) : ‖W n‖ = 1 := by
    have hp := (Nat.cast_nonneg n).trans_lt (hAz n)
    simp [W, norm_smul, hp.ne']
  obtain ⟨v, hv, k, hk, hkv⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq
    (fun n => show W n ∈ sphere 0 1 by simp [hunit])
  let y := x + v
  have hlim : Tendsto (fun n => inner ℝ (W (k n) - ‖A (z (k n))‖⁻¹ • A y) (z (k n) - y))
      atTop (𝓝 (inner ℝ (v - (0:ℝ) • A y) (x-y))) := (hkv.sub ((hinv.comp hk.tendsto_atTop).smul_const (A y))).inner
    ((hzx.comp hk.tendsto_atTop).sub_const y)
  have hnon : 0 ≤ inner ℝ (v - (0:ℝ) • A y) (x-y) := by
    apply ge_of_tendsto hlim (Eventually.of_forall (fun n => ?_))
    change 0 ≤ inner ℝ (‖A (z (k n))‖⁻¹ • A (z (k n)) - ‖A (z (k n))‖⁻¹ • A y) (z (k n)-y)
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hmono _ _)
  have hu : ‖v‖ = 1 := by simpa using mem_sphere.mp hv
  norm_num [y, real_inner_self_eq_norm_sq, hu] at hnon

/-- The finite-dimensional compressions of a merely hemicontinuous monotone
field are continuous. The boundedness used here is proved from monotonicity
on each finite-dimensional space. -/
private theorem continuous_compression_of_hemicontinuous (A : H → H)
    (hhemi : ∀ x v : H, Tendsto (fun t : ℝ => inner ℝ (A (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (A x) v)))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    Continuous (fun x : V => V.orthogonalProjectionOnto (A x)) := by
  let B (x : V) := V.orthogonalProjectionOnto (A x)
  have hm (x y : V) : 0 ≤ inner ℝ (B x - B y) (x - y) := by
    simpa only [B, ← map_sub, V.inner_orthogonalProjectionOnto_eq_of_mem_right, Submodule.coe_sub]
      using hmono (x : H) (y : H)
  have hh (x v : V) : Tendsto (fun t : ℝ => inner ℝ (B (x+t•v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (B x) v)) := by
    simp only [B, V.inner_orthogonalProjectionOnto_eq_of_mem_right, Submodule.coe_add, Submodule.coe_smul_of_tower]
    exact hhemi (x : H) (v : H)
  have hc := demicontinuous_of_hemicontinuous B hh hm (locally_bounded_finite B hm)
  let b := stdOrthonormalBasis ℝ V
  have hcoord (i) : Continuous (fun x => inner ℝ (b i) (B x)) :=
    (hc (b i)).congr (fun _ => real_inner_comm _ _)
  exact (continuous_finsetSum Finset.univ (fun i _ => (hcoord i).smul (continuous_const (y := b i)))).congr
    (fun x => b.sum_repr' _)

/-- Browder–Minty on an arbitrary real Hilbert space. Monotonicity, scalar
hemicontinuity on rays, and radial coercivity suffice for surjectivity. -/
theorem surjective_hemicontinuous [CompleteSpace H] (A : H → H)
    (hhemi : ∀ x v : H, Tendsto (fun t : ℝ => inner ℝ (A (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (A x) v)))
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, ∀ x : H, r ≤ ‖x‖ → M * ‖x‖ ≤ inner ℝ (A x) x) :
    Function.Surjective A := by
  intro f
  let B (x : H) := A x - f
  have hBhemi (x v : H) : Tendsto (fun t : ℝ => inner ℝ (B (x+t•v)) v) (𝓝[>] 0)
      (𝓝 (inner ℝ (B x) v)) := by
    simpa only [B, inner_sub_left] using (hhemi x v).sub_const (inner ℝ f v)
  have hBmono (x y : H) : 0 ≤ inner ℝ (B x - B y) (x-y) := by
    simpa only [B, sub_sub_sub_cancel_right] using hmono x y
  obtain ⟨r, hr⟩ := hcoerc ‖f‖
  let R := max 1 r
  suffices hzero : ∃ x : H, ‖x‖ ≤ R ∧ B x = 0 by
    obtain ⟨x, _, he⟩ := hzero
    exact ⟨x, sub_eq_zero.mp he⟩
  apply zero_of_finite_tests B hBhemi hBmono
  intro V inst
  obtain ⟨u, hu, he⟩ := exists_zero_closedBall (fun x : V => V.orthogonalProjectionOnto (B x))
    (show 0 < R from zero_lt_one.trans_le (le_max_left _ _))
    (continuous_compression_of_hemicontinuous B hBhemi hBmono V) (fun y hy => by
      rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
      change 0 ≤ inner ℝ (A y - f) (y : H)
      rw [inner_sub_left, sub_nonneg]
      exact (real_inner_le_norm f (y : H)).trans (hr y (hy ▸ le_max_right _ _)))
  exact ⟨u, hu, fun y => by rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_right y, he, inner_zero_left]⟩

end PDELib.Variational.BrowderMinty
