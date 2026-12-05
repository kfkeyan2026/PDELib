module

public import PDELib.External.DifferentialGeometry.Topology.FixedPoint.Brouwer
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences

/-! # Compact fixed points on the Hilbert ball
有限维投影给出任意精度的近似不动点，相对紧性给出极限。 -/
public section
open Set Metric Filter
open scoped Topology
namespace PDELib.Variational.SchauderFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "B" => (closedBall (0 : H) 1)

/-- Construct a Galerkin approximate fixed point with residual at most ε. -/
private theorem approximate
    (brouwer : ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V]
      (G : closedBall (0 : V) 1 → closedBall (0 : V) 1), Continuous G → ∃ v, G v = v)
    (F : H → H) (hf : ContinuousOn F B) (hb : MapsTo F B B)
    {K : Set H} (hK : IsCompact K) (himage : MapsTo F B K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ B, dist (F x) x ≤ ε := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded ε hε
  let V := Submodule.span ℝ t
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ ht
  let i (x : closedBall (0 : V) 1) : B := ⟨x.val.val, by
    have hx := x.property
    simp only [mem_closedBall, dist_zero_right] at hx ⊢
    simpa only [Submodule.norm_coe] using hx⟩
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let G (x : closedBall (0 : V) 1) : closedBall (0 : V) 1 :=
    ⟨V.orthogonalProjectionOnto (F (i x)), by
      have hnorm : ‖F (i x)‖ ≤ 1 := by simpa using (hb (i x).property)
      simpa using (V.orthogonalProjectionOnto.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right V.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans
          (by simpa using hnorm))⟩
  have hg : Continuous G :=
    (V.orthogonalProjectionOnto.continuous.comp (hf.domRestrict.comp hi)).subtype_mk _
  obtain ⟨v,hv⟩ := brouwer V G hg
  refine ⟨i v,(i v).property,?_⟩
  have he : V.starProjection (F (i v)) = (i v).val :=
    congrArg (fun x : closedBall (0 : V) 1 => x.val.val) hv
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover (himage (i v).property))
  calc
    dist (F (i v)) (i v) = dist (F (i v)) (V.starProjection (F (i v))) := congrArg _ he.symm
    _ = infDist (F (i v)) V := V.dist_starProjection_eq_infDist _
    _ ≤ ε := (infDist_le_dist_of_mem (Submodule.subset_span hy : y ∈ V)).trans hxy.le

/-- A continuous self-map of the closed Hilbert unit ball with relatively compact
image has a fixed point. The finite-dimensional input can be applied on every
Galerkin subspace. -/
theorem of_finite_balls
    (brouwer : ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V]
      (G : closedBall (0 : V) 1 → closedBall (0 : V) 1), Continuous G → ∃ v, G v = v)
    (F : H → H) (hf : ContinuousOn F B) (hb : MapsTo F B B)
    {K : Set H} (hK : IsCompact K) (himage : MapsTo F B K) :
    ∃ x ∈ B, F x = x := by
  choose x hx he using (fun n : ℕ => approximate brouwer F hf hb hK himage
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity))
  obtain ⟨z,_,φ,hφ,hlim⟩ := hK.tendsto_subseq (fun n => himage (hx n))
  have herr := squeeze_zero (fun n => dist_nonneg (x := F (x n)) (y := x n)) he
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Tendsto (fun n => x (φ n)) atTop (𝓝 z) :=
    hlim.congr_dist (herr.comp hφ.tendsto_atTop)
  have hzb := isClosed_closedBall.mem_of_tendsto hz (Eventually.of_forall (fun n => hx (φ n)))
  exact ⟨z,hzb,tendsto_nhds_unique ((hf z hzb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hz,Eventually.of_forall (fun n => hx (φ n))⟩)) hlim⟩

/-- Radial truncation onto the unit ball. -/
private noncomputable def truncate (x : H) := (max 1 ‖x‖)⁻¹ • x

private theorem truncate_continuous : Continuous (truncate : H → H) :=
  (((continuous_const.max continuous_norm).inv₀
    (fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul continuous_id)

private theorem truncate_norm (x : H) : ‖truncate x‖ ≤ 1 := by
  have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [truncate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
  exact (div_le_one hp).mpr (le_max_right _ _)

/-- Leray–Schauder alternative on the unit ball. A continuous compact map either
has a fixed point there or has a scaled fixed point on the unit sphere at a
parameter strictly between zero and one. -/
theorem alternative_of_finite_balls
    (brouwer : ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V]
      (G : closedBall (0 : V) 1 → closedBall (0 : V) 1), Continuous G → ∃ v, G v = v)
    (F : H → H) (hf : ContinuousOn F B)
    {K : Set H} (hK : IsCompact K) (himage : MapsTo F B K) :
    (∃ x ∈ B, F x = x) ∨ ∃ x : H, ‖x‖ = 1 ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = t • F x := by
  obtain ⟨x,hx,he⟩ := of_finite_balls brouwer (truncate ∘ F)
    (truncate_continuous.continuousOn.comp hf (Set.mapsTo_univ _ _))
    (fun x _ => by simpa only [Function.comp_apply, mem_closedBall, dist_zero_right] using
                    truncate_norm (F x))
    (hK.image truncate_continuous) (fun x hx => ⟨F x,himage hx,rfl⟩)
  change (max 1 ‖F x‖)⁻¹ • F x = x at he
  by_cases small : ‖F x‖ ≤ 1
  · exact Or.inl ⟨x,hx,by simpa [max_eq_left small] using he⟩
  have large := lt_of_not_ge small
  rw [max_eq_right large.le] at he
  have hp : 0 < ‖F x‖ := zero_lt_one.trans large
  refine Or.inr ⟨x,?_,‖F x‖⁻¹,⟨inv_pos.mpr hp,inv_lt_one_of_one_lt₀ large⟩,he.symm⟩
  calc ‖x‖ = ‖‖F x‖⁻¹ • F x‖ := congrArg norm he.symm
       _ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

/-- Schauder's fixed point theorem on the closed unit ball in a real inner
product space. The finite-dimensional Brouwer theorem is proved in the imports. -/
theorem on_unit_ball (F : H → H) (hf : ContinuousOn F B) (hb : MapsTo F B B)
    {K : Set H} (hK : IsCompact K) (himage : MapsTo F B K) : ∃ x ∈ B, F x = x :=
  of_finite_balls (fun _ _ => PDELib.External.DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous)
    F hf hb hK himage

/-- The compact-map Leray–Schauder alternative with an interior homotopy parameter. -/
theorem alternative (F : H → H) (hf : ContinuousOn F B)
    {K : Set H} (hK : IsCompact K) (himage : MapsTo F B K) :
    (∃ x ∈ B, F x = x) ∨ ∃ x : H, ‖x‖ = 1 ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = t • F x :=
  alternative_of_finite_balls
    (fun _ _ => PDELib.External.DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous)
    F hf hK himage

end PDELib.Variational.SchauderFixedPoint
