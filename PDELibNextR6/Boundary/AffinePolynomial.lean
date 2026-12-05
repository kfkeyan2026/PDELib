module

public import PDELibNextR6.Boundary.AffineInstances

/-! A genuinely nonconstant Dirichlet instance: the coordinate function x_i on
any bounded open Euclidean domain. Harmonicity is proved by compact-test density,
not supplied as an assumption. Original private-research R6 code, using the
PDELib Sobolev witness and weak integration-by-parts APIs and mathlib calculus.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 1000000

namespace PDELibNextR6.Boundary.AffineDirichlet
open PDELib.FunctionSpaces.Sobolev PDELib.FunctionSpaces.WeakDerivative
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

def coordinateWitness (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Fin d) :
    W1pWitness 2 (fun x => x i) Ω := by
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine {
    one_le := by norm_num
    memLp := ?_
    weakGrad := fun _ => EuclideanSpace.single i 1
    weakGrad_component_memLp := fun j => memLp_const _
    isWeakGrad := ?_ }
  · obtain ⟨R, hR⟩ := hb.exists_norm_le
    apply MemLp.of_bound (EuclideanSpace.proj i).continuous.aestronglyMeasurable R
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (PiLp.norm_apply_le x i).trans (hR x hx)
  · intro j
    have hder (x : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i) x (EuclideanSpace.single j 1) =
        (EuclideanSpace.single i (1 : ℝ)) j := by
      change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) x) (EuclideanSpace.single j 1) = _
      rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]
      simp [EuclideanSpace.single, eq_comm]
    exact (WeakPartialIdentity.of_contDiff (i := j) hΩ
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).congr_ae
        EventuallyEq.rfl (Eventually.of_forall hder)

def coordinateH1 (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Fin d) : H1 Ω :=
  (coordinateWitness hΩ hb i).toH1

theorem coordinateH1_value (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Fin d) :
    H1.toL2 (coordinateH1 hΩ hb i) =ᵐ[volume.restrict Ω] fun x => x i :=
  (coordinateWitness hΩ hb i).toH1_toL2_ae

theorem coordinateH1_partial (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i j : Fin d) :
    H1.partialL2 j (coordinateH1 hΩ hb i) =
      if i = j then H1.toL2 (constantH1 hΩ hb 1) else 0 := by
  apply Lp.ext
  have h := (coordinateWitness hΩ hb i).toH1_partialL2_ae j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    filter_upwards [h, constantH1_value hΩ hb 1] with x hx hc
    change H1.partialL2 i (coordinateH1 hΩ hb i) x = (EuclideanSpace.single i (1 : ℝ)) i at hx
    calc
      _ = 1 := by simpa [EuclideanSpace.single] using hx
      _ = _ := hc.symm
  · rw [ite_eq_right hij]
    filter_upwards [h, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict Ω)] with x hx hz
    change H1.partialL2 j (coordinateH1 hΩ hb i) x = (EuclideanSpace.single i (1 : ℝ)) j at hx
    calc
      _ = 0 := by simpa [EuclideanSpace.single, hij, Ne.symm hij] using hx
      _ = _ := hz.symm

/-- Every H¹₀ weak partial derivative has zero integral, in its continuous L²
pairing form. This is derived from the defining compact smooth approximation. -/
theorem mean_partial_zero (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (v : H10 hΩ) (i : Fin d) :
    inner ℝ (H1.toL2 (constantH1 hΩ hb 1)) (H1.partialL2 i (H10.toH1 hΩ v)) = 0 := by
  let a := H1.toL2 (constantH1 hΩ hb 1)
  let F : H1 Ω → ℝ := fun w => inner ℝ a (H1.partialL2 i w)
  have hF : Continuous F := continuous_const.inner (H1.partialL2 i).continuous
  have htests (φ : H1Test Ω) : F (φ.toH1 hΩ) = 0 := by
    have hi := WeakPartialIdentity.of_contDiff (i := i) hΩ
      (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)))
      φ.toFun φ.smooth φ.compact φ.support_subset
    have hint : (∫ x in Ω, fderiv ℝ φ.toFun x (EuclideanSpace.single i 1)) = 0 := by
      simpa using hi
    change inner ℝ a (H1.partialL2 i (φ.toH1 hΩ)) = 0
    rw [L2.inner_def]
    calc
      _ = ∫ x in Ω, fderiv ℝ φ.toFun x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [constantH1_value hΩ hb 1, φ.toH1_partialL2_ae hΩ i] with x hc hd
        change H1.partialL2 i (φ.toH1 hΩ) x * a x = _
        rw [hd, hc]
        simp
      _ = 0 := hint
  obtain ⟨φ, hlim⟩ := v.exists_smooth_approx hΩ
  have hcont := hF.continuousAt.tendsto.comp hlim
  have hz : Tendsto (fun n => F ((φ n).toH1 hΩ)) atTop (𝓝 0) := by
    simpa only [htests] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hcont hz

theorem coordinateH1_harmonic (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Fin d) :
    Solves hΩ (coordinateH1 hΩ hb i) 0 := by
  intro v
  rw [inner_zero_left, PiLp.inner_apply]
  change (∑ j : Fin d, inner ℝ (H1.partialL2 j (coordinateH1 hΩ hb i))
      (H1.partialL2 j (H10.toH1 hΩ v))) = 0
  calc
    _ = ∑ j : Fin d, if i = j then inner ℝ (H1.toL2 (constantH1 hΩ hb 1))
          (H1.partialL2 j (H10.toH1 hΩ v)) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [coordinateH1_partial]
      split_ifs <;> simp
    _ = inner ℝ (H1.toL2 (constantH1 hΩ hb 1)) (H1.partialL2 i (H10.toH1 hΩ v)) := by simp
    _ = 0 := mean_partial_zero hΩ hb v i

/-- The constructed affine solver returns x_i exactly, after proving its weak
harmonic equation; no conclusion-shaped solution hypothesis is used. -/
theorem coordinate_boundary_solution (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (i : Fin d) :
    solutionOperator hΩ hb hd (coordinateH1 hΩ hb i, 0) = coordinateH1 hΩ hb i := by
  change harmonicLift hΩ hb hd (coordinateH1 hΩ hb i) = _
  exact harmonicLift_eq_self hΩ hb hd (coordinateH1_harmonic hΩ hb i)

/-- On every nonempty open domain, this instance is genuinely nonconstant even
as an almost-everywhere H¹ class. -/
theorem coordinateH1_ne_constant (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (i : Fin d) (c : ℝ) :
    coordinateH1 hΩ hb i ≠ constantH1 hΩ hb c := by
  intro heq
  have hc : H1.partialL2 i (constantH1 hΩ hb c) = 0 :=
    congrArg (fun z => z i) (constantH1_gradient hΩ hb c)
  have hpart := congrArg (H1.partialL2 i) heq
  rw [coordinateH1_partial, ite_eq_left rfl, hc] at hpart
  let : NeZero (volume.restrict Ω) := ⟨by
    intro hzero
    have hm : volume Ω = 0 := by
      simpa using congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ univ) hzero
    exact (ne_of_gt (hΩ.measure_pos volume hne)) hm⟩
  have ha := constantH1_value hΩ hb 1
  rw [hpart] at ha
  obtain ⟨x, hx, hz⟩ := (ha.and (Lp.coeFn_zero (E := ℝ) (p := 2)
    (μ := volume.restrict Ω))).exists
  norm_num [hz] at hx

/-- Actual nonconstant scalar Dirichlet data x₀ on the three-dimensional unit ball. -/
theorem unitBall_coordinate_x0 :
    let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let hΩ : IsOpen Ω := Metric.isOpen_ball
    let hb : Bornology.IsBounded Ω := Metric.isBounded_ball
    H1.toL2 (solutionOperator hΩ hb (by norm_num) (coordinateH1 hΩ hb 0, 0))
      =ᵐ[volume.restrict Ω] fun x => x 0 := by
  dsimp only
  rw [coordinate_boundary_solution]
  exact coordinateH1_value _ _ _

end PDELibNextR6.Boundary.AffineDirichlet
