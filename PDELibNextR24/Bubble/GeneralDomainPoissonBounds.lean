import PDELibNextR24.Bubble.GeneralDomainPoisson

/-!
# Comparison and explicit whole-domain bounds for the constructed Poisson solver

Original private PDELib R24 proofs by OpenAI Codex /general_domain_r24.
The inherited PDELib/DifferentialGeometry maximum principle is applied to the
actual classical solution and an explicit quadratic barrier. The source and
boundary caps are physical pointwise data; no solution bound is presumed.
This is an ordinary Poisson estimate on the full original regular domain,
not a scale-uniform projected Jacobi estimate. All inherited authorship and
personal research-use notices are retained.
-/
noncomputable section
open Set Metric InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR24.GeneralDomainPoisson
open PDELibNextR7.MovingProjection
open PDELib.Elliptic

/-- The comparison principle for the actual full-domain Poisson construction. -/
theorem comparison (D : Domain) {f q g h : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hqc : HasCompactSupport q) (hq : ContDiff ℝ 2 q)
    (hg : ContinuousOn g (frontier D.region))
    (hh : ContinuousOn h (frontier D.region))
    (hload : ∀z∈D.region,f z≤q z)
    (htrace : ∀z∈frontier D.region,g z≤h z) :
    ∀z∈closure D.region,solution D f g z≤solution D q h z := by
  have F := solve D hfc hf hg
  have Q := solve D hqc hq hh
  have H := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
    (f:=solution D f g-solution D q h) (C:=0) D.compact
    (F.1.sub Q.1).upperSemicontinuousOn
    (fun z hz => (F.2.1 z (D.isOpen.interior_eq ▸ hz)).1.sub
      (Q.2.1 z (D.isOpen.interior_eq ▸ hz)).1) ?_ ?_
  · intro z hz
    have E := H z hz
    change solution D f g z-solution D q h z≤0 at E
    exact sub_nonpos.mp E
  · intro z hz
    have hz' : z∈D.region := D.isOpen.interior_eq ▸ hz
    rw [(F.2.1 z hz').1.laplacian_sub (Q.2.1 z hz').1,
      (F.2.1 z hz').2,(Q.2.1 z hz').2]
    linarith [hload z hz']
  · intro z hz
    change solution D f g z-solution D q h z≤0
    rw [F.2.2.1 hz,Q.2.2.1 hz]
    exact sub_nonpos.mpr (htrace z hz)

/-- An explicit physical supersolution with constant negative Laplacian. -/
def barrier (R M : ℝ) (z : ℂ) : ℝ := M/4*(R^2-‖z‖^2)

theorem barrier_smooth (R M : ℝ) : ContDiff ℝ 2 (barrier R M) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))

theorem barrier_laplacian (R M : ℝ) (z : ℂ) :
    Laplacian.laplacian (barrier R M) z = -M := by
  have hn : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖^2) z := contDiffAt_id.norm_sq ℝ
  change Laplacian.laplacian ((M/4) • (fun y : ℂ => R^2-‖y‖^2)) z = -M
  rw [laplacian_smul (M/4) (contDiffAt_const.sub hn)]
  change (M/4) • Laplacian.laplacian
    ((fun _ : ℂ => R^2)-(fun y : ℂ => ‖y‖^2)) z = -M
  rw [contDiffAt_const.laplacian_sub hn,laplacian_const,Pi.zero_apply,
    InnerProductSpace.laplacian_norm_sq]
  norm_num

/-- The quadratic-barrier estimate for an actual classical PDE on the original domain. -/
theorem upper_bound_of_classical (D : Domain) {u f : ℂ → ℝ} {R M B : ℝ}
    (hR : 0≤R) (hM : 0≤M)
    (hgeometry : ∀z∈closure D.region,‖z‖≤R)
    (hu : ContinuousOn u (closure D.region))
    (hPDE : ∀z∈D.region,ContDiffAt ℝ 2 u z ∧ Laplacian.laplacian u z = -f z)
    (hload : ∀z∈D.region,f z≤M)
    (htrace : ∀z∈frontier D.region,u z≤B) :
    ∀z∈closure D.region,u z≤B+M*R^2/4 := by
  have hb := barrier_smooth R M
  have H := MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
    (f:=u-barrier R M) (C:=B) D.compact
    (hu.sub hb.continuous.continuousOn).upperSemicontinuousOn
    (fun z hz => (hPDE z (D.isOpen.interior_eq ▸ hz)).1.sub hb.contDiffAt) ?_ ?_
  · intro z hz
    have E := H z hz
    have hnorm := sq_nonneg ‖z‖
    have hm := mul_nonneg hM hnorm
    change u z-M/4*(R^2-‖z‖^2)≤B at E
    nlinarith
  · intro z hz
    have hz' : z∈D.region := D.isOpen.interior_eq ▸ hz
    rw [(hPDE z hz').1.laplacian_sub hb.contDiffAt,
      (hPDE z hz').2,barrier_laplacian]
    linarith [hload z hz']
  · intro z hz
    have hn : ‖z‖^2≤R^2 :=
      (sq_le_sq₀ (norm_nonneg z) hR).mpr (hgeometry z (frontier_subset_closure hz))
    have hbar : 0≤barrier R M z :=
      mul_nonneg (div_nonneg hM (by norm_num)) (sub_nonneg.mpr hn)
    change u z-barrier R M z≤B
    linarith [htrace z hz]

/-- Proved full-domain sup bound for the constructed solution. The right side
uses only the enclosing radius and the physical source/boundary caps. -/
theorem absolute_bound (D : Domain) {f g : ℂ → ℝ} {R M B : ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier D.region))
    (hR : 0≤R) (hM : 0≤M)
    (hgeometry : ∀z∈closure D.region,‖z‖≤R)
    (hload : ∀z∈D.region,|f z|≤M)
    (htrace : ∀z∈frontier D.region,|g z|≤B) :
    ∀z∈closure D.region,|solution D f g z|≤B+M*R^2/4 := by
  have H := solve D hc hf hg
  have htop := upper_bound_of_classical D hR hM hgeometry H.1 H.2.1
    (fun z hz => (abs_le.mp (hload z hz)).2)
    (fun z hz => by rw [H.2.2.1 hz];exact (abs_le.mp (htrace z hz)).2)
  have hbottom := upper_bound_of_classical D (u:=-solution D f g) (f:=-f)
    hR hM hgeometry H.1.neg
    (fun z hz => ⟨(H.2.1 z hz).1.neg,by
      rw [laplacian_neg];change -Laplacian.laplacian (solution D f g) z = -(-f z)
      rw [(H.2.1 z hz).2]⟩)
    (fun z hz => by change -f z≤M;linarith [(abs_le.mp (hload z hz)).1])
    (fun z hz => by
      change -solution D f g z≤B
      rw [H.2.2.1 hz]
      linarith [(abs_le.mp (htrace z hz)).1])
  intro z hz
  refine abs_le.mpr ⟨?_,htop z hz⟩
  have B' := hbottom z hz
  change -solution D f g z≤_ at B'
  linarith

/-- Uniform stability in the original physical source and boundary data.
This estimate uses the same domain and does not control an ambient extension
outside that domain. It is suitable for uniform approximation of sources. -/
theorem stability (D : Domain) {f q g h : ℂ → ℝ} {R M B : ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hqc : HasCompactSupport q) (hq : ContDiff ℝ 2 q)
    (hg : ContinuousOn g (frontier D.region))
    (hh : ContinuousOn h (frontier D.region))
    (hR : 0≤R) (hM : 0≤M)
    (hgeometry : ∀z∈closure D.region,‖z‖≤R)
    (hload : ∀z∈D.region,|f z-q z|≤M)
    (htrace : ∀z∈frontier D.region,|g z-h z|≤B) :
    ∀z∈closure D.region,|solution D f g z-solution D q h z|≤B+M*R^2/4 := by
  have F := solve D hfc hf hg
  have Q := solve D hqc hq hh
  have C := solve D (hfc.sub hqc) (hf.sub hq) (hg.sub hh)
  have E : EqOn (solution D f g-solution D q h)
      (solution D (f-q) (g-h)) (closure D.region) := by
    apply C.2.2.2 _ (F.1.sub Q.1) ?_ ?_
    · intro z hz
      refine ⟨(F.2.1 z hz).1.sub (Q.2.1 z hz).1,?_⟩
      rw [(F.2.1 z hz).1.laplacian_sub (Q.2.1 z hz).1,
        (F.2.1 z hz).2,(Q.2.1 z hz).2]
      simp only [Pi.sub_apply]
      ring
    · intro z hz
      change solution D f g z-solution D q h z=g z-h z
      rw [F.2.2.1 hz,Q.2.2.1 hz]
  intro z hz
  have H := absolute_bound D (hfc.sub hqc) (hf.sub hq) (hg.sub hh)
    hR hM hgeometry hload htrace z hz
  rw [← E hz] at H
  exact H

end PDELibNextR24.GeneralDomainPoisson
