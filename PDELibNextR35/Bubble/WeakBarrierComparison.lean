import PDELibNextR35.Bubble.ClassicalBarrierComparison
import PDELibNextR35.Bubble.WeakPoissonTouching

/-!
# Genuine continuous-weak comparison with positive strict barriers

Original private PDELib R35 proofs by OpenAI Codex (contributor farfield_recon_r35).
The actual compact-test PDE supplies the contact inequality by mollification.
Maximizing u/b then establishes comparison without any derivatives of u,
assumed maximum principle, supplied inverse, or sign restriction on V.
All PDELib, Mathlib and DifferentialGeometry notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PDELibNextR35.WeakBarrierComparison
open ClassicalBarrierComparison (operator)
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)

/-- Sign reversal preserves the original compact-test equation with the
same potential and genuinely negated source. -/
theorem weak_neg {Ω : Set ℂ} {u V F : ℂ → ℝ} (hw : C2WeakOn Ω u V F) :
    C2WeakOn Ω (-u) V (-F) := by
  intro φ hφ hc hs
  simpa only [Pi.neg_apply,neg_mul,integral_neg] using congrArg Neg.neg (hw φ hφ hc hs)

/-- Actual weak barrier comparison on an arbitrary bounded open physical
domain. The candidate u has only continuity, not classical derivatives. -/
theorem le_multiple {Ω : Set ℂ} {u b V F : ℂ → ℝ} {B : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hb : ContinuousOn b (closure Ω)) (hbp : ∀x∈closure Ω,0<b x)
    (hdb : ∀x∈Ω,ContDiffAt ℝ 2 b x)
    (hLb : ∀x∈Ω,operator V b x<0)
    (hw : C2WeakOn Ω u V F)
    (hload : ∀x∈Ω,B*operator V b x≤F x)
    (hfront : ∀x∈frontier Ω,u x≤B*b x) :
    ∀x∈closure Ω,u x≤B*b x := by
  intro x hx
  by_contra hbad
  have hxq : B<u x/b x := (lt_div_iff₀ (hbp x hx)).mpr (lt_of_not_ge hbad)
  have hq : ContinuousOn (fun z => u z/b z) (closure Ω) :=
    hu.continuousOn.div hb (fun z hz => (hbp z hz).ne')
  obtain ⟨y,hy,hmax⟩ := hq.upperSemicontinuousOn.exists_isMaxOn ⟨x,hx⟩ hc
  have hBy : B<u y/b y := hxq.trans_le (hmax hx)
  have hyΩ : y∈Ω := by
    by_contra hnot
    have hyf : y∈frontier Ω := ⟨hy,by simpa only [ho.interior_eq] using hnot⟩
    have hle : u y/b y≤B := (div_le_iff₀ (hbp y hy)).mpr (hfront y hyf)
    exact (not_lt_of_ge hle) hBy
  let k := u y/b y
  have hey : u y-k*b y=0 := by
    dsimp [k]
    rw [div_mul_cancel₀ _ (hbp y hy).ne',sub_self]
  have hle (z : ℂ) (hz : z∈closure Ω) : u z-k*b z≤0 :=
    sub_nonpos.mpr ((div_le_iff₀ (hbp z hz)).mp (hmax hz))
  have hloc : IsLocalMax (fun z => u z-k*b z) y := by
    filter_upwards [ho.mem_nhds hyΩ] with z hz
    rw [hey]
    exact hle z (subset_closure hz)
  have hΔ := WeakPoissonTouching.laplacian_le_of_localMax ho hyΩ hu hV hF hw
    (contDiffAt_const.mul (hdb y hyΩ)) hloc
  have hscale : Laplacian.laplacian (fun z => k*b z) y =
      k*Laplacian.laplacian b y := by
    simpa only [Pi.smul_def,smul_eq_mul] using laplacian_smul k (hdb y hyΩ)
  rw [hscale] at hΔ
  have hop : F y≤k*operator V b y := by
    dsimp [operator]
    nlinarith [congrArg (fun t : ℝ => V y*t) hey]
  have hstrict : k*operator V b y<B*operator V b y :=
    mul_lt_mul_of_neg_right hBy (hLb y hyΩ)
  exact (not_lt_of_ge (hload y hyΩ)) (hop.trans_lt hstrict)

/-- A continuous weak subsolution with nonpositive boundary values is
nonpositive whenever the domain admits the actual positive strict barrier. -/
theorem nonpos {Ω : Set ℂ} {u b V F : ℂ → ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hb : ContinuousOn b (closure Ω)) (hbp : ∀x∈closure Ω,0<b x)
    (hdb : ∀x∈Ω,ContDiffAt ℝ 2 b x)
    (hLb : ∀x∈Ω,operator V b x<0)
    (hw : C2WeakOn Ω u V F) (hload : ∀x∈Ω,0≤F x)
    (hfront : ∀x∈frontier Ω,u x≤0) : ∀x∈closure Ω,u x≤0 := by
  simpa only [zero_mul] using le_multiple (B:=0) ho hc hu hV hF hb hbp hdb hLb hw
    (by simpa only [zero_mul] using hload) (by simpa only [zero_mul] using hfront)

/-- Actual weak two-sided comparison gives a pointwise bound in terms of
the strict barrier defect and actual boundary values. -/
theorem abs_le_multiple {Ω : Set ℂ} {u b V F : ℂ → ℝ} {B : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hb : ContinuousOn b (closure Ω)) (hbp : ∀x∈closure Ω,0<b x)
    (hdb : ∀x∈Ω,ContDiffAt ℝ 2 b x)
    (hLb : ∀x∈Ω,operator V b x<0)
    (hw : C2WeakOn Ω u V F)
    (hload : ∀x∈Ω,|F x|≤B*(-operator V b x))
    (hfront : ∀x∈frontier Ω,|u x|≤B*b x) :
    ∀x∈closure Ω,|u x|≤B*b x := by
  have hp := le_multiple ho hc hu hV hF hb hbp hdb hLb hw (fun x hx => by
    have H := (abs_le.mp (hload x hx)).1
    linarith) (fun x hx => (abs_le.mp (hfront x hx)).2)
  have hn := le_multiple (u:=-u) (F:=-F) ho hc hu.neg hV hF.neg hb hbp hdb hLb
    (weak_neg hw) (fun x hx => by
      change B*operator V b x≤-F x
      have H := (abs_le.mp (hload x hx)).2
      linarith) (fun x hx => by
        change -u x≤B*b x
        have H := (abs_le.mp (hfront x hx)).1
        linarith)
  intro x hx
  apply abs_le.mpr
  constructor
  · have H := hn x hx
    change -u x≤B*b x at H
    linarith
  · exact hp x hx

end PDELibNextR35.WeakBarrierComparison
