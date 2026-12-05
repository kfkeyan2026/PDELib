import PDELib.Elliptic.MaximumPrinciple
import Mathlib.Tactic

/-!
# Classical comparison using a genuine positive strict Jacobi supersolution

Original private PDELib R35 proofs by OpenAI Codex (contributor farfield_recon_r35).
On a bounded open domain, maximize the actual ratio u/b, then use the actual
Laplacian at a local maximum of u-k*b. No maximum principle, inverse estimate,
sign of the potential, or differentiability of a quotient is assumed.
These are explicitly classical C²-interior statements. A continuous weak
candidate needs the separately proved smoothing passage before using them.
Inherited DifferentialGeometry and Mathlib author/license notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PDELibNextR35.ClassicalBarrierComparison

/-- The actual Cartesian scalar operator, with the same sign as the weak test
identity in the existing Jacobi infrastructure. -/
def operator (V u : ℂ → ℝ) (x : ℂ) : ℝ :=
  Laplacian.laplacian u x+V x*u x

/-- A positive strict supersolution gives comparison for arbitrary real
potentials. The interior PDE inequality and boundary order are actual inputs;
the comparison conclusion is derived by an extremum argument. -/
theorem le_multiple {Ω : Set ℂ} {u b V : ℂ → ℝ} {B : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hbp : ∀x∈closure Ω,0<b x)
    (hdu : ∀x∈Ω,ContDiffAt ℝ 2 u x) (hdb : ∀x∈Ω,ContDiffAt ℝ 2 b x)
    (hLb : ∀x∈Ω,operator V b x<0)
    (hLu : ∀x∈Ω,B*operator V b x≤operator V u x)
    (hfront : ∀x∈frontier Ω,u x≤B*b x) :
    ∀x∈closure Ω,u x≤B*b x := by
  intro x hx
  by_contra hbad
  have hxq : B<u x/b x := (lt_div_iff₀ (hbp x hx)).mpr (lt_of_not_ge hbad)
  have hq : ContinuousOn (fun z => u z/b z) (closure Ω) :=
    hu.div hb (fun z hz => (hbp z hz).ne')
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
  have hΔ := PDELib.Elliptic.MaximumPrinciple.laplacian_nonpos_of_localMax
    ((hdu y hyΩ).sub (contDiffAt_const.mul (hdb y hyΩ))) hloc
  change Laplacian.laplacian (u-fun z => k*b z) y≤0 at hΔ
  rw [(hdu y hyΩ).laplacian_sub (contDiffAt_const.mul (hdb y hyΩ))] at hΔ
  have hscale : Laplacian.laplacian (fun z => k*b z) y =
      k*Laplacian.laplacian b y := by
    simpa only [Pi.smul_def,smul_eq_mul] using laplacian_smul k (hdb y hyΩ)
  rw [hscale] at hΔ
  have hop : operator V u y≤k*operator V b y := by
    dsimp [operator]
    change Laplacian.laplacian u y-k*Laplacian.laplacian b y≤0 at hΔ
    nlinarith [congrArg (fun t : ℝ => V y*t) hey]
  have hstrict : k*operator V b y<B*operator V b y :=
    mul_lt_mul_of_neg_right hBy (hLb y hyΩ)
  exact (not_lt_of_ge (hLu y hyΩ)) (hop.trans_lt hstrict)

/-- The zero-boundary-order form makes the actual positive-barrier maximum
principle available without assuming a sign on V. -/
theorem nonpos {Ω : Set ℂ} {u b V : ℂ → ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hbp : ∀x∈closure Ω,0<b x)
    (hdu : ∀x∈Ω,ContDiffAt ℝ 2 u x) (hdb : ∀x∈Ω,ContDiffAt ℝ 2 b x)
    (hLb : ∀x∈Ω,operator V b x<0) (hLu : ∀x∈Ω,0≤operator V u x)
    (hfront : ∀x∈frontier Ω,u x≤0) : ∀x∈closure Ω,u x≤0 := by
  simpa only [zero_mul] using le_multiple (B:=0) ho hc hu hb hbp hdu hdb hLb
    (by simpa only [zero_mul] using hLu) (by simpa only [zero_mul] using hfront)

/-- An actual two-sided residual bound by the strict barrier defect yields
an actual pointwise estimate. No inverse operator is supplied. -/
theorem abs_le_multiple {Ω : Set ℂ} {u b V F : ℂ → ℝ} {B : ℝ}
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hbp : ∀x∈closure Ω,0<b x)
    (hdu : ∀x∈Ω,ContDiffAt ℝ 2 u x) (hdb : ∀x∈Ω,ContDiffAt ℝ 2 b x)
    (hLb : ∀x∈Ω,operator V b x<0)
    (he : ∀x∈Ω,operator V u x=F x)
    (hF : ∀x∈Ω,|F x|≤B*(-operator V b x))
    (hfront : ∀x∈frontier Ω,|u x|≤B*b x) :
    ∀x∈closure Ω,|u x|≤B*b x := by
  have hp := le_multiple ho hc hu hb hbp hdu hdb hLb (fun x hx => by
    rw [he x hx]
    have H := (abs_le.mp (hF x hx)).1
    linarith) (fun x hx => (abs_le.mp (hfront x hx)).2)
  have hn := le_multiple (u:=-u) ho hc hu.neg hb hbp
    (fun x hx => (hdu x hx).neg) hdb hLb (fun x hx => by
      have H := (abs_le.mp (hF x hx)).2
      have hneg : operator V (-u) x= -operator V u x := by
        simp only [operator,laplacian_neg,Pi.neg_apply,mul_neg,neg_add_rev]
        ring
      rw [hneg,he x hx]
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

end PDELibNextR35.ClassicalBarrierComparison
