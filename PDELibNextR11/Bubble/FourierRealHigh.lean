import PDELibNextR11.Bubble.FourierReconstruction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Paired real high-frequency reconstruction of the physical source

Original private PDELib R11 proofs, 2026. Positive and negative complex Fourier
modes are paired, the mean and both first harmonics are removed, and the result
is the actual cosine/sine high source in L². This is not an assumed pointwise
series representation. The proof reuses the complete Fourier basis from Mathlib.
-/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace PDELibNextR11.FourierRealHigh
open FourierReconstruction

/-- Complex-valued representation of the real cosine mode on the angle circle. -/
def cosineMode (n : ℤ) : C(Angle,ℂ) := (1/2:ℂ) • (fourier n+fourier (-n))

/-- Complex-valued representation of the real sine mode on the angle circle. -/
def sineMode (n : ℤ) : C(Angle,ℂ) := (1/(2*Complex.I):ℂ) • (fourier n-fourier (-n))

theorem cosineMode_coe (n : ℤ) (θ : ℝ) :
    cosineMode n (θ:Angle)=(Real.cos ((n:ℝ)*θ):ℂ) := by
  simp only [cosineMode,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,
    character_real,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem sineMode_coe (n : ℤ) (θ : ℝ) :
    sineMode n (θ:Angle)=(Real.sin ((n:ℝ)*θ):ℂ) := by
  simp only [sineMode,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,
    character_real,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  field_simp
  ring

/-- The two genuine real angular channels, before passing to L². -/
def paired (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) : C(Angle,ℂ) :=
  (cosine δ ξ F t n:ℂ) • cosineMode n+(sine δ ξ F t n:ℂ) • sineMode n

theorem paired_eq (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) :
    paired δ ξ F t n=coefficient δ ξ F t n • fourier n+
      coefficient δ ξ F t (-n) • fourier (-n) := by
  ext θ
  simp only [paired,cosineMode,sineMode,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,coefficient_eq_real,cosine_neg,sine_neg,
    Complex.ofReal_neg]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

abbrev liftL2 : C(Angle,ℂ) →L[ℂ] AngularL2 := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ

/-- Full real cosine/sine pairing, with exactly modes n=k+2 left after projection. -/
theorem paired_high_reconstruction (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    HasSum (fun k : ℕ => liftL2 (paired δ ξ F t (k+2))) (highSourceL2 δ ξ F t) := by
  let f : ℤ → AngularL2 := fun n => coefficient δ ξ F t n • fourierLp (T:=2*Real.pi) 2 n
  have H : HasSum f (sourceL2 δ ξ F t) := source_reconstruction δ ξ F t
  have H2 := (hasSum_nat_add_iff' 2).mpr H.nat_add_neg
  convert H2 using 1
  · funext k
    simp only [paired_eq,map_add,map_smul,fourierLp,Nat.cast_add,Nat.cast_ofNat,f]
  · dsimp [highSourceL2,lowSourceL2,lowIndices]
    norm_num [Finset.sum_range_succ,f]
    abel

/-- High-source reconstruction after testing, with both physical real channels
visible in every term and no assumption of source Fourier convergence. -/
theorem paired_high_test (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (ψ : AngularL2) :
    HasSum (fun k : ℕ =>
      (cosine δ ξ F t (k+2):ℂ)*inner ℂ ψ (liftL2 (cosineMode (k+2)))+
      (sine δ ξ F t (k+2):ℂ)*inner ℂ ψ (liftL2 (sineMode (k+2))))
      (inner ℂ ψ (highSourceL2 δ ξ F t)) := by
  simpa only [paired,map_add,map_smul,innerSL_apply_apply,smul_eq_mul] using
    (innerSL ℂ ψ).hasSum (paired_high_reconstruction δ ξ F t)

/-- Real continuous test functions embedded into the complex Fourier Hilbert space. -/
def realLift (f : C(Angle,ℝ)) : C(Angle,ℂ) where
  toFun θ := (f θ:ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous

def cosineReal (n : ℤ) : C(Angle,ℝ) where
  toFun θ := (cosineMode n θ).re
  continuous_toFun := Complex.continuous_re.comp (cosineMode n).continuous

def sineReal (n : ℤ) : C(Angle,ℝ) where
  toFun θ := (sineMode n θ).re
  continuous_toFun := Complex.continuous_re.comp (sineMode n).continuous

def realHigh (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : C(Angle,ℝ) where
  toFun θ := (highSlice δ ξ F t θ).re
  continuous_toFun := Complex.continuous_re.comp (highSlice δ ξ F t).continuous

theorem cosineReal_coe (n : ℤ) (θ : ℝ) :
    cosineReal n (θ:Angle)=Real.cos ((n:ℝ)*θ) := by
  change (cosineMode n (θ:Angle)).re=_
  rw [cosineMode_coe,Complex.ofReal_re]

theorem sineReal_coe (n : ℤ) (θ : ℝ) :
    sineReal n (θ:Angle)=Real.sin ((n:ℝ)*θ) := by
  change (sineMode n (θ:Angle)).re=_
  rw [sineMode_coe,Complex.ofReal_re]

theorem highSlice_coe (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t θ : ℝ) :
    highSlice δ ξ F t (θ:Angle)=
      (((δ*Real.exp t)^2*F (PDELibNextR8.FourierSource.circlePoint δ ξ t θ)-
        (cosine δ ξ F t 0/2+cosine δ ξ F t 1*Real.cos θ+
         sine δ ξ F t 1*Real.sin θ):ℝ):ℂ) := by
  rw [highSlice,ContinuousMap.sub_apply,slice_coe,lowSlice_real,Complex.ofReal_sub]

theorem realHigh_coe (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t θ : ℝ) :
    realHigh δ ξ F t (θ:Angle)=
      (δ*Real.exp t)^2*F (PDELibNextR8.FourierSource.circlePoint δ ξ t θ)-
        (cosine δ ξ F t 0/2+cosine δ ξ F t 1*Real.cos θ+
         sine δ ξ F t 1*Real.sin θ) := by
  change (highSlice δ ξ F t (θ:Angle)).re=_
  rw [highSlice_coe,Complex.ofReal_re]

theorem realLift_cosine (n : ℤ) : realLift (cosineReal n)=cosineMode n := by
  ext θ
  refine QuotientAddGroup.induction_on θ ?_
  intro s
  change (cosineReal n (s:Angle):ℂ)=_
  rw [cosineReal_coe,cosineMode_coe]

theorem realLift_sine (n : ℤ) : realLift (sineReal n)=sineMode n := by
  ext θ
  refine QuotientAddGroup.induction_on θ ?_
  intro s
  change (sineReal n (s:Angle):ℂ)=_
  rw [sineReal_coe,sineMode_coe]

theorem realLift_high (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    realLift (realHigh δ ξ F t)=highSlice δ ξ F t := by
  ext θ
  refine QuotientAddGroup.induction_on θ ?_
  intro s
  change (realHigh δ ξ F t (s:Angle):ℂ)=_
  rw [realHigh_coe,highSlice_coe]

/-- Real test pairing is a genuine Bochner integral; continuity gives integrability. -/
theorem real_pairing (ψ f : C(Angle,ℝ)) :
    inner ℂ (liftL2 (realLift ψ)) (liftL2 (realLift f))=
      Complex.ofReal (∫ θ : Angle, f θ*ψ θ ∂AddCircle.haarAddCircle) := by
  rw [L2.inner_def]
  calc
    _ = ∫ θ : Angle, ((f θ*ψ θ:ℝ):ℂ) ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) AddCircle.haarAddCircle (realLift ψ),
        ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) AddCircle.haarAddCircle (realLift f)] with θ hψ hf
      rw [hψ,hf,RCLike.inner_apply]
      simp only [realLift,ContinuousMap.coe_mk,Complex.conj_ofReal,Complex.ofReal_mul]
    _ = _ := integral_ofReal

/-- The positive-frequency cosine and sine reconstruction tested against any
real continuous angular function. Both coefficients come from the same source. -/
theorem real_high_test (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (ψ : C(Angle,ℝ)) :
    HasSum (fun k : ℕ =>
      cosine δ ξ F t (k+2)*(∫ θ : Angle, cosineReal (k+2) θ*ψ θ ∂AddCircle.haarAddCircle)+
      sine δ ξ F t (k+2)*(∫ θ : Angle, sineReal (k+2) θ*ψ θ ∂AddCircle.haarAddCircle))
      (∫ θ : Angle, realHigh δ ξ F t θ*ψ θ ∂AddCircle.haarAddCircle) := by
  have H := paired_high_test δ ξ F t (liftL2 (realLift ψ))
  rw [←highSlice_toLp,←realLift_high,real_pairing] at H
  simp_rw [←realLift_cosine,←realLift_sine,real_pairing] at H
  have R := Complex.reCLM.hasSum H
  simpa only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] using R

/-- Convert normalized angular Haar integration to a full real period. -/
theorem interval_eq_haar (a : ℝ) (f : Angle → ℝ) :
    (∫ θ in a..a+2*Real.pi, f (θ:Angle))=
      (2*Real.pi)*(∫ θ : Angle, f θ ∂AddCircle.haarAddCircle) := by
  rw [AddCircle.intervalIntegral_preimage,AddCircle.integral_haarAddCircle,
    smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (by positivity : 2*Real.pi≠0),one_mul]

/-- The actual high-source pairing on any full real angular period. The integral
normalization is cancelled, so this statement is ready for a cylindrical PDE test. -/
theorem interval_high_test (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ)
    (ψ : C(Angle,ℝ)) (a : ℝ) :
    HasSum (fun k : ℕ =>
      cosine δ ξ F t (k+2)*(∫ θ in a..a+2*Real.pi,
        Real.cos (((k+2:ℕ):ℝ)*θ)*ψ (θ:Angle))+
      sine δ ξ F t (k+2)*(∫ θ in a..a+2*Real.pi,
        Real.sin (((k+2:ℕ):ℝ)*θ)*ψ (θ:Angle)))
      (∫ θ in a..a+2*Real.pi, realHigh δ ξ F t (θ:Angle)*ψ (θ:Angle)) := by
  have H := (real_high_test δ ξ F t ψ).mul_left (2*Real.pi)
  have C : HasSum (fun k : ℕ =>
      cosine δ ξ F t (k+2)*(∫ θ in a..a+2*Real.pi,
        cosineReal (k+2) (θ:Angle)*ψ (θ:Angle))+
      sine δ ξ F t (k+2)*(∫ θ in a..a+2*Real.pi,
        sineReal (k+2) (θ:Angle)*ψ (θ:Angle)))
      (∫ θ in a..a+2*Real.pi, realHigh δ ξ F t (θ:Angle)*ψ (θ:Angle)) := by
    convert H using 1
    · funext k
      rw [interval_eq_haar a (fun θ => cosineReal (k+2) θ*ψ θ),
        interval_eq_haar a (fun θ => sineReal (k+2) θ*ψ θ)]
      ring
    · exact interval_eq_haar a (fun θ => realHigh δ ξ F t θ*ψ θ)
  simpa only [cosineReal_coe,sineReal_coe,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
    Nat.cast_add,Nat.cast_ofNat] using C

end PDELibNextR11.FourierRealHigh
