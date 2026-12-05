import PDELibNextR8.Bubble.LocalFourierSource
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier reconstruction of the actual physical angular source

Original private PDELib R11 proofs, 2026. The source on each physical circle is
constructed as a continuous function on the angle quotient, rather than assumed
to be a Fourier sum. Mathlib's complete Fourier Hilbert basis reconstructs it in
L². Cosine and sine coefficients have the existing 1/π normalization; the complex
coefficients have the Haar probability 1/(2π) normalization. No pointwise Fourier
convergence of an arbitrary continuous source is asserted.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace PDELibNextR11.FourierReconstruction
open PDELibNextR8 FourierSource LocalFourierSource

abbrev Angle := AddCircle (2*Real.pi)
instance periodPositive : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev AngularL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T:=2*Real.pi))

/-- Actual physical circle point, as a well-defined function of angle modulo 2π. -/
def point (δ : ℝ) (ξ : ℂ) (t : ℝ) (θ : Angle) : ℂ :=
  ξ+((δ*Real.exp t:ℝ):ℂ)*fourier 1 θ

theorem character_coe (n : ℤ) (θ : ℝ) :
    fourier (T:=2*Real.pi) n (θ:Angle)=Complex.exp (((n:ℝ)*θ:ℝ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem point_coe (δ : ℝ) (ξ : ℂ) (t θ : ℝ) :
    point δ ξ t (θ:Angle)=circlePoint δ ξ t θ := by
  rw [point,character_coe]
  simp only [Int.cast_one,one_mul,Complex.ofReal_mul]
  unfold circlePoint
  ring

/-- The original spatial source, including the physical radial Jacobian. -/
def slice (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : C(Angle,ℂ) where
  toFun θ := (((δ*Real.exp t)^2*F (point δ ξ t θ):ℝ):ℂ)
  continuous_toFun := by unfold point; fun_prop

theorem slice_coe (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t θ : ℝ) :
    slice δ ξ F t (θ:Angle)=(((δ*Real.exp t)^2*F (circlePoint δ ξ t θ):ℝ):ℂ) := by
  change (((δ*Real.exp t)^2*F (point δ ξ t (θ:Angle)):ℝ):ℂ)=_
  rw [point_coe]

def cosine (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) : ℝ :=
  angularSource δ ξ F (fun θ => Real.cos ((n:ℝ)*θ)) t

def sine (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) : ℝ :=
  angularSource δ ξ F (fun θ => Real.sin ((n:ℝ)*θ)) t

def coefficient (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) : ℂ :=
  fourierCoeff (slice δ ξ F t) n

/-- Exact conversion between complex and both real physical coefficients. -/
theorem coefficient_eq_real (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) :
    coefficient δ ξ F t n=((cosine δ ξ F t n:ℂ)-(sine δ ξ F t n:ℂ)*Complex.I)/2 := by
  let A : ℝ → ℝ := fun θ => (δ*Real.exp t)^2*F (circlePoint δ ξ t θ)
  have hA : Continuous A := by unfold A circlePoint;fun_prop
  have hc : Continuous (fun θ => A θ*Real.cos ((n:ℝ)*θ)) := by fun_prop
  have hs : Continuous (fun θ => A θ*Real.sin ((n:ℝ)*θ)) := by fun_prop
  rw [coefficient,fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add]
  have E (θ : ℝ) : fourier (T:=2*Real.pi) (-n) (θ:Angle) • slice δ ξ F t (θ:Angle)=
      ((A θ*Real.cos ((n:ℝ)*θ):ℝ):ℂ)-((A θ*Real.sin ((n:ℝ)*θ):ℝ):ℂ)*Complex.I := by
    rw [character_coe,slice_coe]
    change Complex.exp ((((-n:ℤ):ℝ)*θ:ℝ)*Complex.I)*(A θ:ℂ)=_
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,
        Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
        Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,
        mul_zero,sub_zero,zero_sub,add_zero,zero_add,mul_one] <;> ring
  simp_rw [E]
  have Hc : IntervalIntegrable (fun θ => ((A θ*Real.cos ((n:ℝ)*θ):ℝ):ℂ)) volume 0 (2*Real.pi) :=
    (Complex.continuous_ofReal.comp hc).intervalIntegrable _ _
  have Hs : IntervalIntegrable (fun θ => ((A θ*Real.sin ((n:ℝ)*θ):ℝ):ℂ)*Complex.I) volume 0 (2*Real.pi) := by
    exact ((Complex.continuous_ofReal.comp hs).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub Hc Hs,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  change (1/(2*Real.pi)) • _ = _
  simp only [cosine,sine,angularSource,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.real_smul]
  dsimp [A]
  field_simp

theorem cosine_neg (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) :
    cosine δ ξ F t (-n)=cosine δ ξ F t n := by
  simp only [cosine,angularSource,Int.cast_neg,neg_mul,Real.cos_neg]

theorem sine_neg (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) :
    sine δ ξ F t (-n)=-sine δ ξ F t n := by
  simp only [sine,angularSource,Int.cast_neg,neg_mul,Real.sin_neg,mul_neg,
    intervalIntegral.integral_neg]

theorem sine_zero (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : sine δ ξ F t 0=0 := by
  simp [sine,angularSource]

theorem character_real (n : ℤ) (θ : ℝ) :
    fourier (T:=2*Real.pi) n (θ:Angle)=
      (Real.cos ((n:ℝ)*θ):ℂ)+(Real.sin ((n:ℝ)*θ):ℂ)*Complex.I := by
  rw [character_coe]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      mul_zero,mul_one,sub_zero,add_zero,zero_add]

/-- The actual source as an L² class; continuity on a compact circle proves membership. -/
def sourceL2 (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : AngularL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (slice δ ξ F t)

theorem sourceL2_coefficient (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (n : ℤ) :
    fourierCoeff (sourceL2 δ ξ F t) n=coefficient δ ξ F t n :=
  fourierCoeff_toLp _ n

/-- Genuine reconstruction in L², without any summability assumption on coefficients. -/
theorem source_reconstruction (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    HasSum (fun n : ℤ => coefficient δ ξ F t n • fourierLp (T:=2*Real.pi) 2 n)
      (sourceL2 δ ξ F t) := by
  simpa only [sourceL2_coefficient] using hasSum_fourier_series_L2 (sourceL2 δ ξ F t)

/-- Reconstruction after testing against any actual L² angular test. -/
theorem test_reconstruction (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (ψ : AngularL2) :
    HasSum (fun n : ℤ => coefficient δ ξ F t n *
      inner ℂ ψ (fourierLp (T:=2*Real.pi) 2 n))
      (inner ℂ ψ (sourceL2 δ ξ F t)) := by
  have H := (innerSL ℂ ψ).hasSum (source_reconstruction δ ξ F t)
  simpa only [map_smul,innerSL_apply_apply,smul_eq_mul] using H

/-- The modes removed from the high source: the mean and both first harmonics. -/
def lowIndices : Finset ℤ := {-1,0,1}

/-- The actual low-frequency projection, not an unrelated prescribed function. -/
def lowSourceL2 (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : AngularL2 :=
  ∑ n∈lowIndices, coefficient δ ξ F t n • fourierLp (T:=2*Real.pi) 2 n

def highSourceL2 (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : AngularL2 :=
  sourceL2 δ ξ F t-lowSourceL2 δ ξ F t

/-- The continuous low-frequency function removed from the actual source. -/
def lowSlice (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : C(Angle,ℂ) :=
  ∑ n∈lowIndices, coefficient δ ξ F t n • fourier n

def highSlice (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) : C(Angle,ℂ) :=
  slice δ ξ F t-lowSlice δ ξ F t

theorem lowSlice_toLp (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (lowSlice δ ξ F t)=lowSourceL2 δ ξ F t := by
  simp only [lowSlice,lowSourceL2,map_sum,map_smul,fourierLp]

theorem highSlice_toLp (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (highSlice δ ξ F t)=highSourceL2 δ ξ F t := by
  rw [highSlice,map_sub,lowSlice_toLp]
  rfl

/-- The low projection really is the physical mean plus both real first modes. -/
theorem lowSlice_real (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t θ : ℝ) :
    lowSlice δ ξ F t (θ:Angle)=
      ((cosine δ ξ F t 0/2+cosine δ ξ F t 1*Real.cos θ+
        sine δ ξ F t 1*Real.sin θ:ℝ):ℂ) := by
  simp only [lowSlice,lowIndices,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  norm_num only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
    Finset.mem_singleton,or_self,not_false_eq_true]
  simp only [coefficient_eq_real,cosine_neg,sine_neg,sine_zero,character_real,
    Int.cast_neg,Int.cast_one,Int.cast_zero,neg_one_mul,zero_mul,one_mul,
    Real.cos_neg,Real.sin_neg,Real.cos_zero,Real.sin_zero,
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem high_index_iff (n : ℤ) : n∉lowIndices ↔ n≤-2 ∨ 2≤n := by
  simp only [lowIndices,Finset.mem_insert,Finset.mem_singleton,not_or]
  omega

/-- Genuine high-source reconstruction, after removing the actual three low modes. -/
theorem high_reconstruction (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    HasSum (fun n : {n : ℤ // n∉lowIndices} =>
      coefficient δ ξ F t n • fourierLp (T:=2*Real.pi) 2 n)
      (highSourceL2 δ ξ F t) :=
  lowIndices.hasSum_iff_compl.mp (source_reconstruction δ ξ F t)

theorem high_test_reconstruction (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (ψ : AngularL2) :
    HasSum (fun n : {n : ℤ // n∉lowIndices} => coefficient δ ξ F t n *
      inner ℂ ψ (fourierLp (T:=2*Real.pi) 2 n))
      (inner ℂ ψ (highSourceL2 δ ξ F t)) := by
  simpa only [map_smul,innerSL_apply_apply,smul_eq_mul] using
    (innerSL ℂ ψ).hasSum (high_reconstruction δ ξ F t)

/-- The L² source really is the actual continuous slice, not just a formal class. -/
theorem sourceL2_ae (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    (sourceL2 δ ξ F t : Angle → ℂ)=ᵐ[AddCircle.haarAddCircle] slice δ ξ F t :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) AddCircle.haarAddCircle (slice δ ξ F t)

/-- The test pairing is the actual integral of the physical source against the test. -/
theorem physical_pairing (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) (ψ : C(Angle,ℂ)) :
    inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ψ) (sourceL2 δ ξ F t)=
      ∫ θ : Angle, conj (ψ θ)*slice δ ξ F t θ ∂AddCircle.haarAddCircle := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) AddCircle.haarAddCircle ψ,
    sourceL2_ae δ ξ F t] with θ hψ hF
  rw [hψ,hF,RCLike.inner_apply]
  ring

open PDELibNextR7.MovingProjection

/-- The slice of a domain-defined weighted source, using the already constructed local extension. -/
def domainSlice (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (t : ℝ) : C(Angle,ℂ) :=
  slice δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) t

/-- On each allowed physical circle the reconstructed source equals the original
PDE data at every angle, independently of values selected outside the domain. -/
theorem domainSlice_agrees (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (θ : ℝ) :
    domainSlice D hδ ξ S hball t (θ:Angle)=
      (((δ*Real.exp t)^2*physicalData D (δ^2) ξ S (circlePoint δ ξ t θ):ℝ):ℂ) := by
  rw [domainSlice,slice_coe]
  have H := circle_inside hδ ξ hr ht θ
  rw [extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,H⟩,
    physicalData_inside D (δ^2) ξ S (hball H)]

theorem domain_coefficient (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (n : ℤ) :
    fourierCoeff (domainSlice D hδ ξ S hball t) n=
      ((angularSource δ ξ (physicalData D (δ^2) ξ S)
        (fun θ => Real.cos ((n:ℝ)*θ)) t:ℂ)-
       (angularSource δ ξ (physicalData D (δ^2) ξ S)
        (fun θ => Real.sin ((n:ℝ)*θ)) t:ℂ)*Complex.I)/2 := by
  change coefficient δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) t n=_
  rw [coefficient_eq_real,cosine,sine,
    angular_agrees D hδ ξ S hball hr ht,angular_agrees D hδ ξ S hball hr ht]

/-- L² reconstruction for the single actual local domain source. The coefficients
are identified by `domain_coefficient` with its physical cosine/sine integrals. -/
theorem domain_reconstruction (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (t : ℝ) :
    HasSum (fun n : ℤ => fourierCoeff (domainSlice D hδ ξ S hball t) n •
      fourierLp (T:=2*Real.pi) 2 n)
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (domainSlice D hδ ξ S hball t)) :=
  source_reconstruction δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) t

/-- Actual physical-data reconstruction, with both real coefficients explicitly
in the sum; no global-continuity assumption on the totalized PDE data is used. -/
theorem physical_reconstruction (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    HasSum (fun n : ℤ =>
      (((angularSource δ ξ (physicalData D (δ^2) ξ S)
        (fun θ => Real.cos ((n:ℝ)*θ)) t:ℂ)-
       (angularSource δ ξ (physicalData D (δ^2) ξ S)
        (fun θ => Real.sin ((n:ℝ)*θ)) t:ℂ)*Complex.I)/2) •
      fourierLp (T:=2*Real.pi) 2 n)
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (domainSlice D hδ ξ S hball t)) := by
  simpa only [domain_coefficient D hδ ξ S hball hr ht] using
    domain_reconstruction D hδ ξ S hball t

end PDELibNextR11.FourierReconstruction

