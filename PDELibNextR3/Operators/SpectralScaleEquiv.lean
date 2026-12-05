module

public import PDELibNext.Operators.SpectralPowerDomain

/-! # Onto spectral powers on nonnegative-order domains
For s ≥ 0, the natural spectral norm identifies the full domain linearly and isometrically
with H. This is a statement about the spectral norm supplied by `domainNorm`.
正阶定义域在其谱范数下与数据空间线性等距，逆映射为负阶谱幂。 -/
@[expose] public noncomputable section
namespace PDELib.Operators.SpectralPowers.PositiveInverse
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : PositiveInverse H)

/-- The inverse of the order-s power at nonnegative order is the everywhere-defined
negative-order power. -/
theorem rightInverse_negative {s : ℝ} (hs : 0 ≤ s) (u : H) :
    ∃ h : T.InDomain s (T.power (-s) u (T.inDomain_of_nonpos (neg_nonpos.mpr hs) u)),
      T.power s (T.power (-s) u (T.inDomain_of_nonpos (neg_nonpos.mpr hs) u)) h = u := by
  let hn := T.inDomain_of_nonpos (neg_nonpos.mpr hs) u
  have hz : T.InDomain (s + -s) u := by simpa using T.inDomain_zero u
  refine ⟨(T.inDomain_power_iff s (-s) u hn).mpr hz,?_⟩
  have he := T.power_add s (-s) u hn hz
  simpa [T.power_zero] using he

/-- The positive-order spectral domain is bijective with H under its canonical power. -/
theorem operator_bijective {s : ℝ} (hs : 0 ≤ s) : Function.Bijective (T.operator s) := by
  refine ⟨T.operator_injective s,fun u => ?_⟩
  obtain ⟨h,he⟩ := T.rightInverse_negative hs u
  exact ⟨⟨_,h⟩,he⟩

/-- A linear presentation of the full homogeneous Hilbert norm for s ≥ 0. -/
def hilbertEquiv (s : ℝ) (hs : 0 ≤ s) : T.domain s ≃ₗ[ℝ] H :=
  LinearEquiv.ofBijective (T.operator s) (T.operator_bijective hs)

theorem hilbertEquiv_norm (s : ℝ) (hs : 0 ≤ s) (u : T.domain s) :
    ‖T.hilbertEquiv s hs u‖ = T.domainNorm s u := rfl

end PDELib.Operators.SpectralPowers.PositiveInverse
