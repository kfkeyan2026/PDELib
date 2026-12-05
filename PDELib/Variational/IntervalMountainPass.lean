module

public import PDELib.Variational.PowerMountainPass

/-! The abstract fixed-endpoint mountain-pass theorem on the real line.
No growth assumption at infinity or compactness hypothesis on a family of
functionals is needed: continuous paths cover the interval between endpoints. 
对实区间上具有两端低能垒结构的可微泛函证明路径极小极大值为临界值。
-/
@[expose] public section
noncomputable section
open Set
namespace PDELib.Variational.MountainPass

def fixedPathPeaks {E : Type*} [TopologicalSpace E] (J : E → ℝ) (a b : E) : Set ℝ :=
  {c | ∃ γ : C(unitInterval,E), γ 0 = a ∧ γ 1 = b ∧ c = sSup (Set.range fun t => J (γ t))}

/-- For a differentiable scalar functional, a value strictly above both
endpoint energies forces an interior critical point at the path minimax. -/
theorem interval_mountain_pass (J : ℝ → ℝ) (hJ : Differentiable ℝ J)
    {a s b : ℝ} (hs : s ∈ Ioo a b) (hleft : J a < J s) (hright : J b < J s) :
    ∃ x ∈ Ioo a b, HasDerivAt J 0 x ∧ J s ≤ J x ∧
      IsLeast (fixedPathPeaks J a b) (J x) := by
  have hab : a ≤ b := (hs.1.trans hs.2).le
  obtain ⟨x,hx,hM⟩ := isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.mpr hab⟩ hJ.continuous.continuousOn
  have hMx : J s ≤ J x := hM ⟨hs.1.le, hs.2.le⟩
  have hx' : x ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx.1 (fun h => by subst x; linarith),
     lt_of_le_of_ne hx.2 (fun h => by subst x; linarith)⟩
  have hnear : IsLocalMax J x := hM.isLocalMax (Icc_mem_nhds hx'.1 hx'.2)
  refine ⟨x, hx', hnear.deriv_eq_zero ▸ (hJ x).hasDerivAt, hMx, ?_⟩
  have lower {c : ℝ} (hc : c ∈ fixedPathPeaks J a b) : J x ≤ c := by
    obtain ⟨γ,h₀,h₁,rfl⟩ := hc
    obtain ⟨t,ht⟩ := intermediate_value_univ (0:unitInterval) 1 γ.continuous (h₀ ▸ h₁ ▸ hx)
    exact le_csSup (isCompact_range (hJ.continuous.comp γ.continuous)).bddAbove ⟨t, congrArg J ht⟩
  refine ⟨?_, fun _ hc => lower hc⟩
  let γ : C(unitInterval,ℝ) := ⟨fun t => a + (t:ℝ)*(b-a),
    continuous_const.add (continuous_subtype_val.mul continuous_const)⟩
  have hγ0 : γ 0 = a := by change a+0*(b-a)=a; ring
  have hγ1 : γ 1 = b := by change a+1*(b-a)=b; ring
  let c := sSup (Set.range fun t => J (γ t))
  have hc : c ∈ fixedPathPeaks J a b := ⟨γ,hγ0,hγ1,rfl⟩
  have hupper : c ≤ J x := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    apply hM
    change a ≤ a + (t:ℝ)*(b-a) ∧ a+(t:ℝ)*(b-a) ≤ b
    exact ⟨by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hab)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hab)]⟩
  exact (le_antisymm hupper (lower hc)) ▸ hc

end PDELib.Variational.MountainPass
