module

public import PDELibNext.Elliptic.FractionalDirichlet
public import PDELibNextR3.Operators.SpectralEnergy

/-! # Square-root domain and the Dirichlet form
On arbitrary bounded open sets in dimension at least two, the order-one spectral domain
is precisely the L² image of H¹₀, with squared norm equal to the physical Dirichlet form.
在有界开集上，Dirichlet Laplacian 平方根的谱域是 H¹₀ 的函数值空间。 -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Elliptic.FractionalDirichlet
variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d)

private theorem value_injective : Function.Injective (value h hb hd) := by
  intro x y hxy
  apply (model h hb hd).equiv.symm.injective
  apply Subtype.ext
  exact H1.toL2_injective h hxy

/-- The spectral order-one domain is exactly the physical L² image of H¹₀(Ω). -/
theorem mem_Hs_one_iff (u : DomainL2 Ω) : Hs h hb hd 1 u ↔ ∃ v : H10 h, H10.toL2 h v = u := by
  let : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  let e := (model h hb hd).equiv
  rw [Hs,(poisson h hb hd).inDomain_one_iff_mem_value (value h hb hd) (fun _ => rfl)
    (value_injective h hb hd)]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨e.symm w,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨e v,show H10.toL2 h (e.symm (e v)) = _ by rw [e.symm_apply_apply]⟩

/-- The squared half-Laplacian norm of a zero-trace energy function equals its Dirichlet integral. -/
theorem norm_Hs_one_sq (u : H10 h) :
    ∃ hu : Hs h hb hd 1 (H10.toL2 h u),
      (poisson h hb hd).norm 1 (H10.toL2 h u) hu ^ 2 =
        ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i u.val x := by
  let : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  let e := (model h hb hd).equiv
  have he : value h hb hd (e u) = H10.toL2 h u := by
    change H10.toL2 h (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  have ht := (poisson h hb hd).norm_one_value (value h hb hd) (fun _ => rfl)
    (value_injective h hb hd) (e u)
  rw [he] at ht
  obtain ⟨hu,hn⟩ := ht
  exact ⟨hu,by rw [hn,← real_inner_self_eq_norm_sq]; exact (model h hb hd).form u u⟩

/-- Bilinear form representation by the square root of the physical Dirichlet Laplacian. -/
theorem inner_Hs_one_eq_form (u v : H10 h)
    (hu : Hs h hb hd 1 (H10.toL2 h u)) (hv : Hs h hb hd 1 (H10.toL2 h v)) :
    inner ℝ ((poisson h hb hd).power 1 (H10.toL2 h u) hu)
      ((poisson h hb hd).power 1 (H10.toL2 h v) hv) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x := by
  let : CompleteSpace (DirichletGradient.Energy h) := (model h hb hd).complete
  let e := (model h hb hd).equiv
  have he (w : H10 h) : value h hb hd (e w) = H10.toL2 h w := by
    change H10.toL2 h (e.symm (e w)) = _
    rw [e.symm_apply_apply]
  have hp := (poisson h hb hd).inner_one_value (value h hb hd) (fun _ => rfl)
    (value_injective h hb hd) (e u) (e v)
  simp only [he] at hp
  exact (hp hu hv).trans ((model h hb hd).form u v)

end PDELib.Elliptic.FractionalDirichlet
