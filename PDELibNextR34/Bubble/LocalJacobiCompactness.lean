import PDELibNextR34.Bubble.LocalWeakEquicontinuity

/-!
# Local compactness from the actual weak Jacobi equation

Original private PDELib R34 proofs by OpenAI Codex /compactness_recon_r34.
The actual equation Δu + Vu = F is converted, with justified integrability,
to the actual Poisson source uV-F. Uniform bounds on states, potentials and
forcing then give a derived interior modulus and compact closure, without
any derivative, trace, compactness, or inverse premise. All inherited author
credits remain in force. Personal research use only; no external distribution.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR34.LocalJacobiCompactness
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.DomainPoissonData
open LocalHarmonicCompactness

/-- The physical Poisson load associated with Δu + Vu = F. -/
def load (D : Domain) (u V F : ℂ → ℝ)
    (hu : ContinuousOn u (closure D.region))
    (hV : ContinuousOn V (closure D.region))
    (hF : ContinuousOn F (closure D.region)) : C(closure D.region,ℝ) :=
  ⟨fun x => u x*V x-F x, ((hu.mul hV).sub hF).domRestrict⟩

@[simp] theorem load_apply (D : Domain) (u V F : ℂ → ℝ)
    (hu : ContinuousOn u (closure D.region))
    (hV : ContinuousOn V (closure D.region))
    (hF : ContinuousOn F (closure D.region)) (x : closure D.region) :
    load D u V F hu hV hF x=u x*V x-F x := rfl

/-- Conversion uses the actual weak Jacobi identity and proves all pairings
integrable from local continuity and the compact test support. -/
theorem poisson_equation (D : Domain) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region))
    (hV : ContinuousOn V (closure D.region))
    (hF : ContinuousOn F (closure D.region))
    (hw : C2WeakOn D.region u V F) :
    SmoothWeakOn D.region u (fun _ => 0)
      (fun x => -source D (load D u V F hu hV hF) x) := by
  intro φ hφ hc hs
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hprod := pairing_integrable D.isOpen
    ((hu.mono subset_closure).mul (hV.mono subset_closure)) hφ.continuous hc hs
  change Integrable (fun x => (u x*V x)*φ x) at hprod
  have hforce := pairing_integrable D.isOpen (hF.mono subset_closure) hφ.continuous hc hs
  have H := hw φ hφ2 hc hs
  rw [adjoint_pairing_eq D.isOpen (hu.mono subset_closure)
    (hV.mono subset_closure) hφ2 hc hs] at H
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero]
  calc
    (∫ x : ℂ,u x*Laplacian.laplacian φ x) =
        (∫ x : ℂ,F x*φ x)-(∫ x : ℂ,(u x*V x)*φ x) := by linarith
    _ = ∫ x : ℂ,(F x-u x*V x)*φ x := by
      rw [← integral_sub hforce hprod]
      congr 1
      funext x
      ring
    _ = ∫ x : ℂ,(-source D (load D u V F hu hV hF) x)*φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ tsupport φ
      · rw [show source D (load D u V F hu hV hF) x=u x*V x-F x from
          source_apply D (load D u V F hu hV hF) ⟨x,subset_closure (hs hx)⟩]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp

/-- The physical source estimate is derived, not supplied separately. -/
theorem load_norm_le (D : Domain) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region))
    (hV : ContinuousOn V (closure D.region))
    (hF : ContinuousOn F (closure D.region))
    {A C B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ x∈closure D.region,|u x| ≤ A)
    (hVb : ∀ x∈closure D.region,|V x| ≤ C)
    (hFb : ∀ x∈closure D.region,|F x| ≤ B) :
    ‖load D u V F hu hV hF‖ ≤ A*C+B := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ A*C+B)).mpr
  intro x
  change ‖u x*V x-F x‖ ≤ _
  calc
    ‖u x*V x-F x‖ ≤ ‖u x*V x‖+‖F x‖ := norm_sub_le _ _
    _ = |u x| * |V x| + |F x| := by simp only [norm_mul,Real.norm_eq_abs]
    _ ≤ A*C+B := add_le_add
      (mul_le_mul (hb x x.property) (hVb x x.property) (abs_nonneg _) hA) (hFb x x.property)

/-- The actual bounded weak Jacobi PDE implies compact closure on each compact
interior set. The potential and source families need not be equicontinuous. -/
theorem compact_closure_range (D : Domain) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D.region) {ι : Type*} (u V F : ι → ℂ → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (closure D.region))
    (hV : ∀ i, ContinuousOn (V i) (closure D.region))
    (hF : ∀ i, ContinuousOn (F i) (closure D.region))
    (hw : ∀ i, C2WeakOn D.region (u i) (V i) (F i))
    {A C B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ i x, x∈closure D.region → |u i x| ≤ A)
    (hVb : ∀ i x, x∈closure D.region → |V i x| ≤ C)
    (hFb : ∀ i x, x∈closure D.region → |F i x| ≤ B) :
    IsCompact (closure (range (fun i => onSet D hKD (u i) (hu i)))) :=
  LocalWeakCompactness.compact_closure_range D hK hKD u hu
    (fun i => load D (u i) (V i) (F i) (hu i) (hV i) (hF i))
    (fun i => poisson_equation D (hu i) (hV i) (hF i) (hw i)) hA (by positivity) hb
    (fun i => load_norm_le D (hu i) (hV i) (hF i) hA hC hB (hb i) (hVb i) (hFb i))

/-- A common interior modulus follows from the actual Jacobi equation. -/
theorem equicontinuous (D : Domain) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D.region) {ι : Type*} (u V F : ι → ℂ → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (closure D.region))
    (hV : ∀ i, ContinuousOn (V i) (closure D.region))
    (hF : ∀ i, ContinuousOn (F i) (closure D.region))
    (hw : ∀ i, C2WeakOn D.region (u i) (V i) (F i))
    {A C B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ i x, x∈closure D.region → |u i x| ≤ A)
    (hVb : ∀ i x, x∈closure D.region → |V i x| ≤ C)
    (hFb : ∀ i x, x∈closure D.region → |F i x| ≤ B) :
    Equicontinuous (fun i (x : K) => u i x) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact LocalWeakEquicontinuity.equicontinuous_of_compact_closure
    (fun i => onSet D hKD (u i) (hu i))
    (compact_closure_range D hK hKD u V F hu hV hF hw hA hC hB hb hVb hFb)

end PDELibNextR34.LocalJacobiCompactness
