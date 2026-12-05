import PDELibNextR34.Bubble.LocalHarmonicCompactness
import PDELibNextR26.Bubble.DomainPoissonCompact
import PDELibNextR25.Bubble.GeneralDomainWeakRegularity

/-!
# Actual interior compactness for bounded weak Poisson families

Original private PDELib R34 proofs by OpenAI Codex /compactness_recon_r34.
The hypotheses are the actual compact-smooth-test equation and uniform bounds
on continuous states and sources. The boundary trace need not vanish. Subtract
the proved zero-Dirichlet Poisson solver, derive harmonicity by weak uniqueness,
and combine its actual compactness with interior harmonic Arzelà–Ascoli.
No compactness, modulus, inverse representation, or derivative bound is assumed.
All inherited Mathlib, PDELib, and DifferentialGeometry author credits remain
in force. Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology Pointwise BoundedContinuousFunction
namespace PDELibNextR34.LocalWeakCompactness
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.DomainPoissonData
open PDELibNextR25.DomainPoissonOperator
open LocalHarmonicCompactness

/-- Restriction from the original domain closure to an interior set. -/
def closedRestriction (D : Domain) {K : Set ℂ} (hKD : K ⊆ D.region)
    (v : C(closure D.region,ℝ)) : C(K,ℝ) :=
  v.comp ⟨fun x => ⟨x,subset_closure (hKD x.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem closedRestriction_continuous (D : Domain) {K : Set ℂ}
    (hKD : K ⊆ D.region) : Continuous (closedRestriction D hKD) :=
  ContinuousMap.continuous_precomp _

/-- The actual weak equation makes the difference from the constructed
particular Poisson solution genuinely harmonic; no C² regularity is input. -/
theorem harmonic_remainder (D : Domain) (f : C(closure D.region,ℝ))
    {u : ℂ → ℝ} (hu : ContinuousOn u (closure D.region))
    (hw : SmoothWeakOn D.region u (fun _ => 0) (fun x => -source D f x)) :
    HarmonicContOnCl (u - (field D f : ℂ → ℝ)) D.region := by
  apply PDELibNextR25.GeneralDomainWeakRegularity.harmonic_regular D
    (hu.sub (field D f).continuous.continuousOn)
  exact PDELibNextR25.GeneralDomainWeakIdentification.weak_sub D.isOpen
    (hu.mono subset_closure) (field D f).continuous.continuousOn hw (field_smooth_weak D f)

/-- Compactness on an arbitrary compact interior set, for continuous bounded
weak solutions with continuous bounded sources and unrestricted outer traces. -/
theorem compact_closure_range (D : Domain) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D.region) {ι : Type*} (u : ι → ℂ → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (closure D.region))
    (f : ι → C(closure D.region,ℝ))
    (hw : ∀ i, SmoothWeakOn D.region (u i) (fun _ => 0) (fun x => -source D (f i) x))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ i x, x ∈ closure D.region → |u i x| ≤ A)
    (hf : ∀ i, ‖f i‖ ≤ B) :
    IsCompact (closure (range (fun i => onSet D hKD (u i) (hu i)))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let v : ι → ℂ → ℝ := fun i => u i - (field D (f i) : ℂ → ℝ)
  have hv (i : ι) : HarmonicContOnCl (v i) D.region := harmonic_remainder D (f i) (hu i) (hw i)
  have hvb (i : ι) (x : ℂ) (hx : x ∈ closure D.region) :
      |v i x| ≤ A + ‖ambientPoisson D‖*B := by
    change ‖u i x - field D (f i) x‖ ≤ _
    calc
      ‖u i x-field D (f i) x‖ ≤ ‖u i x‖+‖field D (f i) x‖ := norm_sub_le _ _
      _ ≤ A+‖field D (f i)‖ := add_le_add (hb i x hx) ((field D (f i)).norm_coe_le_norm x)
      _ ≤ A+‖ambientPoisson D‖*‖f i‖ := add_le_add_right ((ambientPoisson D).le_opNorm (f i)) A
      _ ≤ A+‖ambientPoisson D‖*B := by gcongr; exact hf i
  let H := closure (range (fun i => onSet D hKD (v i) (hv i).2))
  have hH : IsCompact H := LocalHarmonicCompactness.compact_closure_range D hK hKD v hv
    (by positivity : 0 ≤ A+‖ambientPoisson D‖*B) hvb
  let P := closedRestriction D hKD '' closure (poisson D '' closedBall (0 : C(closure D.region,ℝ)) B)
  have hP : IsCompact P := (PDELibNextR26.DomainPoissonCompact.compact_closure_image_bounded D
    (Metric.isBounded_closedBall (x := (0 : C(closure D.region,ℝ))) (r := B))).image
      (closedRestriction_continuous D hKD)
  apply (hP.add hH).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hP.add hH).isClosed
  rintro g ⟨i,rfl⟩
  refine ⟨closedRestriction D hKD (poisson D (f i)), ?_, onSet D hKD (v i) (hv i).2,
    subset_closure (mem_range_self i), ?_⟩
  · exact ⟨poisson D (f i),subset_closure ⟨f i,by simpa only [mem_closedBall,dist_zero_right] using hf i,rfl⟩,rfl⟩
  · ext x
    change field D (f i) x + (u i x-field D (f i) x) = u i x
    ring

/-- An actual uniformly convergent interior subsequence, extracted from the
weak PDE and bounds rather than passed as an assumption. -/
theorem solution_subsequence (D : Domain) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D.region) (u : ℕ → ℂ → ℝ)
    (hu : ∀ n, ContinuousOn (u n) (closure D.region))
    (f : ℕ → C(closure D.region,ℝ))
    (hw : ∀ n, SmoothWeakOn D.region (u n) (fun _ => 0) (fun x => -source D (f n) x))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ n x, x ∈ closure D.region → |u n x| ≤ A)
    (hf : ∀ n, ‖f n‖ ≤ B) :
    ∃v : C(K,ℝ), ∃φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => onSet D hKD (u (φ n)) (hu (φ n))) atTop (𝓝 v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨v,_,φ,hφ,hconv⟩ := (compact_closure_range D hK hKD u hu f hw hA hB hb hf).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨v,φ,hφ,hconv⟩

end PDELibNextR34.LocalWeakCompactness
