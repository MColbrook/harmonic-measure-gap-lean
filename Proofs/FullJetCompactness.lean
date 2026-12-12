module

public import LocalFamilyCompactness
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


/-! Genuine C2-jet compactness from actual third-derivative bounds. The
jet contains the function and its actual first and second Frechet derivatives,
and Arzela-Ascoli receives proved equicontinuity, not a compactness premise. -/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FullC2Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ))

def actualC2Jet (f : E → ℝ) (x : E) : FullC2Jet E :=
  (f x,(fderiv ℝ f x,fderiv ℝ (fderiv ℝ f) x))

theorem actualC2Jet_hasFDerivAt (f : E → ℝ) (x : E) (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (actualC2Jet f)
      ((fderiv ℝ f x).prod ((fderiv ℝ (fderiv ℝ f) x).prod
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x))) x := by
  have h₀ := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h₁ : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := h₁.fderiv_right (by norm_num)
  exact h₀.prodMk ((h₁.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (h₂.differentiableAt (by norm_num)).hasFDerivAt)

theorem actualC2Jet_continuousOn (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 3 f U) : ContinuousOn (actualC2Jet f) U :=
  fun x hx => (actualC2Jet_hasFDerivAt f x ((hf x hx).contDiffAt (hU.mem_nhds hx))).continuousAt.continuousWithinAt

theorem nested_derivative_norms_le_of_iterated (f : E → ℝ) (x : E) (B : ℝ)
    (hB : ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n f x‖≤B) :
    ‖f x‖≤B ∧ ‖fderiv ℝ f x‖≤B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖≤B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖≤B := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hB 0 (by norm_num)
  · simpa only [norm_iteratedFDeriv_one] using hB 1 (by norm_num)
  · have h := hB 2 (by norm_num)
    rwa [show (2 : ℕ)=1+1 by rfl,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  · have h := hB 3 (by norm_num)
    rwa [show (3 : ℕ)=2+1 by rfl,←norm_iteratedFDeriv_fderiv,
      show (2 : ℕ)=1+1 by rfl,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h

theorem actual_C3_secondJet_compact_closure [FiniteDimensional ℝ E] {ι : Type*}
    (f : ι → E → ℝ) (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ∀ i,ContDiffOn ℝ 3 (f i) U) (B : ℝ) (hB : 0≤B)
    (hbound : ∀ i x,x∈U → ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (f i) x‖≤B) :
    IsCompact (closure (range (fun i => compactRestriction K hK (actualC2Jet (f i))
      ((actualC2Jet_continuousOn (f i) U hU (hf i)).mono hKU)))) := by
  have hjet (i : ι) (x : E) (hx : x∈U) :=
    actualC2Jet_hasFDerivAt (f i) x ((hf i x hx).contDiffAt (hU.mem_nhds hx))
  have hDiff (i : ι) : DifferentiableOn ℝ (actualC2Jet (f i)) U :=
    fun x hx => (hjet i x hx).differentiableAt.differentiableWithinAt
  have hD (i : ι) (x : E) (hx : x∈U) : ‖fderiv ℝ (actualC2Jet (f i)) x‖≤B := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := nested_derivative_norms_le_of_iterated (f i) x B (hbound i x hx)
    rw [(hjet i x hx).fderiv]
    simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le h₁ (max_le h₂ h₃)
  have hVal (i : ι) (x : E) (hx : x∈K) : ‖actualC2Jet (f i) x‖≤B := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := nested_derivative_norms_le_of_iterated (f i) x B (hbound i x (hKU hx))
    simp only [actualC2Jet,Prod.norm_def]
    exact max_le h₀ (max_le h₁ h₂)
  exact restricted_family_compact_closure (fun i => actualC2Jet (f i)) U K hU hK hKU hDiff
    B B hB hD hVal

end HarmonicMeasure.Annular
