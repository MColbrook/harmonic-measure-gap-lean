module

public import FluxFunctional
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section


/-!
# The finite Riesz measure of a positive bounded functional on `C₀`

The measure is Mathlib's actual `RealRMK.rieszMeasure`, not a structure whose
fields postulate a representation.  The compact-cutoff mass argument follows
the corresponding argument in Scott Armstrong's Apache-2.0
`MarkovProcess/Kernel/PositiveC0OperatorMass.lean`, pin
`2486404169c10c774164626503aba4ed7c1f0da5`, generalized from contractions to an
arbitrary finite bound.  Representation itself is Mathlib's Riesz--Markov--
Kakutani theorem (Yoh Tanimoto and Oliver Butterley).
-/

noncomputable section
open Set CompactlySupported MeasureTheory
open scoped ZeroAtInfty ENNReal

namespace HarmonicMeasure.Potential

variable {X : Type*} [TopologicalSpace X]

/-- The canonical linear inclusion of compactly supported continuous maps. -/
def compactToC0 : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ) where
  toFun f := f
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

@[simp] theorem compactToC0_apply (f : C_c(X, ℝ)) (x : X) : compactToC0 f x = f x := rfl

/-- Restriction of a genuinely positive `C₀` functional to compact support. -/
def positiveCompactFunctional (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (G.toLinearMap.comp compactToC0)
    (fun f hf => hG (compactToC0 f) (fun x => hf x))

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The actual Riesz--Markov measure of a positive bounded functional. -/
def positiveC0Measure (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) : Measure X :=
  RealRMK.rieszMeasure (positiveCompactFunctional G hG)

instance regular_positiveC0Measure (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) :
    (positiveC0Measure G hG).Regular :=
  RealRMK.regular_rieszMeasure (positiveCompactFunctional G hG)

instance finiteOnCompacts_positiveC0Measure (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) :
    IsFiniteMeasureOnCompacts (positiveC0Measure G hG) := by
  unfold positiveC0Measure
  infer_instance

@[simp] theorem integral_positiveC0Measure (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) (f : C_c(X, ℝ)) :
    ∫ x, f x ∂positiveC0Measure G hG = G (compactToC0 f) := by
  exact RealRMK.integral_rieszMeasure (positiveCompactFunctional G hG) f

theorem positiveC0Measure_compact_le (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ‖G‖ ≤ M) {K : Set X} (hK : IsCompact K) :
    positiveC0Measure G hG K ≤ ENNReal.ofReal M := by
  obtain ⟨f, hfK, hfc, _hfs, hf⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let g : C_c(X, ℝ) := ⟨f, hasCompactSupport_def.mpr hfc⟩
  have hn : ‖compactToC0 g‖ ≤ 1 := by
    apply c0_norm_le zero_le_one
    intro x
    change ‖f x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2
  have hval : G (compactToC0 g) ≤ M := by
    calc
      G (compactToC0 g) ≤ ‖G (compactToC0 g)‖ := le_abs_self _
      _ ≤ ‖G‖ * ‖compactToC0 g‖ := G.le_opNorm _
      _ ≤ M * 1 := mul_le_mul hbound hn (norm_nonneg _) hM
      _ = M := mul_one M
  calc
    positiveC0Measure G hG K ≤ ENNReal.ofReal (G (compactToC0 g)) := by
      apply RealRMK.rieszMeasure_le_of_eq_one (positiveCompactFunctional G hG)
        (fun x => (hf x).1) hK
      intro x hx
      exact hfK hx
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hval

theorem positiveC0Measure_univ_le (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ‖G‖ ≤ M) :
    positiveC0Measure G hG univ ≤ ENNReal.ofReal M := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  exact positiveC0Measure_compact_le G hG hM hbound hK

theorem isFiniteMeasure_positiveC0Measure (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ‖G‖ ≤ M) :
    IsFiniteMeasure (positiveC0Measure G hG) :=
  ⟨(positiveC0Measure_univ_le G hG hM hbound).trans_lt ENNReal.ofReal_lt_top⟩

/-- A compact positive contraction attaining the bound certifies exact total mass. -/
theorem positiveC0Measure_univ_eq (G : C₀(X, ℝ) →L[ℝ] ℝ)
    (hG : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ‖G‖ ≤ M) (η : C_c(X, ℝ))
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hmass : G (compactToC0 η) = M) :
    positiveC0Measure G hG univ = ENNReal.ofReal M := by
  apply le_antisymm (positiveC0Measure_univ_le G hG hM hbound)
  have h := RealRMK.le_rieszMeasure_tsupport_subset
    (positiveCompactFunctional G hG) hη (subset_univ (tsupport η))
  change ENNReal.ofReal (G (compactToC0 η)) ≤ positiveC0Measure G hG univ at h
  rwa [hmass] at h

end HarmonicMeasure.Potential

