module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section


/-!
Genuine inverse-distance energy and compact minimizing probabilities.
The Newtonian dimensional constant is deliberately not incorporated yet.
Mathlib reuse: Prokhorov compactness, probability-product continuity,
continuous test-function integration, and monotone convergence.
This file contains no assumed equilibrium-measure properties.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

/-- Unscaled inverse-power kernel, with the correct infinite diagonal for q > 0. -/
def rieszKernel (q : ℕ) (x y : α) : ℝ≥0∞ :=
  (edist x y ^ q)⁻¹

/-- The actual nonnegative product-measure energy, allowing infinity. -/
def rieszEnergy (q : ℕ) (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ z : α × α, rieszKernel q z.1 z.2 ∂(μ.prod μ)

theorem rieszKernel_continuous (q : ℕ) :
    Continuous (fun z : α × α => rieszKernel q z.1 z.2) := by
  exact ((ENNReal.continuous_pow q).comp continuous_edist).fun_inv

@[simp] theorem rieszKernel_self (q : ℕ) (hq : 0 < q) (x : α) :
    rieszKernel q x x = ∞ := by
  simp [rieszKernel, Nat.ne_of_gt hq]

theorem rieszKernel_symm (q : ℕ) (x y : α) :
    rieszKernel q x y = rieszKernel q y x := by
  simp only [rieszKernel, edist_comm]

/-- A finite continuous truncation of the extended-real singular kernel. -/
def truncatedKernel (q n : ℕ) : C(α × α, NNReal) where
  toFun z := (min (n : ℝ≥0∞) (rieszKernel q z.1 z.2)).toNNReal
  continuous_toFun := by
    apply ENNReal.continuousOn_toNNReal.comp_continuous
      (continuous_const.min (rieszKernel_continuous q))
    intro z
    exact ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (by simp))

@[simp] theorem coe_truncatedKernel (q n : ℕ) (z : α × α) :
    (truncatedKernel q n z : ℝ≥0∞) = min (n : ℝ≥0∞) (rieszKernel q z.1 z.2) := by
  exact ENNReal.coe_toNNReal (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (by simp)))

theorem iSup_truncatedKernel (q : ℕ) (z : α × α) :
    (⨆ n : ℕ, (truncatedKernel q n z : ℝ≥0∞)) = rieszKernel q z.1 z.2 := by
  simp only [coe_truncatedKernel]
  change (⨆ n : ℕ, (n : ℝ≥0∞) ⊓ rieszKernel q z.1 z.2) = _
  rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]

theorem truncatedKernel_mono (q : ℕ) :
    Monotone (fun n : ℕ => fun z : α × α => (truncatedKernel q n z : ℝ≥0∞)) := by
  intro i j hij z
  simp only [coe_truncatedKernel]
  exact min_le_min_right _ (by exact_mod_cast hij)

theorem rieszEnergy_eq_iSup (q : ℕ) (μ : Measure α) :
    rieszEnergy q μ = ⨆ n : ℕ, ∫⁻ z : α × α, (truncatedKernel q n z : ℝ≥0∞) ∂(μ.prod μ) := by
  simpa only [rieszEnergy, iSup_truncatedKernel] using
    (lintegral_iSup (μ := μ.prod μ)
      (fun n => (truncatedKernel q n).continuous.measurable.coe_nnreal_ennreal)
      (truncatedKernel_mono q))

/-- Minimum energy is the literal infimum over actual probability measures. -/
def minimumRieszEnergy (q : ℕ) : ℝ≥0∞ :=
  ⨅ μ : ProbabilityMeasure α, rieszEnergy q (μ : Measure α)

/-- Unscaled Riesz capacity; no Laplacian normalization is claimed here. -/
def rieszCapacity (q : ℕ) : ℝ≥0∞ :=
  (minimumRieszEnergy (α := α) q)⁻¹

section Compact

variable [CompactSpace α]

theorem continuous_truncatedEnergy (q n : ℕ) :
    Continuous (fun μ : ProbabilityMeasure α =>
      ∫⁻ z : α × α, (truncatedKernel q n z : ℝ≥0∞) ∂((μ : Measure α).prod μ)) := by
  simpa only [Function.comp_def, id_eq, ProbabilityMeasure.toMeasure_prod] using
    (ProbabilityMeasure.continuous_lintegral_continuousMap (truncatedKernel (α := α) q n)).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

theorem lowerSemicontinuous_rieszEnergy (q : ℕ) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure α => rieszEnergy q (μ : Measure α)) := by
  have heq : (fun μ : ProbabilityMeasure α => rieszEnergy q (μ : Measure α)) =
      (fun μ : ProbabilityMeasure α => ⨆ n : ℕ, ∫⁻ z : α × α, (truncatedKernel q n z : ℝ≥0∞) ∂((μ : Measure α).prod μ)) :=
    funext (fun μ : ProbabilityMeasure α => rieszEnergy_eq_iSup (α := α) q (μ : Measure α))
  rw [heq]
  exact lowerSemicontinuous_iSup (fun n => (continuous_truncatedEnergy q n).lowerSemicontinuous)

/-- The compactness and semicontinuity argument constructs an actual minimizer. -/
theorem exists_riesz_minimizer [Nonempty α] (q : ℕ) :
    ∃ μ : ProbabilityMeasure α, ∀ ν : ProbabilityMeasure α,
      rieszEnergy q (μ : Measure α) ≤ rieszEnergy q (ν : Measure α) := by
  letI : Nonempty (ProbabilityMeasure α) :=
    ⟨⟨Measure.dirac (Classical.arbitrary α), inferInstance⟩⟩
  obtain ⟨μ, _, hμ⟩ := LowerSemicontinuousOn.exists_isMinOn
    (f := fun μ : ProbabilityMeasure α => rieszEnergy q (μ : Measure α))
    (s := (univ : Set (ProbabilityMeasure α)))
    ⟨Classical.arbitrary (ProbabilityMeasure α), mem_univ _⟩ isCompact_univ
    ((lowerSemicontinuous_rieszEnergy (α := α) q).lowerSemicontinuousOn univ)
  exact ⟨μ, fun ν => hμ (mem_univ ν)⟩

theorem exists_riesz_minimum [Nonempty α] (q : ℕ) :
    ∃ μ : ProbabilityMeasure α,
      rieszEnergy q (μ : Measure α) = minimumRieszEnergy (α := α) q := by
  obtain ⟨μ, hμ⟩ := exists_riesz_minimizer (α := α) q
  refine ⟨μ, le_antisymm ?_ (iInf_le _ μ)⟩
  exact le_iInf hμ

end Compact

end HarmonicMeasure.Potential

