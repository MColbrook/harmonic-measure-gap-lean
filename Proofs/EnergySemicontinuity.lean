module

public import RieszTransport

@[expose] public section


/-! Lower semicontinuity for the actual normalized kernel energy on a compact support. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

theorem weightedRieszEnergy_eq_iSup (c : ℝ≥0∞) (q : ℕ) (μ : Measure α) :
    weightedRieszEnergy c q μ =
      ⨆ n : ℕ, c * ∫⁻ z : α × α, (truncatedKernel q n z : ℝ≥0∞) ∂(μ.prod μ) := by
  rw [weightedRieszEnergy_eq, rieszEnergy_eq_iSup, ENNReal.mul_iSup]

theorem lowerSemicontinuous_weightedRieszEnergy [CompactSpace α]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (q : ℕ) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure α =>
      weightedRieszEnergy c q (μ : Measure α)) := by
  have heq : (fun μ : ProbabilityMeasure α => weightedRieszEnergy c q (μ : Measure α)) =
      (fun μ : ProbabilityMeasure α => ⨆ n : ℕ, c *
        ∫⁻ z : α × α, (truncatedKernel q n z : ℝ≥0∞) ∂((μ : Measure α).prod μ)) :=
    funext (fun μ : ProbabilityMeasure α => weightedRieszEnergy_eq_iSup c q (μ : Measure α))
  rw [heq]
  exact lowerSemicontinuous_iSup (fun n =>
    ((ENNReal.continuous_const_mul hc).comp
      (continuous_truncatedEnergy (α := α) q n)).lowerSemicontinuous)

theorem lowerSemicontinuous_ambient_newtonianEnergy (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure K =>
      newtonianEnergy d (Measure.map (Subtype.val : K → Euclidean d) (μ : Measure K))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hiso : Isometry (Subtype.val : K → Euclidean d) := fun _ _ => rfl
  have heq : (fun μ : ProbabilityMeasure K =>
      newtonianEnergy d (Measure.map (Subtype.val : K → Euclidean d) (μ : Measure K))) =
      (fun μ : ProbabilityMeasure K =>
        weightedRieszEnergy (newtonianCoefficient d) (d - 2) (μ : Measure K)) := by
    funext μ
    exact weightedRieszEnergy_map_isometry (newtonianCoefficient d) (d - 2) _ hiso μ
  rw [heq]
  exact lowerSemicontinuous_weightedRieszEnergy (newtonianCoefficient d)
    (newtonianCoefficient_ne_top d hd) (d - 2)

end HarmonicMeasure.Potential


