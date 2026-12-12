module

public import RieszMass
public import CapacityFoundation

@[expose] public section


/-!
The explicit Newtonian dimensional factor and actual scaled inverse-kernel energy.
The coefficient is 1 / ((d-2)*d*volume(unitBall)), as in the manuscript.
The distributional identity -Delta Phi = delta_0 is NOT asserted in this file.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def newtonianCoefficient (d : ℕ) : ℝ≥0∞ :=
  (((d - 2 : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞) *
    volume (Metric.ball (0 : Euclidean d) 1))⁻¹

theorem unitBall_volume_pos (d : ℕ) :
    0 < volume (Metric.ball (0 : Euclidean d) 1) :=
  IsOpen.measure_pos volume Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩

theorem unitBall_volume_ne_top (d : ℕ) :
    volume (Metric.ball (0 : Euclidean d) 1) ≠ ∞ := by
  exact ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : Euclidean d) 1).measure_lt_top)

theorem newtonianCoefficient_pos (d : ℕ) :
    0 < newtonianCoefficient d := by
  apply pos_iff_ne_zero.mpr
  apply ENNReal.inv_ne_zero.mpr
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (unitBall_volume_ne_top d)

theorem newtonianCoefficient_ne_top (d : ℕ) (hd : 3 ≤ d) :
    newtonianCoefficient d ≠ ∞ := by
  apply ENNReal.inv_ne_top.mpr
  have hd0 : d ≠ 0 := by omega
  have hq0 : d - 2 ≠ 0 := by omega
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hq0) (by exact_mod_cast hd0))
    (unitBall_volume_pos d).ne'

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

def weightedRieszKernel (c : ℝ≥0∞) (q : ℕ) (x y : α) : ℝ≥0∞ :=
  c * rieszKernel q x y

def weightedRieszEnergy (c : ℝ≥0∞) (q : ℕ) (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ z : α × α, weightedRieszKernel c q z.1 z.2 ∂(μ.prod μ)

theorem weightedRieszEnergy_eq (c : ℝ≥0∞) (q : ℕ) (μ : Measure α) :
    weightedRieszEnergy c q μ = c * rieszEnergy q μ :=
  lintegral_const_mul c (rieszKernel_continuous (α := α) q).measurable

theorem weightedRieszEnergy_smul (c a : ℝ≥0∞) (q : ℕ) (μ : Measure α) [SFinite μ] :
    weightedRieszEnergy c q (a • μ) = a ^ 2 * weightedRieszEnergy c q μ := by
  rw [weightedRieszEnergy_eq, rieszEnergy_smul, weightedRieszEnergy_eq]
  ac_rfl

def minimumWeightedRieszEnergy (c : ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  ⨅ μ : ProbabilityMeasure α, weightedRieszEnergy c q (μ : Measure α)

def weightedRieszCapacity (c : ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  (minimumWeightedRieszEnergy (α := α) c q)⁻¹

section Compact

variable [CompactSpace α] [Nonempty α]

theorem minimumWeightedRieszEnergy_eq (c : ℝ≥0∞) (q : ℕ) :
    minimumWeightedRieszEnergy (α := α) c q = c * minimumRieszEnergy (α := α) q := by
  apply le_antisymm
  · calc
      minimumWeightedRieszEnergy (α := α) c q ≤
          weightedRieszEnergy c q (rieszEquilibrium (α := α) q : Measure α) :=
        iInf_le _ (rieszEquilibrium (α := α) q)
      _ = c * minimumRieszEnergy (α := α) q := by
        rw [weightedRieszEnergy_eq, rieszEquilibrium_energy]
  · apply le_iInf
    intro μ
    rw [weightedRieszEnergy_eq]
    exact mul_le_mul' le_rfl (iInf_le _ μ)

theorem weightedEquilibrium_energy (c : ℝ≥0∞) (q : ℕ) :
    weightedRieszEnergy c q (rieszEquilibrium (α := α) q : Measure α) =
      minimumWeightedRieszEnergy (α := α) c q := by
  rw [weightedRieszEnergy_eq, rieszEquilibrium_energy, minimumWeightedRieszEnergy_eq]

theorem weightedEquilibrium_minimal (c : ℝ≥0∞) (q : ℕ) (ν : ProbabilityMeasure α) :
    weightedRieszEnergy c q (rieszEquilibrium (α := α) q : Measure α) ≤
      weightedRieszEnergy c q (ν : Measure α) := by
  rw [weightedEquilibrium_energy]
  exact iInf_le _ ν

theorem minimumWeightedRieszEnergy_pos (c : ℝ≥0∞) (hc : 0 < c) (q : ℕ) :
    0 < minimumWeightedRieszEnergy (α := α) c q := by
  rw [minimumWeightedRieszEnergy_eq]
  exact ENNReal.mul_pos hc.ne' (minimumRieszEnergy_pos (α := α) q).ne'

theorem weightedRieszCapacity_ne_top (c : ℝ≥0∞) (hc : 0 < c) (q : ℕ) :
    weightedRieszCapacity (α := α) c q ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (minimumWeightedRieszEnergy_pos (α := α) c hc q).ne'

def weightedCapacitaryMeasure (c : ℝ≥0∞) (q : ℕ) : Measure α :=
  weightedRieszCapacity (α := α) c q • (rieszEquilibrium (α := α) q : Measure α)

theorem weightedCapacitaryMeasure_mass (c : ℝ≥0∞) (q : ℕ) :
    weightedCapacitaryMeasure (α := α) c q univ = weightedRieszCapacity (α := α) c q := by
  simp [weightedCapacitaryMeasure]

theorem weightedCapacitaryMeasure_energy (c : ℝ≥0∞) (hc : 0 < c) (q : ℕ)
    (hcap : weightedRieszCapacity (α := α) c q ≠ 0) :
    weightedRieszEnergy c q (weightedCapacitaryMeasure (α := α) c q) =
      weightedRieszCapacity (α := α) c q := by
  rw [weightedCapacitaryMeasure, weightedRieszEnergy_smul, weightedEquilibrium_energy]
  have h0 := (minimumWeightedRieszEnergy_pos (α := α) c hc q).ne'
  have ht : minimumWeightedRieszEnergy (α := α) c q ≠ ∞ := ENNReal.inv_ne_zero.mp hcap
  simp only [weightedRieszCapacity, pow_two, mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]

theorem weightedCapacitaryMeasure_normalize (c : ℝ≥0∞) (hc : 0 < c) (q : ℕ)
    (hcap : weightedRieszCapacity (α := α) c q ≠ 0) :
    (weightedRieszCapacity (α := α) c q)⁻¹ • weightedCapacitaryMeasure (α := α) c q =
      (rieszEquilibrium (α := α) q : Measure α) := by
  rw [weightedCapacitaryMeasure, smul_smul,
    ENNReal.inv_mul_cancel hcap (weightedRieszCapacity_ne_top (α := α) c hc q), one_smul]

end Compact

def newtonianKernel (d : ℕ) (x y : Euclidean d) : ℝ≥0∞ :=
  weightedRieszKernel (newtonianCoefficient d) (d - 2) x y

def newtonianEnergy (d : ℕ) (μ : Measure (Euclidean d)) : ℝ≥0∞ :=
  weightedRieszEnergy (newtonianCoefficient d) (d - 2) μ

/-- Capacity of a set using actual probabilities on its subtype and the explicit c_d factor. -/
def newtonianCapacityOn (d : ℕ) (K : Set (Euclidean d)) : ℝ≥0∞ :=
  weightedRieszCapacity (α := K) (newtonianCoefficient d) (d - 2)

theorem newtonianKernel_eq (d : ℕ) (x y : Euclidean d) :
    newtonianKernel d x y =
      newtonianCoefficient d / (ENNReal.ofReal ‖x - y‖) ^ (d - 2) := by
  simp only [newtonianKernel, weightedRieszKernel, rieszKernel, edist_dist,
    dist_eq_norm, div_eq_mul_inv]

theorem exists_newtonian_minimizer (d : ℕ) (K : Set (Euclidean d))
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure K, ∀ ν : ProbabilityMeasure K,
      weightedRieszEnergy (newtonianCoefficient d) (d - 2) (μ : Measure K) ≤
        weightedRieszEnergy (newtonianCoefficient d) (d - 2) (ν : Measure K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  exact ⟨rieszEquilibrium (α := K) (d - 2),
    fun ν => weightedEquilibrium_minimal (newtonianCoefficient d) (d - 2) ν⟩

theorem newtonianCapacityOn_ne_top (d : ℕ) (K : Set (Euclidean d))
    (hK : IsCompact K) (hne : K.Nonempty) :
    newtonianCapacityOn d K ≠ ∞ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  exact weightedRieszCapacity_ne_top (α := K) (newtonianCoefficient d)
    (newtonianCoefficient_pos d) (d - 2)

end HarmonicMeasure.Potential


