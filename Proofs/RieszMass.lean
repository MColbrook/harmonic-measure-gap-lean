module

public import RieszBasic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section


/-!
Product-integral potential, genuine capacity bounds, and capacitary mass scaling.
All definitions here use the unscaled Riesz kernel of RieszBasic.
The identification with normalized Newtonian capacity is a separate obligation.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

def rieszPotential (q : ℕ) (μ : Measure α) (x : α) : ℝ≥0∞ :=
  ∫⁻ y, rieszKernel q x y ∂μ

theorem rieszEnergy_eq_lintegral_potential (q : ℕ) (μ : Measure α) [SFinite μ] :
    rieszEnergy q μ = ∫⁻ x, rieszPotential q μ x ∂μ := by
  exact lintegral_prod _ (rieszKernel_continuous (α := α) q).measurable.aemeasurable

theorem rieszEnergy_smul (q : ℕ) (μ : Measure α) [SFinite μ] (c : ℝ≥0∞) :
    rieszEnergy q (c • μ) = c ^ 2 * rieszEnergy q μ := by
  unfold rieszEnergy
  rw [Measure.prod_smul_left, Measure.prod_smul_right,
    lintegral_smul_measure, lintegral_smul_measure]
  simp only [smul_eq_mul, pow_two, mul_assoc]

theorem rieszEnergy_mono (q : ℕ) {μ ν : Measure α} [SFinite ν] (h : μ ≤ ν) :
    rieszEnergy q μ ≤ rieszEnergy q ν :=
  lintegral_mono' (Measure.prod_mono h h) le_rfl

section Compact

variable [CompactSpace α]

/-- Every probability on a compact metric space has a uniform positive energy lower bound. -/
theorem exists_positive_rieszEnergy_lower_bound (q : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ μ : ProbabilityMeasure α, c ≤ rieszEnergy q (μ : Measure α) := by
  let R : ℝ := Metric.diam (univ : Set α) + 1
  let c : ℝ≥0∞ := (ENNReal.ofReal R ^ q)⁻¹
  have hc : 0 < c := by
    apply pos_iff_ne_zero.mpr
    apply ENNReal.inv_ne_zero.mpr
    simp [c, R]
  refine ⟨c, hc, ?_⟩
  intro μ
  have hbound (x y : α) : edist x y ≤ ENNReal.ofReal R := by
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ x) (mem_univ y)).trans (le_add_of_nonneg_right zero_le_one)
  have hk (z : α × α) : c ≤ rieszKernel q z.1 z.2 := by
    apply ENNReal.inv_le_inv.mpr
    exact pow_le_pow_left' (hbound z.1 z.2) q
  calc
    c = ∫⁻ _z : α × α, c ∂((μ : Measure α).prod μ) := by simp
    _ ≤ rieszEnergy q (μ : Measure α) := lintegral_mono hk

theorem minimumRieszEnergy_pos (q : ℕ) :
    0 < minimumRieszEnergy (α := α) q := by
  obtain ⟨c, hc, h⟩ := exists_positive_rieszEnergy_lower_bound (α := α) q
  exact hc.trans_le (le_iInf h)

theorem rieszCapacity_ne_top (q : ℕ) :
    rieszCapacity (α := α) q ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (minimumRieszEnergy_pos (α := α) q).ne'

variable [Nonempty α]

/-- A chosen actual minimizing probability, constructed by compactness, not postulated. -/
def rieszEquilibrium (q : ℕ) : ProbabilityMeasure α :=
  Classical.choose (exists_riesz_minimum (α := α) q)

theorem rieszEquilibrium_energy (q : ℕ) :
    rieszEnergy q (rieszEquilibrium (α := α) q : Measure α) =
      minimumRieszEnergy (α := α) q :=
  Classical.choose_spec (exists_riesz_minimum (α := α) q)

theorem rieszEquilibrium_minimal (q : ℕ) (ν : ProbabilityMeasure α) :
    rieszEnergy q (rieszEquilibrium (α := α) q : Measure α) ≤
      rieszEnergy q (ν : Measure α) := by
  rw [rieszEquilibrium_energy]
  exact iInf_le _ ν

theorem rieszEquilibrium_energy_ne_top (q : ℕ)
    (hcap : rieszCapacity (α := α) q ≠ 0) :
    rieszEnergy q (rieszEquilibrium (α := α) q : Measure α) ≠ ∞ := by
  rw [rieszEquilibrium_energy]
  exact ENNReal.inv_ne_zero.mp hcap

/-- The actual scalar multiple of the minimizing probability with capacitary mass. -/
def rieszCapacitaryMeasure (q : ℕ) : Measure α :=
  rieszCapacity (α := α) q • (rieszEquilibrium (α := α) q : Measure α)

theorem rieszCapacitaryMeasure_mass (q : ℕ) :
    rieszCapacitaryMeasure (α := α) q univ = rieszCapacity (α := α) q := by
  simp [rieszCapacitaryMeasure]

theorem rieszCapacitaryMeasure_energy (q : ℕ)
    (hcap : rieszCapacity (α := α) q ≠ 0) :
    rieszEnergy q (rieszCapacitaryMeasure (α := α) q) = rieszCapacity (α := α) q := by
  rw [rieszCapacitaryMeasure, rieszEnergy_smul, rieszEquilibrium_energy]
  have h0 := (minimumRieszEnergy_pos (α := α) q).ne'
  have ht : minimumRieszEnergy (α := α) q ≠ ∞ := ENNReal.inv_ne_zero.mp hcap
  simp only [rieszCapacity, pow_two, mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]

theorem rieszCapacitaryMeasure_normalize (q : ℕ)
    (hcap : rieszCapacity (α := α) q ≠ 0) :
    (rieszCapacity (α := α) q)⁻¹ • rieszCapacitaryMeasure (α := α) q =
      (rieszEquilibrium (α := α) q : Measure α) := by
  rw [rieszCapacitaryMeasure, smul_smul,
    ENNReal.inv_mul_cancel hcap (rieszCapacity_ne_top (α := α) q), one_smul]

end Compact

end HarmonicMeasure.Potential

