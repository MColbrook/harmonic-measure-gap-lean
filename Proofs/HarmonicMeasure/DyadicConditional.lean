module

public import HarmonicMeasure.DyadicRegular

@[expose] public section


/-! Actual regular-level conditional masses in the genuine dyadic atoms.
The zero-atom convention is zero and those atoms are already proved null.
The bad-regular-level probability bound is derived by summing actual atom
masses, not imposed as an expectation or conditional-law assumption. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def dyadicRegularProbability (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (j : ℕ)
    (x : GridSpace d) : ℝ≥0∞ :=
  μ (dyadicCube d j (dyadicIndex d j x)∩dyadicRegular d μ t j)/dyadicMass d j μ x

def dyadicConditionalBad (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (j : ℕ)
    (β : ℝ≥0∞) : Set (GridSpace d) :=
  ⋃ a : Fin d → ℤ,
    if μ (dyadicCube d j a∩dyadicRegular d μ t j)/μ (dyadicCube d j a)<β
    then dyadicCube d j a∩dyadicRegular d μ t j else ∅

 theorem measurable_dyadicRegularProbability (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (j : ℕ) : Measurable (dyadicRegularProbability d μ t j) := by
  exact (measurable_of_countable (fun a : Fin d → ℤ =>
    μ (dyadicCube d j a∩dyadicRegular d μ t j)/μ (dyadicCube d j a))).comp
      (measurable_dyadicIndex d j)

 theorem dyadicRegularProbability_le_one (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (j : ℕ) (x : GridSpace d) :
    dyadicRegularProbability d μ t j x≤1 := by
  let Q := dyadicCube d j (dyadicIndex d j x)
  have hnum : μ (Q∩dyadicRegular d μ t j)≤μ Q := measure_mono inter_subset_left
  change μ (Q∩dyadicRegular d μ t j)/μ Q≤1
  by_cases hQ : μ Q=0
  · have hn : μ (Q∩dyadicRegular d μ t j)=0 := le_antisymm (hnum.trans_eq hQ) bot_le
    simp only [hn,hQ,ENNReal.zero_div,zero_le]
  · apply (ENNReal.div_le_iff hQ (measure_ne_top μ Q)).mpr
    simpa only [one_mul] using hnum

 theorem mem_dyadicConditionalBad_iff (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (j : ℕ) (β : ℝ≥0∞) (x : GridSpace d) :
    x∈dyadicConditionalBad d μ t j β ↔
      x∈dyadicRegular d μ t j ∧ dyadicRegularProbability d μ t j x<β := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    split_ifs at ha with h
    · have hQ : dyadicIndex d j x=a := ha.1
      refine ⟨ha.2,?_⟩
      simpa only [dyadicRegularProbability,dyadicMass,hQ] using h
    · exact False.elim ha
  · rintro ⟨hreg,hprob⟩
    have hp : μ (dyadicCube d j (dyadicIndex d j x)∩dyadicRegular d μ t j)/
        μ (dyadicCube d j (dyadicIndex d j x))<β := hprob
    exact Set.mem_iUnion.mpr ⟨dyadicIndex d j x,by rw [ite_eq_left hp];exact ⟨rfl,hreg⟩⟩

 theorem measurableSet_dyadicConditionalBad (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (j : ℕ) (β : ℝ≥0∞) : MeasurableSet (dyadicConditionalBad d μ t j β) := by
  have heq : dyadicConditionalBad d μ t j β=dyadicRegular d μ t j∩
      {x | dyadicRegularProbability d μ t j x<β} := Set.ext (mem_dyadicConditionalBad_iff d μ t j β)
  rw [heq]
  exact (measurableSet_dyadicRegular d μ t j).inter
    (measurableSet_lt (measurable_dyadicRegularProbability d μ t j) measurable_const)

 theorem measure_dyadicConditionalBad_le (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (j : ℕ) (β : ℝ≥0∞) :
    μ (dyadicConditionalBad d μ t j β)≤β*μ univ := by
  calc
    _ ≤ ∑' a : Fin d → ℤ,μ (if μ (dyadicCube d j a∩dyadicRegular d μ t j)/
        μ (dyadicCube d j a)<β then dyadicCube d j a∩dyadicRegular d μ t j else ∅) := measure_iUnion_le _
    _ ≤ ∑' a : Fin d → ℤ,β*μ (dyadicCube d j a) := by
      apply ENNReal.tsum_le_tsum
      intro a
      split_ifs with h
      · have hnum : μ (dyadicCube d j a∩dyadicRegular d μ t j)≤μ (dyadicCube d j a) :=
          measure_mono inter_subset_left
        by_cases hQ : μ (dyadicCube d j a)=0
        · simpa only [hQ,mul_zero] using hnum
        · exact (ENNReal.div_le_iff hQ (measure_ne_top μ _)).mp h.le
      · simp
    _ = _ := by rw [ENNReal.tsum_mul_left,tsum_measure_dyadicCubes]

end HarmonicMeasure.Approximation
