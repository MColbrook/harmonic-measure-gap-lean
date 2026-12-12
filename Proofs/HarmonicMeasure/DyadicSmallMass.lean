module

public import HarmonicMeasure.DyadicInformation
public import HarmonicMeasure.DyadicBox

@[expose] public section


/-! Actual rarity of low-mass dyadic cubes for a measure carried by the
closed unit ball. The finite label count is derived from the genuine grid;
small cube masses are summed, without a pointwise lower mass assumption. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem measure_small_dyadicMass_le (d j : ℕ) (μ : Measure (GridSpace d))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (ε : ℝ≥0∞) :
    μ {x | dyadicMass d j μ x<ε}≤(((3*2^j)^d : ℕ) : ℝ≥0∞)*ε := by
  let : Fintype (dyadicIndexBox d j) := (dyadicIndexBox_finite d j).fintype
  let Z : Set (GridSpace d) := ⋃ a : dyadicIndexBox d j,
    if μ (dyadicCube d j a.1)<ε then dyadicCube d j a.1 else ∅
  have hsub : ∀ᵐ x ∂μ,x∈{x | dyadicMass d j μ x<ε} → x∈Z := by
    filter_upwards [hcarried] with x hx hsmall
    let a : dyadicIndexBox d j := ⟨dyadicIndex d j x,dyadicIndex_mem_box d j hx⟩
    have hsmall' : μ (dyadicCube d j a.1)<ε := hsmall
    exact Set.mem_iUnion.mpr ⟨a,by rw [ite_eq_left hsmall'];rfl⟩
  have hcard : (Fintype.card (dyadicIndexBox d j) : ℝ≥0∞)≤(((3*2^j)^d : ℕ) : ℝ≥0∞) := by
    have hb := dyadicIndexBox_card_le d j
    rw [Nat.card_eq_fintype_card] at hb
    exact_mod_cast hb
  calc
    _ ≤ μ Z := measure_mono_ae hsub
    _ ≤ ∑' a : dyadicIndexBox d j,μ (if μ (dyadicCube d j a.1)<ε
        then dyadicCube d j a.1 else ∅) := measure_iUnion_le _
    _ ≤ ∑' _ : dyadicIndexBox d j,ε := by
      apply ENNReal.tsum_le_tsum
      intro a
      split_ifs with h
      · exact h.le
      · simp
    _ = (Fintype.card (dyadicIndexBox d j) : ℝ≥0∞)*ε := by simp [tsum_fintype]
    _ ≤ _ := mul_le_mul' hcard le_rfl

end HarmonicMeasure.Approximation
