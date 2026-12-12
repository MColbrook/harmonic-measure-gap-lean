module

public import HarmonicMeasure.DyadicRegularCapacity

@[expose] public section


/-! Literal normalized capacity sums from the actual useful-level count.
All terms are actual inverse-energy Newtonian capacities. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def normalizedCapacityTerm (d : ℕ) (E : Set (GridSpace d)) (x : GridSpace d)
    (a : ℝ) (j : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)^((d-2)*j)*newtonianCapacityOn d
    (E∩Metric.closedBall x (a*dyadicRadius j))

 theorem dyadic_scale_cancellation (q j : ℕ) :
    (2 : ℝ≥0∞)^(q*j)*ENNReal.ofReal ((dyadicRadius j)^q)=1 := by
  have heq : (dyadicRadius j)^q=((2 : ℝ)^(q*j))⁻¹ := by
    dsimp only [dyadicRadius]
    rw [div_pow,one_pow,one_div,inv_pow,←pow_mul,Nat.mul_comm j q]
  rw [heq,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ)≤2),ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num)) (by simp)

 theorem useful_normalizedCapacityTerm_lower (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : MeasurableSet E) (hfull : μ Eᶜ=0)
    (t : ℝ) (ht : ((d-2 : ℕ) : ℝ)<t) (j : ℕ)
    (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d)
    (hx : x∈dyadicUsefulRegular d μ t j β) :
    ENNReal.ofReal (regularCapacityConstant d t*β.toReal)≤
      normalizedCapacityTerm d E x (Real.sqrt d) j := by
  have hc := (regularCapacityConstant_pos d hd t ht).le
  have hb := useful_newtonianCapacityOn_lower d hd μ E hE hfull t ht j β hβ x hx
  have hp := mul_le_mul' (le_rfl : (2 : ℝ≥0∞)^((d-2)*j)≤_) hb
  have heq : (2 : ℝ≥0∞)^((d-2)*j)*
      ENNReal.ofReal (regularCapacityConstant d t*β.toReal*(dyadicRadius j)^(d-2))=
      ENNReal.ofReal (regularCapacityConstant d t*β.toReal) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hc ENNReal.toReal_nonneg)]
    calc
      _ = ENNReal.ofReal (regularCapacityConstant d t*β.toReal)*
          ((2 : ℝ≥0∞)^((d-2)*j)*ENNReal.ofReal ((dyadicRadius j)^(d-2))) := by ac_rfl
      _ = _ := by rw [dyadic_scale_cancellation,mul_one]
  exact heq.symm.trans_le hp

 theorem useful_count_mul_le_capacity_sum (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : MeasurableSet E) (hfull : μ Eᶜ=0)
    (t : ℝ) (ht : ((d-2 : ℕ) : ℝ)<t) (I : Finset ℕ)
    (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d) :
    (eventCount I (fun j => dyadicUsefulRegular d μ t j β) x : ℝ≥0∞)*
      ENNReal.ofReal (regularCapacityConstant d t*β.toReal)≤
        ∑ j∈I,normalizedCapacityTerm d E x (Real.sqrt d) j := by
  calc
    _ = ∑ j∈I.filter (fun j => x∈dyadicUsefulRegular d μ t j β),
        ENNReal.ofReal (regularCapacityConstant d t*β.toReal) := by
      simp only [eventCount,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ j∈I.filter (fun j => x∈dyadicUsefulRegular d μ t j β),
        normalizedCapacityTerm d E x (Real.sqrt d) j := by
      apply Finset.sum_le_sum
      intro j hj
      exact useful_normalizedCapacityTerm_lower d hd μ E hE hfull t ht j β hβ x
        (Finset.mem_filter.mp hj).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => bot_le)

end HarmonicMeasure.Approximation
