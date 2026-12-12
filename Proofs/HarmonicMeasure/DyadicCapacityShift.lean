module

public import HarmonicMeasure.DyadicCapacitySum

@[expose] public section


/-! A genuinely chosen fixed dyadic shift removes the cube diameter factor.
Every comparison concerns the actual closed-ball intersections and capacities. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem exists_dyadic_diameter_shift (d : ℕ) : ∃ l : ℕ,Real.sqrt d≤(2 : ℝ)^l := by
  have hlim : Tendsto (fun l : ℕ => (2 : ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (Real.sqrt d)))
  exact ⟨l,hl l le_rfl⟩

 theorem dyadicRadius_sub_mul (j l : ℕ) (hlj : l≤j) :
    dyadicRadius j=dyadicRadius (j-l)*dyadicRadius l := by
  dsimp only [dyadicRadius]
  rw [←pow_add,Nat.sub_add_cancel hlj]

 theorem diameter_radius_le_shifted (d j l : ℕ) (hlj : l≤j)
    (hl : Real.sqrt d≤(2 : ℝ)^l) :
    Real.sqrt d*dyadicRadius j≤dyadicRadius (j-l) := by
  calc
    _≤(2 : ℝ)^l*dyadicRadius j := mul_le_mul_of_nonneg_right hl (dyadicRadius_pos j).le
    _=dyadicRadius (j-l) := by
      rw [dyadicRadius_sub_mul j l hlj]
      have hc : (2 : ℝ)^l*dyadicRadius l=1 := by
        dsimp only [dyadicRadius]
        rw [div_pow,one_pow]
        field_simp
      calc
        _=dyadicRadius (j-l)*((2 : ℝ)^l*dyadicRadius l) := by ring
        _=_ := by rw [hc,mul_one]

 theorem normalizedCapacityTerm_shift (d : ℕ) (E : Set (GridSpace d))
    (x : GridSpace d) (j l : ℕ) (hlj : l≤j)
    (hl : Real.sqrt d≤(2 : ℝ)^l) :
    ENNReal.ofReal ((dyadicRadius l)^(d-2))*normalizedCapacityTerm d E x (Real.sqrt d) j≤
      normalizedCapacityTerm d E x 1 (j-l) := by
  have hs : E∩Metric.closedBall x (Real.sqrt d*dyadicRadius j)⊆
      E∩Metric.closedBall x (1*dyadicRadius (j-l)) := by
    apply inter_subset_inter_right
    exact Metric.closedBall_subset_closedBall (by simpa only [one_mul] using diameter_radius_le_shifted d j l hlj hl)
  have hw : (2 : ℝ≥0∞)^((d-2)*j)=
      (2 : ℝ≥0∞)^((d-2)*(j-l))*(2 : ℝ≥0∞)^((d-2)*l) := by
    rw [←pow_add,←Nat.mul_add,Nat.sub_add_cancel hlj]
  have heq : ENNReal.ofReal ((dyadicRadius l)^(d-2))*(2 : ℝ≥0∞)^((d-2)*j)=
      (2 : ℝ≥0∞)^((d-2)*(j-l)) := by
    rw [hw]
    calc
      _=(2 : ℝ≥0∞)^((d-2)*(j-l))*
          ((2 : ℝ≥0∞)^((d-2)*l)*ENNReal.ofReal ((dyadicRadius l)^(d-2))) := by ac_rfl
      _=_ := by rw [dyadic_scale_cancellation,mul_one]
  dsimp only [normalizedCapacityTerm]
  rw [←mul_assoc,heq]
  exact mul_le_mul' le_rfl (newtonianCapacityOn_mono d hs)

 theorem useful_shifted_capacity_lower (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : MeasurableSet E) (hfull : μ Eᶜ=0)
    (t : ℝ) (ht : ((d-2 : ℕ) : ℝ)<t) (j l : ℕ) (hlj : l≤j)
    (hl : Real.sqrt d≤(2 : ℝ)^l) (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d)
    (hx : x∈dyadicUsefulRegular d μ t j β) :
    ENNReal.ofReal (regularCapacityConstant d t*β.toReal*(dyadicRadius l)^(d-2))≤
      normalizedCapacityTerm d E x 1 (j-l) := by
  have hb := useful_normalizedCapacityTerm_lower d hd μ E hE hfull t ht j β hβ x hx
  have hp := mul_le_mul' (le_rfl : ENNReal.ofReal ((dyadicRadius l)^(d-2))≤_) hb
  have hs := normalizedCapacityTerm_shift d E x j l hlj hl
  have hr : 0≤(dyadicRadius l)^(d-2) := (pow_pos (dyadicRadius_pos l) _).le
  have heq : ENNReal.ofReal ((dyadicRadius l)^(d-2))*
      ENNReal.ofReal (regularCapacityConstant d t*β.toReal)=
      ENNReal.ofReal (regularCapacityConstant d t*β.toReal*(dyadicRadius l)^(d-2)) := by
    rw [←ENNReal.ofReal_mul hr,mul_comm]
  exact heq.symm.trans_le (hp.trans hs)

end HarmonicMeasure.Approximation
