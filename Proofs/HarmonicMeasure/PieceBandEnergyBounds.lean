module

public import HarmonicMeasure.CapacityRealNormalization
public import HarmonicMeasure.DescendingCapacityLevels

@[expose] public section


/-! Exact normalization of local piece capacities in the retained dyadic
sum. All capacities converted to real numbers have a proved finite compact
upper target; the singular-energy and zero-capacity cases are preserved. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

theorem compact_piece_capacity_real_lower (d : ℕ) (A T : Set (Euclidean d))
    (hT : IsCompact T) (B L : NNReal)
    (hCap : newtonianCapacityOn d A/
      (((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal))*(L : ENNReal)^(d-2)) ≤
      newtonianCapacityOn d T) :
    (newtonianCapacityOn d A).toReal/
      (((6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ))*(L : ℝ)^(d-2)) ≤
      (newtonianCapacityOn d T).toReal := by
  have h := capacity_ratio_real_lower d A T hT
    ((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal)) (L : ENNReal) hCap
  have hc : ((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal)).toReal=
      (6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ) := by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.coe_toReal]
  simpa only [hc,ENNReal.coe_toReal] using h

theorem local_piece_capacity_term_lower (d : ℕ) (E T : Set (GridSpace d))
    (c : GridSpace d) (j : ℕ) (hT : IsCompact T) (B L : NNReal) (hL : (2 : NNReal) ≤ L)
    (hCap : newtonianCapacityOn d (E∩Metric.closedBall c (dyadicRadius j))/
      (((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal))*(L : ENNReal)^(d-2)) ≤
      newtonianCapacityOn d T) :
    (1/((8 : ℝ)^(d-2)*((6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ))*(L : ℝ)^(d-2)))*
      (normalizedCapacityTerm d E c 1 j).toReal ≤
      (newtonianCapacityOn d T).toReal/(8*dyadicRadius j)^(d-2) := by
  have hb := compact_piece_capacity_real_lower d (E∩Metric.closedBall c (dyadicRadius j)) T hT B L hCap
  have hLreal : (0 : ℝ) < L := by
    have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hD : 0 < (6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ) := by positivity
  have hρ := dyadicRadius_pos j
  have hDivide := div_le_div_of_nonneg_right hb
    (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hρ.le) (d-2))
  rw [normalizedCapacityTerm_toReal_eq_div_power]
  convert hDivide using 1
  rw [mul_pow]
  field_simp

theorem sum_selected_piece_capacity_lower (d : ℕ) (E : Set (GridSpace d))
    (c : GridSpace d) (I : Finset ℕ) (T : ℕ → Set (GridSpace d))
    (hT : ∀ j∈I,IsCompact (T j)) (B L : NNReal) (hL : (2 : NNReal) ≤ L)
    (hCap : ∀ j∈I,newtonianCapacityOn d (E∩Metric.closedBall c (dyadicRadius j))/
      (((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal))*(L : ENNReal)^(d-2)) ≤
      newtonianCapacityOn d (T j)) :
    (1/((8 : ℝ)^(d-2)*((6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ))*(L : ℝ)^(d-2)))*
      (∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) ≤
      ∑ i : Fin I.card,(newtonianCapacityOn d (T (descendingCapacityLevel I i))).toReal/
        (selectedAnnularRadius I i)^(d-2) := by
  have hPoint (i : Fin I.card) := local_piece_capacity_term_lower d E
    (T (descendingCapacityLevel I i)) c (descendingCapacityLevel I i)
    (hT _ (descendingCapacityLevel_mem I i)) B L hL (hCap _ (descendingCapacityLevel_mem I i))
  have h := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin I.card))) => hPoint i)
  rw [←Finset.mul_sum] at h
  rw [sum_descendingCapacityLevel I (fun j => (normalizedCapacityTerm d E c 1 j).toReal)] at h
  exact h

end HarmonicMeasure.Approximation
