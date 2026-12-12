module

public import HarmonicMeasure.CapacityCrossingIndices
public import HarmonicMeasure.DyadicRadii

@[expose] public section


/-! Actual exponentially separated dyadic capacity radii. Every chosen
radius lies in the literal band, every consecutive capacity sum is actual,
and the source10*N*w normalization is preserved with no endpoint loss premise. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem actualDyadicRadius_strictAnti : StrictAnti dyadicRadius := by
  apply strictAnti_nat_of_succ_lt
  intro n
  dsimp only [dyadicRadius]
  rw [pow_succ]
  have hp : (0 : ℝ)<(1/2 : ℝ)^n := by positivity
  nlinarith only [hp]

 theorem actualDyadicRadius_div_of_le (a b : ℕ) (hab : a≤b) :
    dyadicRadius a/dyadicRadius b=(2 : ℝ)^(b-a) := by
  have hr : dyadicRadius b=dyadicRadius a*dyadicRadius (b-a) := by
    dsimp only [dyadicRadius]
    rw [←pow_add,Nat.add_sub_of_le hab]
  rw [hr]
  apply (div_eq_iff (mul_ne_zero (dyadicRadius_pos a).ne' (dyadicRadius_pos (b-a)).ne')).mpr
  have hc : (2 : ℝ)^(b-a)*dyadicRadius (b-a)=1 := by
    dsimp only [dyadicRadius]
    rw [div_pow,one_pow]
    field_simp
  calc
    _ = dyadicRadius a*((2 : ℝ)^(b-a)*dyadicRadius (b-a)) := by rw [hc,mul_one]
    _ = _ := by ring

 theorem exists_capacity_radius_intervals (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (x : GridSpace d) (p L N : ℕ) (hN : 0<N)
    (w : ℝ) (hDw : capacityWeightBound d≤w)
    (htotal : ENNReal.ofReal (10*(N : ℝ)*w)≤
      ∑ j∈Finset.Icc p (p+L),normalizedCapacityTerm d E x 1 j) :
    ∃ m : Fin (3*N+1) → ℕ,(∀ i,m i≤L) ∧ StrictMono m ∧
      StrictMono (fun i => dyadicRadius (p+L-m i)) ∧
      (∀ i,0<dyadicRadius (p+L-m i) ∧
        dyadicRadius (p+L)≤dyadicRadius (p+L-m i) ∧
        dyadicRadius (p+L-m i)≤dyadicRadius p) ∧
      ∀ i j,i < j →
        (2 : ℝ)^(w/capacityWeightBound d)≤dyadicRadius (p+L-m j)/dyadicRadius (p+L-m i) ∧
        ENNReal.ofReal w≤∑ r∈Finset.Icc (p+L-m j) (p+L-m i),normalizedCapacityTerm d E x 1 r := by
  obtain ⟨m,hmL,hmono,hgap⟩ := exists_capacity_crossing_indices d hd E x p L N hN w hDw htotal
  have hlev (i j : Fin (3*N+1)) (hij : i < j) : p+L-m j<p+L-m i := by
    have hi := hmL i
    have hj := hmL j
    have hm := hmono hij
    omega
  have hrho : StrictMono (fun i => dyadicRadius (p+L-m i)) :=
    fun _ _ hij => actualDyadicRadius_strictAnti (hlev _ _ hij)
  refine ⟨m,hmL,hmono,hrho,?_,?_⟩
  · intro i
    refine ⟨dyadicRadius_pos _,dyadicRadius_antitone (Nat.sub_le _ _),?_⟩
    apply dyadicRadius_antitone
    have := hmL i
    omega
  · intro i j hij
    refine ⟨?_,(hgap i j hij).2⟩
    have heq : (p+L-m i)-(p+L-m j)=m j-m i := by
      have hi := hmL i
      have hj := hmL j
      have hm := hmono hij
      omega
    rw [actualDyadicRadius_div_of_le _ _ (hlev i j hij).le,heq]
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) (hgap i j hij).1
    simpa only [Real.rpow_natCast] using hh

end HarmonicMeasure.Approximation
