module

public import WitnessReweighting

@[expose] public section


/-! Exact finite fine/coarse mesh budget and positive denominator.
The fine weighted error, coarse scale and enlargement scale are retained
separately. This is finite algebra, not a desired asymptotic premise. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

theorem fine_mesh_weight_comparison (q w ell : I → ℝ) (fine : Finset I) (T k : ℝ)
    (hq : ∀i,0≤q i) (hqsum : ∑i,q i=1) (hwq : ∀i,w i≤q i) (hk : 0≤k)
    (hFine : ∀i∈fine,ell i≤T) (hCoarse : ∀i∉fine,ell i≤k) :
    (∑i,q i*ell i)≤fine.sum (fun i => w i*ell i)+T*(fine.sum (fun i => q i-w i))+k := by
  classical
  let f : I → ℝ := fun i => if i∈fine then w i*ell i+T*(q i-w i) else 0
  have hPoint (i : I) : q i*ell i≤f i+k*q i := by
    by_cases hi : i∈fine
    · have hGap := mul_le_mul_of_nonneg_left (hFine i hi) (sub_nonneg.mpr (hwq i))
      have hExtra := mul_nonneg hk (hq i)
      dsimp only [f]
      rw [if_pos hi]
      nlinarith only [hGap,hExtra]
    · have h := mul_le_mul_of_nonneg_left (hCoarse i hi) (hq i)
      simpa only [f,if_neg hi,zero_add,mul_comm] using h
  have hSum := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => hPoint i
  have hInd : (∑i,f i)=fine.sum (fun i => w i*ell i+T*(q i-w i)) := by
    dsimp only [f]
    rw [←Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hqsum,mul_one,hInd,
    Finset.sum_add_distrib,←Finset.mul_sum] at hSum
  exact hSum

theorem weighted_mesh_lower_of_fine_mass (q w ell : I → ℝ) (fine : Finset I) (n : ℝ)
    (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (hwq : ∀i,w i≤q i)
    (hEll : ∀i,0≤ell i) (hn : 0≤n) (hFine : ∀i∈fine,n≤ell i)
    (hOutside : ∀i∉fine,w i=0) :
    n*(∑i,w i)≤∑i,q i*ell i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i∈fine
  · have h1 := mul_le_mul_of_nonneg_left (hFine i hi) (hw i)
    have h2 := mul_le_mul_of_nonneg_right (hwq i) (hEll i)
    nlinarith only [h1,h2]
  · rw [hOutside i hi,mul_zero]
    exact mul_nonneg (hq i) (hEll i)

end HarmonicMeasure.WitnessEntropy
