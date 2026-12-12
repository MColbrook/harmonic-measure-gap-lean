module

public import HarmonicMeasure.DyadicCapacityShift

@[expose] public section


/-! Shifted useful levels give the literal source sum on [n,M], including
its exact 2^((d-2)j) coefficient and radius 2^-j. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem useful_cut_count_mul_le_capacity_sum (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : MeasurableSet E) (hfull : μ Eᶜ=0)
    (t : ℝ) (ht : ((d-2 : ℕ) : ℝ)<t) (n M l : ℕ)
    (hl : Real.sqrt d≤(2 : ℝ)^l) (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d) :
    (dyadicUsefulCount d μ t (n+l) M β x : ℝ≥0∞)*
      ENNReal.ofReal (regularCapacityConstant d t*β.toReal*(dyadicRadius l)^(d-2))≤
        ∑ j∈Finset.Icc n M,normalizedCapacityTerm d E x 1 j := by
  let S := (Finset.Ico (n+l) M).filter (fun j => x∈dyadicUsefulRegular d μ t j β)
  have hs : S.image (fun j => j-l)⊆Finset.Icc n M := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ j∈S,ENNReal.ofReal (regularCapacityConstant d t*β.toReal*(dyadicRadius l)^(d-2)) := by
      simp only [dyadicUsefulCount,eventCount,S,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ j∈S,normalizedCapacityTerm d E x 1 (j-l) := by
      apply Finset.sum_le_sum
      intro j hj
      have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact useful_shifted_capacity_lower d hd μ E hE hfull t ht j l (by omega) hl β hβ x
        (Finset.mem_filter.mp hj).2
    _ = ∑ j∈S.image (fun j => j-l),normalizedCapacityTerm d E x 1 j := by
      symm
      apply Finset.sum_image
      intro j hj k hk heq
      have hjb := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      have hkb := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      change j-l=k-l at heq
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => bot_le)

 theorem dyadic_capacity_sum_of_useful_count (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : MeasurableSet E) (hfull : μ Eᶜ=0)
    (t : ℝ) (ht : ((d-2 : ℕ) : ℝ)<t) (n M l : ℕ) (hn : 2≤n)
    (hl : Real.sqrt d≤(2 : ℝ)^l) (x : GridSpace d)
    (hcount : (n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2))<
      (dyadicUsefulCount d μ t (n+l) M
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)) :
    ENNReal.ofReal ((regularCapacityConstant d t*(dyadicRadius l)^(d-2)/12)*
      (n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3)≤
        ∑ j∈Finset.Icc n M,normalizedCapacityTerm d E x 1 j := by
  let L : ℝ := Real.log (n : ℝ)/Real.log 2
  have hnr : (1 : ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn)
  have hL : 0<L := div_pos (Real.log_pos hnr) (Real.log_pos (by norm_num))
  have hβ : 0<ENNReal.ofReal ((L^2)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  have hb := useful_cut_count_mul_le_capacity_sum d hd μ E hE hfull t ht n M l hl
    (ENNReal.ofReal ((L^2)⁻¹)) hβ x
  have hco : ENNReal.ofReal ((n : ℝ)/(12*L))≤
      (dyadicUsefulCount d μ t (n+l) M (ENNReal.ofReal ((L^2)⁻¹)) x : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount.le
  have hp := mul_le_mul' hco (le_rfl :
    ENNReal.ofReal (regularCapacityConstant d t*(ENNReal.ofReal ((L^2)⁻¹)).toReal*(dyadicRadius l)^(d-2))≤_)
  have heq : ENNReal.ofReal ((n : ℝ)/(12*L))*
      ENNReal.ofReal (regularCapacityConstant d t*(ENNReal.ofReal ((L^2)⁻¹)).toReal*(dyadicRadius l)^(d-2))=
      ENNReal.ofReal ((regularCapacityConstant d t*(dyadicRadius l)^(d-2)/12)*(n : ℝ)/L^3) := by
    rw [←ENNReal.ofReal_mul (by positivity : 0≤(n : ℝ)/(12*L)),
      ENNReal.toReal_ofReal (by positivity : 0≤(L^2)⁻¹)]
    congr 1
    field_simp
  exact heq.symm.trans_le (hp.trans hb)

end HarmonicMeasure.Approximation
