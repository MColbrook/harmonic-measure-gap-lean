module

public import BrownianCanonicalComparison

@[expose] public section


/-! Actual boundary and canonical-measure comparisons with a finite left
coefficient, including a zero coefficient. This preserves arbitrary Borel
landing sets of zero equilibrium mass without a hidden positivity premise.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem brownianExitLaw_scaled_boundary_comparison (d : ℕ)
    (U V : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V) (hsub : V⊆U)
    (A B : Set (Ambient d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAV : A⊆Vᶜ) (hBV : B⊆Vᶜ) (L R : ℝ≥0∞) (hLt : L≠⊤)
    (hBound : ∀ y∈frontier V,L*brownianExitLaw d U hU y A≤R*brownianExitLaw d U hU y B)
    (x : Ambient d) (hx : x∈V) :
    L*brownianExitLaw d U hU x A≤R*brownianExitLaw d U hU x B := by
  by_cases hL0 : L=0
  · simp only [hL0,zero_mul,zero_le]
  have hb : ∀ y∈frontier V,brownianExitLaw d U hU y A≤
      (L⁻¹*R)*brownianExitLaw d U hU y B := by
    intro y hy
    have hh := mul_le_mul' (le_rfl : L⁻¹≤L⁻¹) (hBound y hy)
    simpa only [←mul_assoc,ENNReal.inv_mul_cancel hL0 hLt,one_mul] using hh
  have hh := mul_le_mul' (le_rfl : L≤L)
    (brownianExitLaw_boundary_comparison d U V hU hV hsub A B hA hB hAV hBV _ hb x hx)
  simpa only [←mul_assoc,ENNReal.mul_inv_cancel hL0 hLt,one_mul] using hh

theorem canonicalCapacitaryMeasure_scaled_comparison_of_sphere_hits (d : ℕ) (hd : 3≤d)
    (E : Set (Ambient d)) (hE : IsCompact E) (c : Ambient d) {ρ : ℝ} (hρ : 0<ρ)
    (hEball : E⊆ball c ρ) (A B : Set (Ambient d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (L R : ℝ≥0∞) (hLt : L≠⊤)
    (hBound : ∀ x∈sphere c ρ,L*brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A≤
      R*brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x B) :
    L*canonicalCapacitaryMeasure d hd E hE A≤R*canonicalCapacitaryMeasure d hd E hE B := by
  by_cases hL0 : L=0
  · simp only [hL0,zero_mul,zero_le]
  have hb : ∀ x∈sphere c ρ,brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A≤
      (L⁻¹*R)*brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x B := by
    intro x hx
    have hh := mul_le_mul' (le_rfl : L⁻¹≤L⁻¹) (hBound x hx)
    simpa only [←mul_assoc,ENNReal.inv_mul_cancel hL0 hLt,one_mul] using hh
  have hh := mul_le_mul' (le_rfl : L≤L)
    (canonicalCapacitaryMeasure_comparison_of_sphere_hits d hd E hE c hρ hEball A B hA hB _ hb)
  simpa only [←mul_assoc,ENNReal.mul_inv_cancel hL0 hLt,one_mul] using hh

theorem canonicalEquilibriumProbability_scaled_comparison_of_capacitary (d : ℕ) (hd : 3≤d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0)
    (A B : Set (Ambient d)) (L R : ℝ≥0∞)
    (hBound : L*canonicalCapacitaryMeasure d hd E hE A≤R*canonicalCapacitaryMeasure d hd E hE B) :
    L*(canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) A≤
      R*(canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) B := by
  rw [canonicalEquilibriumProbability_coe,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  have hh := mul_le_mul' (le_rfl : (newtonianCapacityOn d E)⁻¹≤(newtonianCapacityOn d E)⁻¹) hBound
  convert hh using 1 <;> ring

end HarmonicMeasure.Heat
