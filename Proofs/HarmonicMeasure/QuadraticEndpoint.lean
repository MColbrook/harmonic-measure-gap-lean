module

public import HarmonicMeasure.QuadraticRatio
public import HarmonicMeasure.MatrixComparison
public import HarmonicMeasure.EndpointLaw

@[expose] public section


noncomputable section
open Set MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

theorem probability_Iic_toReal_eq_one_sub_Ioi (ν : Measure ℝ)
    (hν : IsProbabilityMeasure ν) (z : ℝ) :
    (ν (Iic z)).toReal=1-(ν (Ioi z)).toReal := by
  letI : IsProbabilityMeasure ν := hν
  have hadd : ν (Iic z)+ν (Ioi z)=1 := by
    simpa only [compl_Iic,measure_univ] using
      (measure_add_measure_compl (μ := ν) measurableSet_Iic)
  have hreal : (ν (Iic z)).toReal+(ν (Ioi z)).toReal=1 := by
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),hadd]
    norm_num
  linarith

/-- The probability of a short endpoint is uniformly quadratic, as a proved
consequence of the actual determinant tail and its matching linear coefficient. -/
theorem jacobian_endpoint_small_mass {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h L z : ℝ)
    (htrace : (∑ i, eigenvalues i) = -h) (hL : 0≤L)
    (hbound : ∀ i, |eigenvalues i|≤L) (hz : 0≤z) (hzL : z*L≤1/2)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (htail : ν (Ioi z)=ENNReal.ofReal (jacobianRatio eigenvalues h z)) :
    (ν (Iic z)).toReal≤(2*(3 : ℝ)^m/(1/2 : ℝ)^m)*(z*L)^2 := by
  have hc : ∀ i, 0<1-z*eigenvalues i := by
    intro i
    have hb : eigenvalues i≤L := (le_abs_self _).trans (hbound i)
    have hp := mul_le_mul_of_nonneg_left hb hz
    linarith
  have hU : 0≤jacobianRatio eigenvalues h z := by
    rw [jacobianRatio_eq_exp hm eigenvalues h z htrace hc]
    exact (Real.exp_pos _).le
  have hprob := probability_Iic_toReal_eq_one_sub_Ioi ν hν z
  rw [htail,ENNReal.toReal_ofReal hU] at hprob
  calc
    (ν (Iic z)).toReal=1-jacobianRatio eigenvalues h z := hprob
    _ ≤ |1-jacobianRatio eigenvalues h z| := le_abs_self _
    _ ≤ _ := jacobianRatio_quadratic_bound hm eigenvalues h L z htrace hL hbound hz hzL

/-- The same explicit short-endpoint bound for the actual matrix determinant. -/
theorem matrix_endpoint_small_mass {m : ℕ} (hm : 1≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (h L z : ℝ)
    (htrace : T.trace = -h) (hL : 0≤L)
    (hbound : ∀ i, |hT.eigenvalues i|≤L) (hz : 0≤z) (hzL : z*L≤1/2)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (htail : ν (Ioi z)=ENNReal.ofReal (Matrix.det (1-z • T)/(1+h*z/(m : ℝ))^m)) :
    (ν (Iic z)).toReal≤(2*(3 : ℝ)^m/(1/2 : ℝ)^m)*(z*L)^2 := by
  apply jacobian_endpoint_small_mass hm hT.eigenvalues h L z (eigenvalue_trace hT htrace)
    hL hbound hz hzL ν hν
  simpa only [shifted_det_eq_product hT,jacobianRatio] using htail


end HarmonicMeasure.Contact
