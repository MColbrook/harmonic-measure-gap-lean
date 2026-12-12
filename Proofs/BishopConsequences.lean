module

public import FirstDimensionTheorem

@[expose] public section


/-! Explicit actual-D consequences of the uniform theorem, retaining the
paper's strict Bishop comparison and the failure of its proposed sharp value. -/
noncomputable section
namespace HarmonicMeasure.Paper

theorem strict_bishop_dimension_bound (d : ℕ) (hd : 3≤d) :
    HarmonicMeasure.Analytic.dimensionSup d<(d : ℝ)-1/((d : ℝ)-1) := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hden : 0<(d : ℝ)-1 := by linarith
  have hhalf : 1/((d : ℝ)-1)≤(1/2 : ℝ) :=
    (div_le_iff₀ hden).mpr (by linarith)
  exact (uniform_dimension_bound d hd).trans_lt (by linarith only [hhalf])

theorem strict_bishop_bourgain_bound (d : ℕ) (hd : 3≤d) :
    1/((d : ℝ)-1)<HarmonicMeasure.Analytic.bourgainConstant d := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hden : 0<(d : ℝ)-1 := by linarith
  have hhalf : 1/((d : ℝ)-1)≤(1/2 : ℝ) :=
    (div_le_iff₀ hden).mpr (by linarith)
  have hb := uniform_bourgain_constant d hd
  linarith only [hhalf,hb]

theorem bourgain_constant_ne_bishop_value (d : ℕ) (hd : 3≤d) :
    HarmonicMeasure.Analytic.bourgainConstant d≠1/((d : ℝ)-1) :=
  ne_of_gt (strict_bishop_bourgain_bound d hd)

end HarmonicMeasure.Paper
