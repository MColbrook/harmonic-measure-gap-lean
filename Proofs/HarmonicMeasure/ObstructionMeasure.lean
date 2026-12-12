module

public import HarmonicMeasure.Obstruction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section


/-!
# Actual two-point probability law for the scalar obstruction

The law in Theorem 6.3 is realized here as a positive Borel measure on `ℝ`,
not merely a weighted evaluation functional. For `m ≥ 2` it is a probability
measure with finite first moment. Its integrals agree with `mean` from the
scalar arithmetic module.

Every real-valued function is integrable against this finite-support measure;
global continuity or measurability is unnecessary. This fact uses Mathlib's
`integrable_dirac`, `Integrable.smul_measure`, and `Integrable.add_measure`.
The expectation formula reuses `integral_add_measure`, `integral_smul_measure`
and `integral_dirac` from Mathlib's Bochner integral development.

This is a law satisfying the two-point scalar constraints, not a harmonic
measure or a claim that the law is geometrically realizable. The analytical
claims about actual equilibrium potentials remain outside this component.
-/

noncomputable section

open MeasureTheory

namespace HarmonicMeasure.Obstruction

/-- The two atoms are zero and `highPoint m`, with the paper's exact masses. -/
def law (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - highProbability m) • Measure.dirac 0 +
    ENNReal.ofReal (highProbability m) • Measure.dirac (highPoint m)

theorem law_isProbabilityMeasure {m : ℕ} (hm : 2 ≤ m) :
    IsProbabilityMeasure (law m) := by
  obtain ⟨hp, hq, hsum⟩ := probability_weights hm
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq.le hp.le, hsum]
  norm_num

/-- Finite support makes every real-valued function integrable. -/
theorem law_integrable (m : ℕ) (B : ℝ → ℝ) : Integrable B (law m) := by
  unfold law
  exact ((integrable_dirac (a := (0 : ℝ)) (f := B) (by simp)).smul_measure
    (by simp)).add_measure
    ((integrable_dirac (a := highPoint m) (f := B) (by simp)).smul_measure (by simp))

/-- Finite first moment, in the norm-integrability formulation. -/
theorem law_finite_first_moment (m : ℕ) :
    Integrable (fun h : ℝ => ‖h‖) (law m) := law_integrable m _

/-- The actual Bochner integral is exactly the two-point weighted sum. -/
theorem law_integral {m : ℕ} (hm : 2 ≤ m) (B : ℝ → ℝ) :
    (∫ h, B h ∂(law m)) = mean m B := by
  obtain ⟨hp, hq, _⟩ := probability_weights hm
  have hB := law_integrable m B
  unfold law at hB
  rw [law, integral_add_measure hB.left_of_add_measure hB.right_of_add_measure]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal hp.le, smul_eq_mul, mean]

/-- The law has the mean used in the obstruction construction. -/
theorem law_mean {m : ℕ} (hm : 2 ≤ m) :
    (∫ h : ℝ, h ∂(law m)) = highPoint m / (1 + coefficient m) := by
  rw [law_integral hm]
  exact mean_identity hm

/-- The positive obstruction parameter has precisely the required mean ratio. -/
theorem law_ratio {m : ℕ} (hm : 2 ≤ m) :
    lowerBound m / (1 + lowerBound m) = ∫ h : ℝ, h ∂(law m) := by
  rw [law_integral hm]
  exact lowerBound_ratio hm

/-- Any minorant of the two scalar endpoint values has nonpositive integral. -/
theorem law_minorant_integral_nonpos {m : ℕ} (hm : 2 ≤ m)
    (B : ℝ → ℝ) (g : ℝ) (h0 : B 0 ≤ -g / 2)
    (hH : B (highPoint m) ≤ coefficient m * g / 2) :
    (∫ h, B h ∂(law m)) ≤ 0 := by
  rw [law_integral hm]
  exact minorant_mean_nonpos hm B g h0 hH

/-- Endpoint functional cancellation holds as an actual probability integral. -/
theorem law_endpoint_integral_zero {m : ℕ} (hm : 2 ≤ m)
    (g : ℝ) (i : ℝ → ℝ) :
    (∫ h, endpoint m h g (i h) ∂(law m)) = 0 := by
  rw [law_integral hm]
  exact endpoint_mean_zero hm g i

end HarmonicMeasure.Obstruction
