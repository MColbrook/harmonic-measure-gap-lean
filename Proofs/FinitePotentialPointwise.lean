module

public import NewtonianRepresentative
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section


/-!
# Pointwise real representation when the actual potential is finite

Finiteness of the actual ENNReal potential at a point excludes a source atom
there. The literal real fundamental kernel is then integrable against the
source at that point, and its actual Bochner integral equals the extended
potential's real value. This supplies the additional hypotheses that are
essential beyond a merely Lebesgue-almost-everywhere representative.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace HarmonicMeasure.Potential

theorem newtonianKernel_self (d : ℕ) (hd : 3 ≤ d) (x : Euclidean d) :
    newtonianKernel d x x = ∞ := by
  change newtonianCoefficient d * rieszKernel (d - 2) x x = ∞
  rw [rieszKernel_self (d - 2) (by omega), ENNReal.mul_top (newtonianCoefficient_pos d).ne']

theorem measure_singleton_eq_zero_of_newtonianPotential_ne_top
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) (x : Euclidean d)
    (hU : newtonianPotential d μ x ≠ ∞) : μ {x} = 0 := by
  by_contra hμ
  have htop : ∞ ≤ newtonianPotential d μ x := by
    calc
      ∞ = newtonianKernel d x x * μ {x} := by
        rw [newtonianKernel_self d hd x, ENNReal.top_mul hμ]
      _ = ∫⁻ y in {x}, newtonianKernel d x y ∂μ := (lintegral_singleton _ x).symm
      _ ≤ newtonianPotential d μ x := lintegral_mono' Measure.restrict_le_self le_rfl
  exact hU (le_antisymm le_top htop)

theorem integrable_newtonianFundamental_source_of_potential_ne_top
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) (x : Euclidean d)
    (hU : newtonianPotential d μ x ≠ ∞) :
    Integrable (fun y => newtonianFundamental d (x - y)) μ := by
  have hμ := measure_singleton_eq_zero_of_newtonianPotential_ne_top d hd μ x hU
  have hae : ∀ᵐ y ∂μ, y ≠ x := by
    apply ae_iff.mpr
    simpa using hμ
  have hm : Measurable (fun y => newtonianFundamental d (x - y)) :=
    (measurable_newtonianFundamental d).comp (measurable_const.sub measurable_id)
  have hI : (∫⁻ y, ENNReal.ofReal ‖newtonianFundamental d (x - y)‖ ∂μ) =
      newtonianPotential d μ x := by
    apply lintegral_congr_ae
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (newtonianFundamental_nonneg d (x - y))]
    exact ofReal_fundamental_eq_kernel_of_ne d hd hy.symm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [hI]
  exact lt_top_iff_ne_top.mpr hU

theorem realNewtonianPotential_eq_toReal_of_potential_ne_top
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) (x : Euclidean d)
    (hU : newtonianPotential d μ x ≠ ∞) :
    realNewtonianPotential d μ x = (newtonianPotential d μ x).toReal := by
  have h := ofReal_realNewtonianPotential_eq_of_no_atom d hd μ x
    (measure_singleton_eq_zero_of_newtonianPotential_ne_top d hd μ x hU)
    (integrable_newtonianFundamental_source_of_potential_ne_top d hd μ x hU)
  rw [← h, ENNReal.toReal_ofReal (realNewtonianPotential_nonneg d μ x)]

end HarmonicMeasure.Potential

