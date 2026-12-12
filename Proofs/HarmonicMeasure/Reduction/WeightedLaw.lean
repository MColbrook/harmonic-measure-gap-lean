module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section


/-!
Actual normalized densities and their pushforward laws.  This file supplies
measure-theoretic transport only; it assumes no desired curvature or minorant
expectation inequalities.  Attribution: the density and map integration and
integrability theorems below are existing Mathlib proofs.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace HarmonicMeasure.Reduction

variable {X : Type*} [MeasurableSpace X]

def totalWeight (μ : Measure X) (w : X → ℝ) : ℝ := ∫ x, w x ∂μ

def normalizedDensity (μ : Measure X) (w : X → ℝ) (x : X) : ℝ :=
  (totalWeight μ w)⁻¹ * w x

def normalizedWeightMeasure (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (normalizedDensity μ w x))

def weightedLaw (μ : Measure X) (w : X → ℝ) (h : X → ℝ) : Measure ℝ :=
  Measure.map h (normalizedWeightMeasure μ w)

theorem normalizedDensity_nonnegative (μ : Measure X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hZ : 0 < totalWeight μ w) (x : X) :
    0 ≤ normalizedDensity μ w x :=
  mul_nonneg (inv_nonneg.mpr hZ.le) (hw x)

theorem integral_normalizedDensity (μ : Measure X) (w : X → ℝ)
    (hZ : 0 < totalWeight μ w) :
    ∫ x, normalizedDensity μ w x ∂μ = 1 := by
  simp only [normalizedDensity, integral_const_mul]
  change (totalWeight μ w)⁻¹ * totalWeight μ w = 1
  exact inv_mul_cancel₀ hZ.ne'

theorem normalizedWeightMeasure_isProbability (μ : Measure X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (hZ : 0 < totalWeight μ w) :
    IsProbabilityMeasure (normalizedWeightMeasure μ w) := by
  constructor
  rw [normalizedWeightMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hd : Integrable (normalizedDensity μ w) μ := hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _
    (normalizedDensity_nonnegative μ w hw hZ))]
  rw [integral_normalizedDensity μ w hZ]
  simp

theorem weightedLaw_isProbability (μ : Measure X) (w : X → ℝ) (h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) : IsProbabilityMeasure (weightedLaw μ w h) := by
  let _ := normalizedWeightMeasure_isProbability μ w hw hi hZ
  constructor
  rw [weightedLaw, Measure.map_apply hh MeasurableSet.univ]
  simp

theorem integral_normalizedWeightMeasure (μ : Measure X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (F : X → ℝ) :
    ∫ x, F x ∂normalizedWeightMeasure μ w =
      (totalWeight μ w)⁻¹ * ∫ x, w x * F x ∂μ := by
  have hd : Measurable (fun x => ENNReal.ofReal (normalizedDensity μ w x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hm)
  rw [normalizedWeightMeasure,
    integral_withDensity_eq_integral_toReal_smul
      hd
      (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (normalizedDensity_nonnegative μ w hw hZ _)]
  simp only [smul_eq_mul, normalizedDensity, mul_assoc, integral_const_mul]

theorem integral_weightedLaw (μ : Measure X) (w : X → ℝ) (h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (B : ℝ → ℝ) (hB : Measurable B) :
    ∫ y, B y ∂weightedLaw μ w h =
      (totalWeight μ w)⁻¹ * ∫ x, w x * B (h x) ∂μ := by
  rw [weightedLaw, integral_map hh.aemeasurable hB.aestronglyMeasurable]
  exact integral_normalizedWeightMeasure μ w hw hm hZ _

theorem integrable_normalizedWeightMeasure_iff (μ : Measure X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (F : X → ℝ) :
    Integrable F (normalizedWeightMeasure μ w) ↔
      Integrable (fun x => w x * F x) μ := by
  have hd : Measurable (fun x => ENNReal.ofReal (normalizedDensity μ w x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hm)
  rw [normalizedWeightMeasure,
    integrable_withDensity_iff_integrable_smul'
      hd
      (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (normalizedDensity_nonnegative μ w hw hZ _)]
  simp only [smul_eq_mul, normalizedDensity, mul_assoc]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hZ.ne')) _

theorem integrable_weightedLaw_iff (μ : Measure X) (w : X → ℝ) (h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (B : ℝ → ℝ) (hB : Measurable B) :
    Integrable B (weightedLaw μ w h) ↔
      Integrable (fun x => w x * B (h x)) μ := by
  rw [weightedLaw, integrable_map_measure hB.aestronglyMeasurable hh.aemeasurable]
  exact integrable_normalizedWeightMeasure_iff μ w hw hm hZ _

end HarmonicMeasure.Reduction

