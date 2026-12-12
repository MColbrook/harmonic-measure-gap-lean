module

public import HarmonicMeasureAnalytic.Brownian
public import HarmonicMeasure.MeasureDimension

@[expose] public section


/-!
# The paper's actual harmonic-measure dimension supremum

The supremum ranges over all proper open connected Euclidean domains, every
pole inside the domain, and exactly the nonzero Brownian exit measures.
Its extended nonnegative value is proved finite from the ambient dimension
before taking its real value. No target harmonic-measure estimate is included
in the definition or assumed by the elementary supremum lemmas.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace HarmonicMeasure.Analytic

/-- A domain in the source convention: nonempty, connected, open and proper. -/
structure ProperDomain (d : ℕ) where
  carrier : Set (Euclidean d)
  isOpen : IsOpen carrier
  isConnected : IsConnected carrier
  proper : carrier ≠ univ

/-- The supremum over actual nonzero harmonic exit measures, in ENNReal. -/
def dimensionSupENNReal (d : ℕ) : ℝ≥0∞ :=
  ⨆ U : ProperDomain d, ⨆ x : Euclidean d, ⨆ (_hx : x ∈ U.carrier),
    ⨆ (_hμ : harmonicMeasure U.carrier U.isOpen x ≠ 0),
      upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)

theorem dimensionSupENNReal_le_ambient (d : ℕ) : dimensionSupENNReal d ≤ d := by
  refine iSup_le fun U => iSup_le fun x => iSup_le fun _hx => iSup_le fun _hμ => ?_
  exact upperHausdorffDim_euclidean_le d _

theorem dimensionSupENNReal_ne_top (d : ℕ) : dimensionSupENNReal d ≠ ⊤ :=
  ne_of_lt ((dimensionSupENNReal_le_ambient d).trans_lt (by simp))

/-- `D_d` from the paper, as a real number after proving finiteness. -/
def dimensionSup (d : ℕ) : ℝ := (dimensionSupENNReal d).toReal

/-- Bourgain's constant `b_d=d-D_d`, with the genuine dimension supremum. -/
def bourgainConstant (d : ℕ) : ℝ := d - dimensionSup d

theorem dimensionSup_nonnegative (d : ℕ) : 0 ≤ dimensionSup d := ENNReal.toReal_nonneg

theorem dimensionSup_le_ambient (d : ℕ) : dimensionSup d ≤ d := by
  have h := (ENNReal.toReal_le_toReal (dimensionSupENNReal_ne_top d)
    (by simp : (d : ℝ≥0∞) ≠ ⊤)).mpr (dimensionSupENNReal_le_ambient d)
  simpa only [dimensionSup, ENNReal.toReal_natCast] using h

theorem harmonic_dimension_le_sup {d : ℕ} (U : ProperDomain d) (x : Euclidean d)
    (hx : x ∈ U.carrier) (hμ : harmonicMeasure U.carrier U.isOpen x ≠ 0) :
    (upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)).toReal ≤ dimensionSup d := by
  have h : upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x) ≤ dimensionSupENNReal d :=
    le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hμ le_rfl)))
  exact (ENNReal.toReal_le_toReal (upperHausdorffDim_euclidean_ne_top d _)
    (dimensionSupENNReal_ne_top d)).mpr h

/-- A nonnegative uniform bound for all genuine exit measures bounds `D_d`. -/
theorem dimensionSup_le_of_forall {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ (U : ProperDomain d) (x : Euclidean d), x ∈ U.carrier →
      harmonicMeasure U.carrier U.isOpen x ≠ 0 →
      (upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)).toReal ≤ s) :
    dimensionSup d ≤ s := by
  have hsup : dimensionSupENNReal d ≤ ENNReal.ofReal s := by
    refine iSup_le fun U => iSup_le fun x => iSup_le fun hx => iSup_le fun hμ => ?_
    apply (ENNReal.toReal_le_toReal (upperHausdorffDim_euclidean_ne_top d _)
      ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hs] using h U x hx hμ
  have hreal := (ENNReal.toReal_le_toReal (dimensionSupENNReal_ne_top d)
    ENNReal.ofReal_ne_top).mpr hsup
  simpa only [dimensionSup, ENNReal.toReal_ofReal hs] using hreal

/-- This universal property exposes the complete domain/pole/nonzero scope. -/
theorem dimensionSup_le_iff {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    dimensionSup d ≤ s ↔
      ∀ (U : ProperDomain d) (x : Euclidean d), x ∈ U.carrier →
        harmonicMeasure U.carrier U.isOpen x ≠ 0 →
        (upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)).toReal ≤ s := by
  constructor
  · intro h U x hx hμ
    exact (harmonic_dimension_le_sup U x hx hμ).trans h
  · exact dimensionSup_le_of_forall hs


end HarmonicMeasure.Analytic
