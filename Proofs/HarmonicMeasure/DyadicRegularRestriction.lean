module

public import HarmonicMeasure.DyadicRegularMass
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import HarmonicMeasure.DyadicConditional

@[expose] public section


/-! The actual normalized regular-point restriction in one actual dyadic
atom. Its probability, carrying and full descendant-cube growth are derived.
No Frostman measure, energy or capacity witness is an input. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def regularCell (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (j : ℕ) (a : Fin d → ℤ) : Set (GridSpace d) :=
  dyadicCube d j a∩dyadicRegular d μ t j

 theorem measurableSet_regularCell (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (j : ℕ) (a : Fin d → ℤ) : MeasurableSet (regularCell d μ t j a) :=
  (measurableSet_dyadicCube d j a).inter (measurableSet_dyadicRegular d μ t j)

 def regularCellProbability (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) (hcell : μ (regularCell d μ t j a)≠0) :
    ProbabilityMeasure (GridSpace d) :=
  ⟨(μ (regularCell d μ t j a))⁻¹ • μ.restrict (regularCell d μ t j a),⟨by
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hcell (measure_ne_top μ _)⟩⟩

 theorem regularCellProbability_carried_cell (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) hcell :
    (regularCellProbability d μ t j a hcell : Measure (GridSpace d)) (regularCell d μ t j a)ᶜ=0 := by
  change ((μ (regularCell d μ t j a))⁻¹ • μ.restrict (regularCell d μ t j a)) _=0
  rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_regularCell d μ t j a).compl]
  simp only [compl_inter_self,measure_empty,smul_zero]

 theorem regularCellProbability_carried_source (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) hcell (E : Set (GridSpace d)) (hE : μ Eᶜ=0) :
    (regularCellProbability d μ t j a hcell : Measure (GridSpace d)) Eᶜ=0 := by
  have hr : μ.restrict (regularCell d μ t j a) Eᶜ=0 :=
    le_antisymm ((Measure.restrict_le_self (μ := μ) (s := regularCell d μ t j a) Eᶜ).trans_eq hE) bot_le
  change ((μ (regularCell d μ t j a))⁻¹ • μ.restrict (regularCell d μ t j a)) Eᶜ=0
  rw [Measure.smul_apply,hr,smul_zero]

 theorem regularCellProbability_carried_ball (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) hcell {x : GridSpace d} (hx : x∈dyadicCube d j a) :
    (regularCellProbability d μ t j a hcell : Measure (GridSpace d))
      (Metric.closedBall x (Real.sqrt d*(2 : ℝ)^(-((j : ℤ)))))ᶜ=0 := by
  have hsub : regularCell d μ t j a⊆Metric.closedBall x (Real.sqrt d*(2 : ℝ)^(-((j : ℤ)))) :=
    inter_subset_left.trans (dyadicCube_subset_ball_at_point d j a hx)
  exact measure_mono_null (compl_subset_compl.mpr hsub) (regularCellProbability_carried_cell d μ t j a hcell)

 theorem regularCell_coefficient_ne_top (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) (hcell : μ (regularCell d μ t j a)≠0) :
    μ (dyadicCube d j a)/μ (regularCell d μ t j a)≠∞ := by
  rw [div_eq_mul_inv]
  exact ENNReal.mul_ne_top (measure_ne_top μ _) (ENNReal.inv_ne_top.mpr hcell)

 theorem regularCellProbability_dyadic_bound (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) hcell (k : ℕ) (hjk : j≤k) (b : Fin d → ℤ) :
    (regularCellProbability d μ t j a hcell : Measure (GridSpace d)) (dyadicCube d k b)≤
      (μ (dyadicCube d j a)/μ (regularCell d μ t j a))*
        ENNReal.ofReal ((2 : ℝ)^(-t*(((k-j : ℕ) : ℝ)))) := by
  change (μ (regularCell d μ t j a))⁻¹*
    μ.restrict (regularCell d μ t j a) (dyadicCube d k b)≤_
  rw [Measure.restrict_apply (measurableSet_dyadicCube d k b)]
  by_cases hz : μ (dyadicCube d k b∩regularCell d μ t j a)=0
  · rw [hz,mul_zero]
    exact bot_le
  have hne : (dyadicCube d k b∩regularCell d μ t j a).Nonempty := by
    by_contra h
    apply hz
    rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
  obtain ⟨y,hyK,hyCell⟩ := hne
  have hyP : y∈dyadicCube d j a := hyCell.1
  have hyR : y∈dyadicRegular d μ t j := hyCell.2
  have hP : dyadicIndex d j y=a := hyP
  have hK : dyadicIndex d k y=b := hyK
  have hb := dyadicMass_le_of_regular d μ t j k hjk y hyR
  dsimp only [dyadicMass] at hb
  rw [hP,hK] at hb
  calc
    _ ≤ (μ (regularCell d μ t j a))⁻¹*(μ (dyadicCube d j a)*
        ENNReal.ofReal ((2 : ℝ)^(-t*(((k-j : ℕ) : ℝ))))) :=
      mul_le_mul' le_rfl ((measure_mono inter_subset_left).trans hb)
    _ = _ := by rw [div_eq_mul_inv];ac_rfl

end HarmonicMeasure.Approximation
