module

public import HarmonicMeasure.DyadicBadSteps
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Actual dyadic information is finite at almost every sampled point. A real
ball-growth exponent yields the source's uniform linear lower bound a_j>=sj-C
at all levels almost everywhere, with an explicit constant independent of j. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def dyadicInformation (d j : ℕ) (μ : Measure (GridSpace d)) (x : GridSpace d) : ℝ :=
  -Real.log (dyadicMass d j μ x).toReal/Real.log 2

 theorem ae_dyadicMass_ne_zero (d j : ℕ) (μ : Measure (GridSpace d)) :
    ∀ᵐ x ∂μ,dyadicMass d j μ x≠0 := by
  let Z : Set (GridSpace d) := ⋃ a : Fin d → ℤ,
    if μ (dyadicCube d j a)=0 then dyadicCube d j a else ∅
  have hZ : μ Z=0 := by
    apply measure_iUnion_null
    intro a
    split_ifs with h <;>simp_all
  apply ae_iff.mpr
  apply measure_mono_null _ hZ
  intro x hx
  change ¬dyadicMass d j μ x≠0 at hx
  have hz : μ (dyadicCube d j (dyadicIndex d j x))=0 := not_not.mp hx
  exact Set.mem_iUnion.mpr ⟨dyadicIndex d j x,by rw [ite_eq_left hz];rfl⟩

 theorem dyadicCube_subset_ball_at_point (d j : ℕ) (a : Fin d → ℤ)
    {x : GridSpace d} (hx : x∈dyadicCube d j a) :
    dyadicCube d j a⊆Metric.closedBall x (Real.sqrt d*(2 : ℝ)^(-((j : ℤ)))) := by
  intro y hy
  exact dyadicCube_dist d j a hy hx

 theorem dyadicMass_le_of_ball_growth (d : ℕ) (hd : 0<d) (μ : Measure (GridSpace d))
    (C s : ℝ) (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (C*r^s))
    (j : ℕ) (x : GridSpace d) :
    dyadicMass d j μ x≤ENNReal.ofReal (C*(Real.sqrt d*(2 : ℝ)^(-((j : ℤ))))^s) := by
  have hr : 0<Real.sqrt d*(2 : ℝ)^(-((j : ℤ))) :=
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hd)) (by positivity)
  exact (measure_mono (dyadicCube_subset_ball_at_point d j (dyadicIndex d j x) rfl)).trans
    (hg x _ hr)

 theorem ae_dyadicInformation_lower (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (C*r^s)) :
    ∀ᵐ x ∂μ,∀ j : ℕ,s*(j : ℝ)-Real.log (C*(Real.sqrt d)^s)/Real.log 2≤
      dyadicInformation d j μ x := by
  rw [ae_all_iff]
  intro j
  filter_upwards [ae_dyadicMass_ne_zero d j μ] with x hx
  have hmpos : 0<(dyadicMass d j μ x).toReal :=
    ENNReal.toReal_pos hx (measure_ne_top μ _)
  have hb := dyadicMass_le_of_ball_growth d hd μ C s hg j x
  have hreal : (dyadicMass d j μ x).toReal≤C*(Real.sqrt d*(2 : ℝ)^(-((j : ℤ))))^s := by
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    simpa only [ENNReal.toReal_ofReal (by positivity : 0≤C*(Real.sqrt d*(2 : ℝ)^(-((j : ℤ))))^s)] using hb'
  have hlog := Real.log_le_log hmpos hreal
  have hsqrt : 0<Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hp : (0 : ℝ)<2^(-((j : ℤ))) := by positivity
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (mul_pos hsqrt hp) s).ne',
    Real.log_rpow (mul_pos hsqrt hp),Real.log_mul hsqrt.ne' hp.ne',
    Real.log_zpow] at hlog
  have hc : Real.log (C*(Real.sqrt d)^s)=Real.log C+s*Real.log (Real.sqrt d) := by
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hsqrt s).ne',Real.log_rpow hsqrt]
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold dyadicInformation
  rw [hc]
  apply (le_div_iff₀ htwo).mpr
  field_simp
  push_cast at hlog
  nlinarith only [hlog]

end HarmonicMeasure.Approximation
