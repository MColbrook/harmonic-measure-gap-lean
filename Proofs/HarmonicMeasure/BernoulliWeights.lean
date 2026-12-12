module

public import HarmonicMeasure.BernoulliSequence

@[expose] public section


/-! Actual finite alphabet probabilities with prescribed real weights, including
zero weights. Adapted from FractalGeometry.Symbolic.BernoulliMeasure at revision
2f3f2589cf364811ba240b2195a583cd2228f870, Apache-2.0. Exact source hash,
licence and adaptation details are recorded in `docs/attribution.md`. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def finiteWeightMeasure (p : I → ℝ) : Measure I :=
  ∑ i,ENNReal.ofReal (p i) • Measure.dirac i

theorem finiteWeightMeasure_singleton (p : I → ℝ) (i : I) :
    finiteWeightMeasure p {i}=ENNReal.ofReal (p i) := by
  classical
  simp [finiteWeightMeasure,Set.indicator_apply,eq_comm]

theorem finiteWeightMeasure_real_singleton {p : I → ℝ} (i : I) (hp : 0≤p i) :
    (finiteWeightMeasure p).real {i}=p i := by
  rw [measureReal_def,finiteWeightMeasure_singleton,ENNReal.toReal_ofReal hp]

theorem finiteWeightMeasure_isProbability {p : I → ℝ} (hp : ∀ i,0≤p i)
    (hsum : ∑ i,p i=1) : IsProbabilityMeasure (finiteWeightMeasure p) := by
  constructor
  have h : (∑ i,ENNReal.ofReal (p i))=1 := by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hsum,ENNReal.ofReal_one]
  simpa [finiteWeightMeasure] using h

def finiteWeightProbability (p : I → ℝ) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1) :
    ProbabilityMeasure I := ⟨finiteWeightMeasure p,finiteWeightMeasure_isProbability hp hsum⟩

theorem bernoulli_weighted_prefix (p : I → ℝ) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    {n : ℕ} (w : Fin n → I) :
    bernoulliSequence (finiteWeightProbability p hp hsum : Measure I) (futureCylinder w)=
      ∏ j,ENNReal.ofReal (p (w j)) := by
  rw [bernoulli_futureCylinder]
  exact Finset.prod_congr rfl (fun j _ => finiteWeightMeasure_singleton p (w j))

end HarmonicMeasure.Symbolic
