module

public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-! A finite-measure matching event with one vanishing source error and an
independently proved target-mass upper bound has both errors tending to zero.
No independence, positivity of the source mass, or target-mass convergence
is assumed. This lemma is used with the literal Brownian events. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

theorem matching_mass_limits_of_source_error
    (ν : Measure X) [IsFiniteMeasure ν] (H : Set X) (Hn A : ℕ → Set X)
    (hA : ∀ n,MeasurableSet (A n))
    (hSource : ∀ n,A n⊆H) (hTarget : ∀ n,A n⊆Hn n)
    (hError : Tendsto (fun n => ν (H\A n)) atTop (𝓝 0))
    (hUpper : limsup (fun n => ν (Hn n)) atTop ≤ ν H) :
    Tendsto (fun n => ν (A n)) atTop (𝓝 (ν H)) ∧
      Tendsto (fun n => ν (Hn n)) atTop (𝓝 (ν H)) ∧
      Tendsto (fun n => ν (Hn n\A n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ν (H\A n)+ν (Hn n\A n)) atTop (𝓝 0) := by
  have hDifference (n : ℕ) : ν (H\A n)=ν H-ν (A n) :=
    measure_sdiff (hSource n) (hA n).nullMeasurableSet (measure_ne_top ν _)
  have hAconv : Tendsto (fun n => ν (A n)) atTop (𝓝 (ν H)) :=
    (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top ν H)
      (fun n => measure_mono (hSource n))).mp
      (hError.congr' (Eventually.of_forall hDifference))
  have hLower : ν H ≤ liminf (fun n => ν (Hn n)) atTop := by
    have hb : liminf (fun n => ν (A n)) atTop ≤ liminf (fun n => ν (Hn n)) atTop :=
      liminf_le_liminf (Eventually.of_forall (fun n => measure_mono (μ := ν) (hTarget n)))
    rwa [hAconv.liminf_eq] at hb
  have hHconv := tendsto_of_le_liminf_of_limsup_le hLower hUpper
  have hTargetConv : Tendsto (fun n => ν (Hn n\A n)) atTop (𝓝 0) := by
    have hs := ENNReal.Tendsto.sub hHconv hAconv (Or.inl (measure_ne_top ν H))
    simp only [tsub_self] at hs
    exact hs.congr' (Eventually.of_forall (fun n =>
      (measure_sdiff (hTarget n) (hA n).nullMeasurableSet (measure_ne_top ν _)).symm))
  refine ⟨hAconv,hHconv,hTargetConv,?_⟩
  simpa only [add_zero] using hError.add hTargetConv

end HarmonicMeasure.Approximation
