module

public import HarmonicMeasure.BrownianDimensionExhaustion
public import NativeSemanticBridge

@[expose] public section


/-! Manuscript lines172-173: restricting the literal Brownian harmonic-
measure dimension supremum to bounded proper open connected domains leaves
it unchanged. The event and measure/dimension exhaustion is proved by the
preceding modules. NativeSemanticBridge is the earlier kernel-proved value
identity for the canonical measurable space; it uses no native execution. -/
noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Analytic

def boundedDimensionSupENNReal (d : ℕ) : ENNReal :=
  ⨆ U : ProperDomain d,⨆ (_hB : Bornology.IsBounded U.carrier),
    ⨆ x : Euclidean d,⨆ (_hx : x∈U.carrier),
      ⨆ (_hμ : harmonicMeasure U.carrier U.isOpen x≠0),
        HarmonicMeasure.upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)

set_option backward.isDefEq.respectTransparency false in
theorem boundedDimensionSupENNReal_eq_dimensionSupENNReal (d : ℕ) :
    boundedDimensionSupENNReal d=dimensionSupENNReal d := by
  apply le_antisymm
  · unfold boundedDimensionSupENNReal
    refine iSup_le fun U => iSup_le fun _hB => iSup_le fun x => iSup_le fun hx => iSup_le fun hμ => ?_
    exact le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hμ le_rfl)))
  · unfold dimensionSupENNReal
    refine iSup_le fun U => iSup_le fun x => iSup_le fun hx => iSup_le fun _hμ => ?_
    rw [HarmonicMeasure.Heat.native_harmonicMeasure_eq_brownianExitLaw]
    obtain ⟨N,hdata,hDim⟩ := HarmonicMeasure.Heat.exists_bounded_domain_dimension_exhaustion
      d U.carrier U.isOpen U.proper x hx
    apply hDim.trans
    refine iSup_le fun n => ?_
    let V : ProperDomain d :=
      ⟨connectedComponentIn (U.carrier∩Metric.ball (0 : Ambient d) (((n+N : ℕ) : ℝ)+1)) x,
        (hdata n).1,(hdata n).2.1,(hdata n).2.2.2.1⟩
    have hVbound : Bornology.IsBounded V.carrier := (hdata n).2.2.1
    have hxV : x∈V.carrier := (hdata n).2.2.2.2
    change HarmonicMeasure.upperHausdorffDim (HarmonicMeasure.Heat.brownianExitLaw d V.carrier V.isOpen x) ≤ _
    by_cases hzero : HarmonicMeasure.Heat.brownianExitLaw d V.carrier V.isOpen x=0
    · rw [hzero]
      have hzeroDim : HarmonicMeasure.upperHausdorffDim (0 : Measure (Ambient d)) ≤ 0 := by
        simpa only [dimH_empty] using
          (HarmonicMeasure.upperHausdorffDim_le_of_full (μ := (0 : Measure (Ambient d)))
            MeasurableSet.empty (by simp))
      exact hzeroDim.trans bot_le
    · have hNonzero : harmonicMeasure V.carrier V.isOpen x≠0 := by
        simpa only [HarmonicMeasure.Heat.native_harmonicMeasure_eq_brownianExitLaw] using hzero
      have hb : HarmonicMeasure.upperHausdorffDim (harmonicMeasure V.carrier V.isOpen x) ≤
          boundedDimensionSupENNReal d :=
        le_iSup_of_le V (le_iSup_of_le hVbound (le_iSup_of_le x
          (le_iSup_of_le hxV (le_iSup_of_le hNonzero le_rfl))))
      simpa only [HarmonicMeasure.Heat.native_harmonicMeasure_eq_brownianExitLaw] using hb

theorem boundedDimensionSupENNReal_le_ambient (d : ℕ) : boundedDimensionSupENNReal d ≤ d := by
  rw [boundedDimensionSupENNReal_eq_dimensionSupENNReal]
  exact dimensionSupENNReal_le_ambient d

def boundedDimensionSup (d : ℕ) : ℝ := (boundedDimensionSupENNReal d).toReal

theorem boundedDimensionSup_eq_dimensionSup (d : ℕ) : boundedDimensionSup d=dimensionSup d := by
  unfold boundedDimensionSup dimensionSup
  rw [boundedDimensionSupENNReal_eq_dimensionSupENNReal]

end HarmonicMeasure.Analytic
