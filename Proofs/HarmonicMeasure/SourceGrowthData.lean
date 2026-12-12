module

public import HarmonicMeasure.RestrictionGrowth
public import HarmonicMeasure.DyadicCubes
public import HarmonicMeasure.MeasureGrowthExtraction

@[expose] public section


/-! Genuine manuscript source data extracted from the actual measure
Hausdorff dimension. F is positive compact, the original local bound has
coefficient one, and sigma is exactly Mathlib cond mu F. Its all-centres
all-radii growth is derived rather than assumed. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace HarmonicMeasure.Approximation

 theorem exists_compact_normalized_source_growth (d : ℕ)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : IsCompact E) (hEfull : μ Eᶜ=0)
    (hEunit : ∀ x∈E,‖x‖≤1) (s : NNReal) (hs : 0<s)
    (hsdim : (s : ENNReal)<HarmonicMeasure.upperHausdorffDim μ) :
    ∃ F : Set (GridSpace d),IsCompact F ∧ F⊆E ∧ μ F≠0 ∧ ∃ R : ℝ,0<R ∧
      (∀ y∈F,∀ r : ℝ,0<r → r<R → μ (Metric.ball y r)≤(ENNReal.ofReal r)^(s : ℝ)) ∧
      IsProbabilityMeasure (ProbabilityTheory.cond μ F) ∧
      ProbabilityTheory.cond μ F Fᶜ=0 ∧
      (∀ᵐ x ∂ProbabilityTheory.cond μ F,‖x‖≤1) ∧
      ∃ C : ℝ,0<C ∧ ∀ x r,0<r →
        ProbabilityTheory.cond μ F (Metric.ball x r)≤ENNReal.ofReal (C*r^(s : ℝ)) := by
  obtain ⟨F,hF,hFE,hFmass,R,hR,hgrowth⟩ :=
    HarmonicMeasure.exists_positive_compact_uniform_growth_set_of_full μ s hsdim E
      hE.isClosed.measurableSet hEfull
  have hσ := source_cond_isProbabilityMeasure μ F hFmass
  have hfull := source_cond_full_F μ F hF.isClosed.measurableSet
  have hunit : ∀ᵐ x ∂ProbabilityTheory.cond μ F,‖x‖≤1 :=
    ProbabilityTheory.ae_cond_of_forall_mem hF.isClosed.measurableSet (fun x hx => hEunit x (hFE hx))
  have hsreal : (0 : ℝ)<s := by exact_mod_cast hs
  obtain ⟨C,hC,hσgrowth⟩ := exists_cond_global_ball_growth μ F hF.isClosed.measurableSet
    hFmass (s : ℝ) R hsreal hR hgrowth
  exact ⟨F,hF,hFE,hFmass,R,hR,hgrowth,hσ,hfull,hunit,C,hC,hσgrowth⟩

end HarmonicMeasure.Approximation
