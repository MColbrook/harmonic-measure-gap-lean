module

public import HarmonicMeasure.CoarseSites
public import HarmonicMeasure.FineCoverMass

@[expose] public section


/-! Closed-set collar loss and the actual fine/coarse assigned domain.
For the original finite measure, a vanishing delta and asymptotically full
retention inside F imply asymptotically full assignment in E. No desired
assigned-mass conclusion is assumed. The Brownian-specific delta choice is
not claimed here. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

 theorem measurableSet_coarseAvailable (E F : Set X) (hE : MeasurableSet E) (δ : ℝ) :
    MeasurableSet (coarseAvailable E F δ) :=
  hE.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt F)).measurableSet

 theorem measure_closed_collar_tendsto_zero (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) (hF : IsClosed F) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ (Metric.cthickening (δ n) F\F)) atTop (𝓝 0) := by
  have hth := (tendsto_measure_cthickening_of_isClosed
    (μ := μ) ⟨1,by norm_num,measure_ne_top μ _⟩ hF).comp hδ
  have hsub : Tendsto (fun n => μ (Metric.cthickening (δ n) F)-μ F) atTop (𝓝 0) := by
    simpa only [Function.comp_def,tsub_self] using ENNReal.Tendsto.sub hth tendsto_const_nhds
      (Or.inr (measure_ne_top μ F))
  apply hsub.congr
  intro n
  exact (measure_sdiff (Metric.self_subset_cthickening F) hF.measurableSet.nullMeasurableSet
    (measure_ne_top μ F)).symm

 theorem measure_missing_coarse_tendsto_zero (μ : Measure X) [IsFiniteMeasure μ]
    (E F : Set X) (hF : IsClosed F) (hFne : F.Nonempty)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ (E\(F∪coarseAvailable E F (δ n)))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (measure_closed_collar_tendsto_zero μ F hF δ hδ)
    (Eventually.of_forall (fun _ => bot_le))
  apply Eventually.of_forall
  intro n
  apply measure_mono
  intro x hx
  have hxF : x∉F := fun h => hx.2 (Or.inl h)
  have hinf : Metric.infDist x F<δ n := lt_of_not_ge (fun h => hx.2 (Or.inr ⟨hx.1,h⟩))
  exact ⟨Metric.thickening_subset_cthickening (δ n) F
    ((Metric.mem_thickening_iff_infDist_lt hFne).mpr hinf),hxF⟩

 theorem measure_missing_assigned_tendsto_zero (μ : Measure X) [IsFiniteMeasure μ]
    (E F : Set X) (hF : IsClosed F) (hFne : F.Nonempty)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (Fn : ℕ → Set X)
    (hmiss : Tendsto (fun n => μ (F\Fn n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (E\(Fn n∪coarseAvailable E F (δ n)))) atTop (𝓝 0) := by
  have hup : Tendsto (fun n => μ (F\Fn n)+μ (E\(F∪coarseAvailable E F (δ n))))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hmiss.add (measure_missing_coarse_tendsto_zero μ E F hF hFne δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall (fun _ => bot_le))
  apply Eventually.of_forall
  intro n
  have hsub : E\(Fn n∪coarseAvailable E F (δ n))⊆
      (F\Fn n)∪(E\(F∪coarseAvailable E F (δ n))) := by
    intro x hx
    by_cases hxF : x∈F
    · exact Or.inl ⟨hxF,fun h => hx.2 (Or.inl h)⟩
    · exact Or.inr ⟨hx.1,fun h => h.elim hxF (fun hc => hx.2 (Or.inr hc))⟩
  exact (measure_mono hsub).trans (measure_union_le _ _)

 theorem assigned_domain_mass_tendsto_one (μ : Measure X) [IsProbabilityMeasure μ]
    (E F : Set X) (hE : MeasurableSet E) (hEfull : μ Eᶜ=0)
    (hF : IsClosed F) (hFne : F.Nonempty) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (Fn : ℕ → Set X) (hFn : ∀ᶠ n in atTop,MeasurableSet (Fn n))
    (hmiss : Tendsto (fun n => μ (F\Fn n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (Fn n∪coarseAvailable E F (δ n))) atTop (𝓝 1) := by
  exact probability_good_mass_tendsto_one_eventually μ E hEfull _
    (hFn.mono (fun n hn => hn.union (measurableSet_coarseAvailable E F hE (δ n))))
    (measure_missing_assigned_tendsto_zero μ E F hF hFne δ hδ Fn hmiss)

 theorem disjoint_F_coarseAvailable (E F : Set X) {δ : ℝ} (hδ : 0<δ) :
    Disjoint F (coarseAvailable E F δ) := by
  apply Set.disjoint_left.mpr
  intro x hxF hxC
  have hh := hxC.2
  change δ≤Metric.infDist x F at hh
  rw [Metric.infDist_zero_of_mem hxF] at hh
  exact (not_le_of_gt hδ) hh

end HarmonicMeasure.Approximation
