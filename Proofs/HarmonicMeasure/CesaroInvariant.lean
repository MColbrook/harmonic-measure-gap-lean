module

public import HarmonicMeasure.CesaroPushforward

public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


/-!
# Actual Cesaro cluster points and continuous-test invariance

The weak cluster point is obtained by compactness, not postulated. The
asymptotic telescope reuses pinned Mathlib's Birkhoff-average theorem and the
actual-probability integration bound. This is the general-law version of the
Mathlib Krylov--Bogolyubov construction of Parker and Viana Reis.
-/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]

def cesaroProbability (f : Y → Y) (hf : Continuous f)
    (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) : ProbabilityMeasure Y :=
  ⟨cesaroPush f μ n,cesaroPush_isProbability f hf.measurable μ n⟩

theorem tendsto_integral_comp_sub_integral_cesaroPush
    (f : Y → Y) (hf : Continuous f) (μ : Measure Y) [IsProbabilityMeasure μ]
    (g : Y →ᵇ ℝ) :
    Tendsto (fun n : ℕ => (∫ y,(g ∘ f) y ∂cesaroPush f μ n)-
      ∫ y,g y ∂cesaroPush f μ n) atTop (𝓝 0) := by
  let T : Measure Y → Measure Y := fun ν => ν.map f
  let G : Measure Y → ℝ := fun ν => ∫ y,g y ∂ν
  have hsubset : range (fun n : ℕ => G (T^[n] μ))⊆closedBall (0 : ℝ) ‖g‖ := by
    rintro z ⟨n,rfl⟩
    simpa only [mem_closedBall,dist_zero_right] using integral_iterate_map_norm_le f hf μ g n
  have hbounded : Bornology.IsBounded (range (fun n : ℕ => G (T^[n] μ))) :=
    isBounded_closedBall.subset hsubset
  have hlim := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ hbounded)
  have heq : (fun ν : Measure Y => ∫ y,(g.compContinuous ⟨f,hf⟩) y ∂ν)=G ∘ T := by
    funext ν
    exact (integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm
  change Tendsto (fun n : ℕ => (∫ y,(g.compContinuous ⟨f,hf⟩) y ∂cesaroPush f μ n)-
    ∫ y,g y ∂cesaroPush f μ n) atTop (𝓝 0)
  simp_rw [integral_cesaroPush f hf μ,heq]
  change Tendsto (fun n : ℕ => birkhoffAverage NNReal T (G ∘ T) (n+1) μ-
    birkhoffAverage NNReal T G (n+1) μ) atTop (𝓝 0)
  simpa only [birkhoffAverage_comp_apply,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)] using hlim

/-- Genuine compactness produces an actual Cesaro weak cluster law. Every
bounded continuous test has the exact invariance identity at that law. -/
theorem exists_cesaro_cluster_integral_invariant [T2Space Y] [CompactSpace Y]
    (f : Y → Y) (hf : Continuous f) (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∃ ν : ProbabilityMeasure Y,
      MapClusterPt ν atTop (cesaroProbability f hf μ) ∧
      ∀ g : Y →ᵇ ℝ,(∫ y,(g ∘ f) y ∂ν)=∫ y,g y ∂ν := by
  obtain ⟨ν,_,hν⟩ := isCompact_univ.exists_mapClusterPt
    (u := cesaroProbability f hf μ) (f := atTop) (by simp)
  refine ⟨ν,hν,?_⟩
  intro g
  exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hν
    (tendsto_integral_comp_sub_integral_cesaroPush f hf μ g)

end HarmonicMeasure.Symbolic
