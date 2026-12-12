module

public import AnnularBallMass
public import NewtonianCanonical

@[expose] public section


/-! Transfer of genuine stopping-cylinder mass bounds to the canonical
capacitary charge. The scale is the actual Newtonian capacity, proved equal
to the charge mass. Adjacent mass ratios remain the explicit Lemma2.3 input. -/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat

theorem scaled_ball_negativeLog_bound (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (a : ℝ≥0∞) (ha0 : a≠0) (hat : a≠⊤) (y : Ambient d) (ρ B : ℝ)
    (hL1 : 1≤logScale ρ) (hBall : 0<(μ (ball y ρ)).toReal)
    (hBound : (-Real.log ((μ (ball y ρ)).toReal))/logScale ρ≤B) :
    0<((a • μ) (ball y ρ)).toReal ∧
      (-Real.log (((a • μ) (ball y ρ)).toReal))/logScale ρ≤B+max (-Real.log a.toReal) 0 := by
  have ha : 0<a.toReal := ENNReal.toReal_pos ha0 hat
  have hMass : ((a • μ) (ball y ρ)).toReal=a.toReal*(μ (ball y ρ)).toReal := by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  rw [hMass]
  refine ⟨mul_pos ha hBall,?_⟩
  rw [Real.log_mul ha.ne' hBall.ne']
  have hL : 0<logScale ρ := by linarith
  have hBM := (div_le_iff₀ hL).mp hBound
  have hM : 0≤max (-Real.log a.toReal) 0 := le_max_right _ _
  have hMS := mul_le_mul_of_nonneg_left hL1 hM
  have hA : -Real.log a.toReal≤max (-Real.log a.toReal) 0*logScale ρ := by
    nlinarith only [hMS,le_max_left (-Real.log a.toReal) 0]
  apply (div_le_iff₀ hL).mpr
  nlinarith only [hBM,hA]

theorem diameter_le_one_of_half_ball (d : ℕ) (K : Set (Ambient d))
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) : diam K≤1 := by
  simpa only [show (2 : ℝ)*(1/2)=1 by norm_num] using
    Metric.diam_le_of_subset_closedBall (by norm_num : (0 : ℝ)≤1/2) hHalf

theorem canonical_coded_small_ball_negativeLog_bound {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (hDiam : diam S.attractor≤1) (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    ∃ B : ℝ,0≤B ∧ ∀ (y : Ambient d),y∈S.attractor → ∀ ρ : ℝ,0<ρ → ρ<1 → 1≤logScale ρ →
      0<(μ (ball y ρ)).toReal ∧ (-Real.log ((μ (ball y ρ)).toReal))/logScale ρ≤B := by
  dsimp only
  have hCarrier : (S.codedMeasure ν) S.attractorᶜ=0 := by
    change Measure.map S.coding ν S.attractorᶜ=0
    rw [Measure.map_apply S.coding_continuous.measurable S.attractor_compact.measurableSet.compl]
    have he : S.coding ⁻¹' S.attractorᶜ=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx ⟨x,rfl⟩
    rw [he,measure_empty]
  let π : ProbabilityMeasure (Ambient d) := ⟨S.codedMeasure ν,inferInstance⟩
  have hEq := canonicalCapacitaryMeasure_eq_smul_minimizing_probability d hd S.attractor
    S.attractor_compact hcap π hCarrier hE
  have hCapT : newtonianCapacityOn d S.attractor≠⊤ :=
    newtonianCapacityOn_ne_top d S.attractor S.attractor_compact
      (nonempty_of_newtonianCapacityOn_ne_zero d S.attractor hcap)
  obtain ⟨B,hB,hBound⟩ := HarmonicMeasure.Annular.actual_small_ball_negativeLog_bound S ν hDiam p hp hp1 hLower
  refine ⟨B+max (-Real.log (newtonianCapacityOn d S.attractor).toReal) 0,
    add_nonneg hB (le_max_right _ _),?_⟩
  intro y hy ρ hρ hρ1 hL1
  obtain ⟨x,rfl⟩ := hy
  have hData := hBound x ρ hρ hρ1 hL1
  have hScaled := scaled_ball_negativeLog_bound d (S.codedMeasure ν)
    (newtonianCapacityOn d S.attractor) hcap hCapT (S.coding x) ρ B hL1 hData.1 hData.2
  rw [hEq]
  exact hScaled

end HarmonicMeasure.Heat
