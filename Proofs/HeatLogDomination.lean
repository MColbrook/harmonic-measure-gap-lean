module

public import HeatBallLogarithms
public import ScaledBallLogarithms

@[expose] public section


/-! A true Gaussian-integrable moving-point dominator for the actual heat
vacancy. The coded-measure application derives every small-ball input from
actual stopped cylinders and canonical capacity scaling. The genuine
adjacent mass-ratio input remains explicit pending Lemma2.3. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace NNReal
namespace HarmonicMeasure.Heat

theorem vacancy_negativeLog_gaussian_dominator (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hU : ∀ x,newtonianPotential d μ x≤1) (hmass : 0<μ univ)
    (B : ℝ) (hB : 0≤B)
    (hMass : ∀ y∈K,∀ ρ : ℝ,0<ρ → ρ<1 → 1≤logScale ρ →
      0<(μ (Metric.ball y ρ)).toReal ∧ (-Real.log ((μ (Metric.ball y ρ)).toReal))/logScale ρ≤B) :
    ∃ A : ℝ,0≤A ∧ ∀ (y : Ambient d),y∈K → ∀ (z : Ambient d) (ρ : ℝ),
      0<ρ → ρ<1 → 1≤logScale ρ →
      (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤A*(1+‖z‖^2) := by
  let C0 := Real.log 2+((d : ℝ)/2)*Real.log (4*Real.pi)
  let M := max C0 0
  let A := B+M+2
  have hM : 0≤M := le_max_right _ _
  have hA2 : 2≤A := by dsimp only [A];linarith
  refine ⟨A,by linarith,?_⟩
  intro y hy z ρ hρ hρ1 hL1
  have hL : 0<logScale ρ := by linarith
  obtain ⟨hBall,hBallBound⟩ := hMass y hy ρ hρ hρ1 hL1
  have hPoint := vacancy_negativeLog_upper_from_ball d hd μ K hK hμ hU hmass hρ hρ1 y z hBall
  have hRatio : localLogRatio μ y ρ=(-Real.log ((μ (ball y ρ)).toReal))/logScale ρ := by
    rw [logScale_eq_neg_log,neg_div_neg_eq]
    rfl
  rw [hRatio] at hPoint
  let Q := (1+Real.sqrt 2*‖z‖)^2/2
  have hQ : 0≤Q := by dsimp only [Q];positivity
  have hMScale := mul_le_mul_of_nonneg_left hL1 (add_nonneg hM hQ)
  have hCorrection : (C0+Q)/logScale ρ≤M+Q := by
    apply (div_le_iff₀ hL).mpr
    have hC0 : C0≤M := le_max_left _ _
    nlinarith only [hMScale,hC0]
  have hSq : (Real.sqrt 2*‖z‖)^2=2*‖z‖^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)]
  have hQBound : Q≤2*(1+‖z‖^2) := by
    dsimp only [Q]
    nlinarith only [sq_nonneg (1-Real.sqrt 2*‖z‖),hSq]
  have hAScale := mul_le_mul_of_nonneg_right hA2 (sq_nonneg ‖z‖)
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  change (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤
    (-Real.log ((μ (ball y ρ)).toReal))/logScale ρ-((d : ℝ)-2)+(C0+Q)/logScale ρ at hPoint
  dsimp only [A] at hAScale ⊢
  nlinarith only [hPoint,hBallBound,hCorrection,hQBound,hAScale,hdR]

theorem canonical_coded_negativeLog_gaussian_dominator {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (hHalf : S.attractor⊆Metric.closedBall (0 : Ambient d) (1/2))
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    ∃ A : ℝ,0≤A ∧ ∀ (y : Ambient d),y∈S.attractor → ∀ (z : Ambient d) (ρ : ℝ),
      0<ρ → ρ<1 → 1≤logScale ρ →
      (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤A*(1+‖z‖^2) := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,hU,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hmass : 0<μ univ := by rw [hmassCap];exact pos_iff_ne_zero.mpr hcap
  obtain ⟨B,hB,hMass⟩ := canonical_coded_small_ball_negativeLog_bound d S hd ν hcap hE
    (diameter_le_one_of_half_ball d S.attractor hHalf) p hp hp1 hLower
  exact vacancy_negativeLog_gaussian_dominator d hd μ S.attractor S.attractor_compact hcarrier hU hmass B hB hMass

end HarmonicMeasure.Heat
