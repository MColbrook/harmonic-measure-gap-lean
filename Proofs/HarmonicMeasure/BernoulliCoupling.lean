module

public import HarmonicMeasure.BernoulliPieceEnergy
public import HarmonicMeasure.CouplingNormalization
public import HarmonicMeasure.MeshAffineSystems

@[expose] public section


/-! The genuine Bernoulli first-digit cross energy is bounded by the actual
source energy and its actual near-diagonal tail. Target probabilities are
not auxiliary choices: they are the actual affine images of the coded law. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

 theorem bernoulliPieceProbability_carried (p : Measure I) [IsProbabilityMeasure p]
    (i : I) (A : Set X) (hA : MeasurableSet A)
    (hinto : ∀ x∈S.attractor,S.maps i x∈A) :
    (S.bernoulliPieceProbability p i : Measure X) Aᶜ=0 := by
  have hm : Measurable (S.maps i) := (Dilation.lipschitzWith (f := S.maps i)).continuous.measurable
  change (S.codedMeasure (bernoulliSequence p)).map (S.maps i) Aᶜ=0
  rw [Measure.map_apply hm hA.compl]
  exact measure_mono_null (fun x hx hK => hx (hinto x hK))
    (S.codedMeasure_carried_by_attractor (bernoulliSequence p))
end HarmonicMeasure.SelfSimilar.SimilaritySystem

namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [Fintype I] [DecidableEq I]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option backward.isDefEq.respectTransparency false in
 theorem meshAffineSystem_piece_probability_carried
    (z : I → X) (m : I → NNReal) (hm : ∀ i,m i≠0) (hsmall : ∀ i,m i ≤ 1)
    (hz : ∀ i,‖z i‖ ≤ (1/4 : ℝ))
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) < dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal) ≤ L) (p : Measure I) [IsProbabilityMeasure p] (i : I) :
    ((meshAffineSystem z m hm hsmall hz hsep L hL).bernoulliPieceProbability p i : Measure X)
      (Metric.closedBall (z i) ((m i : ℝ)/(2*(L : ℝ))))ᶜ=0 := by
  let S := meshAffineSystem z m hm hsmall hz hsep L hL
  apply S.bernoulliPieceProbability_carried p i _ isClosed_closedBall.measurableSet
  intro x hx
  have hpiece := affineSystem_piece_ball z (meshRatio m L)
    (meshRatio_ne_zero m hm L hL) hz (meshRatio_le_quarter m hsmall L hL)
    (meshRatio_separation z m hsep L hL) i ⟨x,hx,rfl⟩
  simpa only [S,meshAffineSystem,meshRatio,NNReal.coe_div,div_div,mul_comm (L : ℝ) 2] using hpiece

set_option backward.isDefEq.respectTransparency false in
 theorem exists_mesh_bernoulli_cross_energy_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (a R ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ C : I → Set X,∀ hC : ∀ i,MeasurableSet (C i),
      ∀ hd : Pairwise (fun i j => Disjoint (C i) (C j)),
      ∀ hmass : μ (⋃ i,C i)≠0,
      ∀ z : I → X,∀ m : I → NNReal,∀ hm : ∀ i,m i≠0,
      ∀ hsmall : ∀ i,m i ≤ 1,∀ hz : ∀ i,‖z i‖ ≤ (1/4 : ℝ),
      ∀ hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) < dist (z i) (z j),
      ∀ k : ℝ,∀ L : NNReal,∀ hL : (4 : NNReal) ≤ L,
      (∀ i,(m i : ℝ) ≤ k) → (∀ i,∀ x∈C i,dist x (z i) ≤ m i) →
      (∀ i j,i≠j → ∀ x∈C i,∀ y∈C j,dist x y ≤ R) → 4*k < δ →
      (meshAffineSystem z m hm hsmall hz hsep L hL).bernoulliCrossEnergy q
        (cellProbability μ C hC hd hmass : Measure I) ≤
          ((6 : ENNReal)^q*localRieszEnergy q μ (a/2)+
            rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2)/(μ (⋃ i,C i))^2 := by
  obtain ⟨δ,hδ,hbound⟩ := exists_normalized_coupling_bound (I := I) μ q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro C hC hd hmass z m hm hsmall hz hsep k L hL hmk hball hR hsmallk
  let S := meshAffineSystem z m hm hsmall hz hsep L hL
  rw [S.bernoulliCrossEnergy_eq_piece_sum]
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLtwo : (2 : ℝ) ≤ L := by linarith
  have hb := hbound C hC hd hmass z (fun i => (m i : ℝ)) k (L : ℝ)
    (fun i => (m i).property) hmk hLtwo (fun i j hij => (hsep i j hij).le)
    hball hR hsmallk (S.bernoulliPieceProbability (cellProbability μ C hC hd hmass : Measure I))
    (fun i => meshAffineSystem_piece_probability_carried z m hm hsmall hz hsep L hL _ i)
  convert hb using 1 <;> simp only [S,meshAffineSystem,nearRieszKernel_integral_eq_local]
  apply Finset.sum_congr
  · ext ij
    simp
  · intro ij _
    rfl

end HarmonicMeasure.Approximation
