module

public import HarmonicMeasure.BernoulliCoupling
public import HarmonicMeasure.CouplingSummation

@[expose] public section


/-! One genuine near/far modulus is chosen before the finite alphabet size.
This quantifier order is essential for the manuscript approximation, whose
number of actual nearest-centre cells varies with the scale. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

set_option backward.isDefEq.respectTransparency false in
 theorem exists_uniform_fin_mesh_cross_energy_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (a R ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ N : ℕ,∀ C : Fin N → Set X,∀ hC : ∀ i,MeasurableSet (C i),
      ∀ hd : Pairwise (fun i j => Disjoint (C i) (C j)),
      ∀ hmass : μ (⋃ i,C i)≠0,
      ∀ z : Fin N → X,∀ m : Fin N → NNReal,∀ hm : ∀ i,m i≠0,
      ∀ hsmall : ∀ i,m i ≤ 1,∀ hz : ∀ i,‖z i‖ ≤ (1/4 : ℝ),
      ∀ hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) < dist (z i) (z j),
      ∀ k : ℝ,∀ L : NNReal,∀ hL : (4 : NNReal) ≤ L,
      (∀ i,(m i : ℝ) ≤ k) → (∀ i,∀ x∈C i,dist x (z i) ≤ m i) →
      (∀ i j,i≠j → ∀ x∈C i,∀ y∈C j,dist x y ≤ R) → 4*k < δ →
      (meshAffineSystem z m hm hsmall hz hsep L hL).bernoulliCrossEnergy q
        (cellProbability μ C hC hd hmass : Measure (Fin N)) ≤
          ((6 : ENNReal)^q*localRieszEnergy q μ (a/2)+
            rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2)/(μ (⋃ i,C i))^2 := by
  obtain ⟨δ,hδ,hpair⟩ := exists_coupling_pair_integral_bound μ q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro N C hC hd hmass z m hm hsmall hz hsep k L hL hmk hball hR hsmallk
  let S := meshAffineSystem z m hm hsmall hz hsep L hL
  let ν := S.bernoulliPieceProbability (cellProbability μ C hC hd hmass : Measure (Fin N))
  have hν (i : Fin N) : (ν i : Measure X)
      (Metric.closedBall (z i) ((m i : ℝ)/(2*(L : ℝ))))ᶜ=0 :=
    meshAffineSystem_piece_probability_carried z m hm hsmall hz hsep L hL _ i
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLtwo : (2 : ℝ) ≤ L := by linarith
  have hactual (i j : Fin N) (hij : i≠j) :
      μ (C i)*μ (C j)*(∫⁻ x,rieszKernel q x.1 x.2 ∂(ν i : Measure X).prod (ν j : Measure X)) ≤
        (6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂(μ.restrict (C i)).prod (μ.restrict (C j)))+
        (∫⁻ x,rieszKernel q x.1 x.2 ∂(μ.restrict (C i)).prod (μ.restrict (C j)))+
        ENNReal.ofReal ε*μ (C i)*μ (C j) := by
    exact hpair (C i) (C j) (hC i) (hC j) (z i) (z j) (m i : ℝ) (m j : ℝ) k (L : ℝ)
      (m i).property (m j).property (hmk i) (hmk j) hLtwo (hsep i j hij).le
      (hball i) (hball j) (hR i j hij) hsmallk (ν i) (ν j) (hν i) (hν j)
  have hsum := coupling_partition_sum_bound μ q a ε C hC hd ν hactual
  change S.bernoulliCrossEnergy q (cellProbability μ C hC hd hmass : Measure (Fin N)) ≤ _
  rw [S.bernoulliCrossEnergy_eq_piece_sum,cellProbability_pair_sum]
  have hn : (∑ p∈(Finset.univ : Finset ((Fin N)×(Fin N))).filter (fun p => p.1≠p.2),
      μ (C p.1)*μ (C p.2)*(∫⁻ x,rieszKernel q x.1 x.2 ∂(ν p.1 : Measure X).prod (ν p.2 : Measure X)))/
      (μ (⋃ i,C i))^2 ≤ ((6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)+
      rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2)/(μ (⋃ i,C i))^2 := by
    gcongr
  convert hn using 1 <;> simp only [ν,nearRieszKernel_integral_eq_local]
  congr 1
  apply Finset.sum_congr
  · ext ij
    simp
  · intro ij _
    rfl

end HarmonicMeasure.Approximation
