module

public import HarmonicMeasure.CouplingPartition

@[expose] public section


/-! Pure finite summation helper. Its per-pair comparison is an explicit
hypothesis; the geometric applications derive that hypothesis with one
uniform modulus before the size of the finite alphabet is chosen. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I] [DecidableEq I]

 theorem coupling_partition_sum_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (a ε : ℝ) (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (ν : I → ProbabilityMeasure X)
    (hpair : ∀ i j,i≠j →
      μ (C i)*μ (C j)*(∫⁻ x,rieszKernel q x.1 x.2 ∂(ν i : Measure X).prod (ν j : Measure X)) ≤
        (6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂(μ.restrict (C i)).prod (μ.restrict (C j)))+
        (∫⁻ x,rieszKernel q x.1 x.2 ∂(μ.restrict (C i)).prod (μ.restrict (C j)))+
        ENNReal.ofReal ε*μ (C i)*μ (C j)) :
    (∑ p∈(Finset.univ : Finset (I×I)).filter (fun p => p.1≠p.2),
      μ (C p.1)*μ (C p.2)*(∫⁻ x,rieszKernel q x.1 x.2 ∂(ν p.1 : Measure X).prod (ν p.2 : Measure X))) ≤
      (6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)+
      rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2 := by
  let s := (Finset.univ : Finset (I×I)).filter (fun p => p.1≠p.2)
  let N := fun p : I×I => ∫⁻ x,nearRieszKernel q a x ∂(μ.restrict (C p.1)).prod (μ.restrict (C p.2))
  let E := fun p : I×I => ∫⁻ x,rieszKernel q x.1 x.2 ∂(μ.restrict (C p.1)).prod (μ.restrict (C p.2))
  calc
    _≤∑ p∈s,((6 : ENNReal)^q*N p+E p+ENNReal.ofReal ε*μ (C p.1)*μ (C p.2)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpair p.1 p.2 (Finset.mem_filter.mp hp).2
    _=(6 : ENNReal)^q*(∑ p∈s,N p)+(∑ p∈s,E p)+
        ENNReal.ofReal ε*(∑ p∈s,μ (C p.1)*μ (C p.2)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    _≤(6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)+
        rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2 := by
      have hN := sum_prod_restrict_lintegral_le μ C hC hd s (nearRieszKernel q a)
      have hE := sum_prod_restrict_lintegral_le μ C hC hd s (fun x => rieszKernel q x.1 x.2)
      have hM := sum_disjoint_cell_pair_mass_le μ C hC hd s
      dsimp only [rieszEnergy]
      gcongr

end HarmonicMeasure.Approximation
