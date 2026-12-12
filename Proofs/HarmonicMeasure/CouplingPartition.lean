module

public import HarmonicMeasure.CouplingPairIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section


/-! Finite partition summation of the actual product-measure coupling bound.
The cells are genuinely pairwise disjoint; target-piece probabilities are
only required to be carried by their proved geometric piece balls. No
finite-energy or cross-energy estimate is supplied as a premise. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I] [DecidableEq I]

 theorem coupling_prod_univ (μ ν : Measure X) [SFinite ν] :
    μ.prod ν univ=μ univ*ν univ := by
  rw [←univ_prod_univ,Measure.prod_prod]

 theorem sum_prod_restrict_lintegral_le (μ : Measure X) [SFinite μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (s : Finset (I×I)) (f : X×X → ENNReal) :
    (∑ p∈s,∫⁻ x,f x ∂(μ.restrict (C p.1)).prod (μ.restrict (C p.2)))≤
      ∫⁻ x,f x ∂μ.prod μ := by
  have hprod : Pairwise (fun p r : I×I => Disjoint (C p.1×ˢ C p.2) (C r.1×ˢ C r.2)) := by
    intro p r hpr
    by_cases h : p.1=r.1
    · have h2 : p.2≠r.2 := fun hh => hpr (Prod.ext h hh)
      exact Set.disjoint_prod.mpr (Or.inr (hd h2))
    · exact Set.disjoint_prod.mpr (Or.inl (hd h))
  simp_rw [Measure.prod_restrict]
  rw [←lintegral_biUnion_finset (fun p _ r _ hpr => hprod hpr)
    (fun p _ => (hC p.1).prod (hC p.2)) f]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

 theorem sum_disjoint_cell_pair_mass_le (μ : Measure X) [SFinite μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (s : Finset (I×I)) :
    (∑ p∈s,μ (C p.1)*μ (C p.2))≤(μ univ)^2 := by
  have h := sum_prod_restrict_lintegral_le μ C hC hd s (fun _ => 1)
  simpa only [lintegral_const,one_mul,coupling_prod_univ,
    Measure.restrict_apply_univ,pow_two] using h

 theorem exists_coupling_partition_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (a R ε : ℝ) (ha : 0<a) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ C : I → Set X,(∀ i,MeasurableSet (C i)) →
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      ∀ z : I → X,∀ m : I → ℝ,∀ k L : ℝ,(∀ i,0≤m i) →
      (∀ i,m i≤k) → 2≤L →
      (∀ i j,i≠j → max (m i) (m j)≤dist (z i) (z j)) →
      (∀ i,∀ x∈C i,dist x (z i)≤m i) →
      (∀ i j,i≠j → ∀ x∈C i,∀ y∈C j,dist x y≤R) → 4*k<δ →
      ∀ ν : I → ProbabilityMeasure X,
        (∀ i,(ν i : Measure X) (Metric.closedBall (z i) (m i/(2*L)))ᶜ=0) →
        (∑ p∈(Finset.univ : Finset (I×I)).filter (fun p => p.1≠p.2),
          μ (C p.1)*μ (C p.2)*
            (∫⁻ x,rieszKernel q x.1 x.2 ∂(ν p.1 : Measure X).prod (ν p.2 : Measure X)))≤
          (6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)+
          rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2 := by
  obtain ⟨δ,hδ,hpair⟩ := exists_coupling_pair_integral_bound μ q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro C hC hd z m k L hm hmk hL hsep hball hR hsmall ν hν
  let s := (Finset.univ : Finset (I×I)).filter (fun p => p.1≠p.2)
  let N := fun p : I×I => ∫⁻ x,nearRieszKernel q a x ∂(μ.restrict (C p.1)).prod (μ.restrict (C p.2))
  let E := fun p : I×I => ∫⁻ x,rieszKernel q x.1 x.2 ∂(μ.restrict (C p.1)).prod (μ.restrict (C p.2))
  have hs : ∀ p∈s,p.1≠p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  calc
    _≤∑ p∈s,((6 : ENNReal)^q*N p+E p+ENNReal.ofReal ε*μ (C p.1)*μ (C p.2)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpair (C p.1) (C p.2) (hC _) (hC _) (z p.1) (z p.2)
        (m p.1) (m p.2) k L (hm _) (hm _) (hmk _) (hmk _) hL
        (hsep _ _ (hs _ hp)) (hball _) (hball _) (hR _ _ (hs _ hp)) hsmall
        (ν p.1) (ν p.2) (hν _) (hν _)
    _=(6 : ENNReal)^q*(∑ p∈s,N p)+(∑ p∈s,E p)+
        ENNReal.ofReal ε*(∑ p∈s,μ (C p.1)*μ (C p.2)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    _≤(6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)+
        rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2 := by
      have hN := sum_prod_restrict_lintegral_le μ C hC hd s (nearRieszKernel q a)
      have hE := sum_prod_restrict_lintegral_le μ C hC hd s (fun x => rieszKernel q x.1 x.2)
      have hM := sum_disjoint_cell_pair_mass_le μ C hC hd s
      change (6 : ENNReal)^q*(∑ p∈s,N p)+(∑ p∈s,E p)+
        ENNReal.ofReal ε*(∑ p∈s,μ (C p.1)*μ (C p.2))≤_
      dsimp only [rieszEnergy]
      gcongr <;> assumption

end HarmonicMeasure.Approximation
