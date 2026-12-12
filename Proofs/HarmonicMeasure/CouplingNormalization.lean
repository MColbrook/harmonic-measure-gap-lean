module

public import HarmonicMeasure.CouplingPartition
public import HarmonicMeasure.CellMassProbability

@[expose] public section


/-! Exact normalization of source-cell cross energies, and the actual near
singular-energy tail. The assignment probability uses the genuine masses of
the original disjoint cells, divided by their actual assigned mass. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

 theorem cellProbability_pair_sum (μ : Measure X) [IsFiniteMeasure μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hmass : μ (⋃ i,C i)≠0) (s : Finset (I×I)) (E : I×I → ENNReal) :
    (∑ p∈s,(cellProbability μ C hC hd hmass : Measure I) {p.1}*
      (cellProbability μ C hC hd hmass : Measure I) {p.2}*E p)=
      (∑ p∈s,μ (C p.1)*μ (C p.2)*E p)/(μ (⋃ i,C i))^2 := by
  calc
    _=∑ p∈s,(μ (C p.1)*μ (C p.2)*E p)/(μ (⋃ i,C i))^2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [cellProbability_singleton,cellProbability_singleton]
      simp only [div_eq_mul_inv,pow_two,ENNReal.mul_inv (Or.inl hmass)
        (Or.inl (measure_ne_top μ _))]
      ac_rfl
    _=_ := by rw [←ENNReal.sum_div]

 theorem exists_normalized_coupling_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (a R ε : ℝ) (ha : 0<a) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ C : I → Set X,∀ hC : ∀ i,MeasurableSet (C i),
      ∀ hd : Pairwise (fun i j => Disjoint (C i) (C j)),
      ∀ hmass : μ (⋃ i,C i)≠0,
      ∀ z : I → X,∀ m : I → ℝ,∀ k L : ℝ,(∀ i,0 ≤ m i) →
      (∀ i,m i ≤ k) → 2 ≤ L →
      (∀ i j,i≠j → max (m i) (m j) ≤ dist (z i) (z j)) →
      (∀ i,∀ x∈C i,dist x (z i) ≤ m i) →
      (∀ i j,i≠j → ∀ x∈C i,∀ y∈C j,dist x y ≤ R) → 4*k<δ →
      ∀ ν : I → ProbabilityMeasure X,
        (∀ i,(ν i : Measure X) (Metric.closedBall (z i) (m i/(2*L)))ᶜ=0) →
        (∑ p∈(Finset.univ : Finset (I×I)).filter (fun p => p.1≠p.2),
          (cellProbability μ C hC hd hmass : Measure I) {p.1}*
          (cellProbability μ C hC hd hmass : Measure I) {p.2}*
            (∫⁻ x,rieszKernel q x.1 x.2 ∂(ν p.1 : Measure X).prod (ν p.2 : Measure X))) ≤ 
          ((6 : ENNReal)^q*(∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)+
            rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2)/(μ (⋃ i,C i))^2 := by
  obtain ⟨δ,hδ,hpart⟩ := exists_coupling_partition_bound (I := I) μ q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro C hC hd hmass z m k L hm hmk hL hsep hball hR hsmall ν hν
  rw [cellProbability_pair_sum]
  have h := hpart C hC hd z m k L hm hmk hL hsep hball hR hsmall ν hν
  gcongr

 theorem nearRieszKernel_integral_eq_local (q : ℕ) (μ : Measure X) (a : ℝ) :
    (∫⁻ x,nearRieszKernel q a x ∂μ.prod μ)=localRieszEnergy q μ (a/2) := by
  have ha : 2*(a/2)=a := by ring
  change (∫⁻ x,{p : X×X | dist p.1 p.2 ≤ a}.indicator
      (fun p => rieszKernel q p.1 p.2) x ∂μ.prod μ)=_
  rw [lintegral_indicator (isClosed_le continuous_dist continuous_const).measurableSet]
  simp only [localRieszEnergy,localPairKernelEnergy,ha]

 theorem nearRieszKernel_integral_tendsto_zero (q : ℕ) (hq : 0<q) (μ : Measure X)
    (hE : rieszEnergy q μ≠∞) :
    Tendsto (fun a : ℝ => ∫⁻ x,nearRieszKernel q a x ∂μ.prod μ) (𝓝 0) (𝓝 0) := by
  have h := (localRieszEnergy_tendsto_zero q hq μ hE).comp
    (show Tendsto (fun a : ℝ => a/2) (𝓝 0) (𝓝 0) by
      simpa only [id_eq,zero_div] using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ))
  simpa only [Function.comp_def,nearRieszKernel_integral_eq_local] using h

end HarmonicMeasure.Approximation
