module

public import HarmonicMeasure.FiniteRieszMixture
public import HarmonicMeasure.CoarseCouplingEnergy

@[expose] public section


/-! Full energy of the actual finite mixture associated with disjoint
source cells. Its off-diagonal part is transported by the actual geometry;
its diagonal part keeps the exact internal energy of each existing piece
probability. There is no assumption of a discrete-energy conclusion. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I] [DecidableEq I]

theorem cell_mixture_probability (μ : Measure X) (C : I → Set X)
    (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hFull : μ (⋃ i,C i)=1) (ν : I → ProbabilityMeasure X) :
    IsProbabilityMeasure (finiteRieszMixture (fun i => μ (C i)) ν) := by
  apply finiteRieszMixture_probability
  rw [measure_iUnion hd hC,tsum_fintype] at hFull
  exact hFull

theorem cell_mixture_energy_le_cross_add_diagonal (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (z : I → X) (m : I → ℝ)
    (hm : ∀ i,0 ≤ m i) (L : ℝ) (hL : 2 ≤ L)
    (hsep : ∀ i j,i≠j → max (m i) (m j) ≤ dist (z i) (z j))
    (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i))
    (ν : I → ProbabilityMeasure X)
    (hν : ∀ i,(ν i : Measure X) (Metric.closedBall (z i) (m i/(2*L)))ᶜ=0) :
    rieszEnergy q (finiteRieszMixture (fun i => μ (C i)) ν) ≤
      (6 : ENNReal)^q*rieszEnergy q μ+
        ∑ i,(μ (C i))^2*rieszEnergy q (ν i : Measure X) := by
  let F : I×I → ENNReal := fun ij =>
    ∫⁻ v,rieszKernel q v.1 v.2 ∂(μ.restrict (C ij.1)).prod (μ.restrict (C ij.2))
  let D : I → ENNReal := fun i => (μ (C i))^2*rieszEnergy q (ν i : Measure X)
  have hPoint (ij : I×I) :
      μ (C ij.1)*μ (C ij.2)*
        (∫⁻ v,rieszKernel q v.1 v.2 ∂(ν ij.1 : Measure X).prod (ν ij.2 : Measure X)) ≤
      (6 : ENNReal)^q*F ij+(if ij.1=ij.2 then D ij.1 else 0) := by
    by_cases hij : ij.1=ij.2
    · rw [if_pos hij,←hij]
      change (μ (C ij.1))*(μ (C ij.1))*rieszEnergy q (ν ij.1 : Measure X) ≤ _
      rw [←pow_two]
      exact le_add_of_nonneg_left bot_le
    · rw [if_neg hij,add_zero]
      exact coupling_pair_integral_coarse_bound μ q (C ij.1) (C ij.2) (hC ij.1) (hC ij.2)
        (z ij.1) (z ij.2) (m ij.1) (m ij.2) L (hm ij.1) (hm ij.2) hL (hsep _ _ hij)
        (fun _ hx => hball _ hx) (fun _ hy => hball _ hy) (ν ij.1) (ν ij.2) (hν _) (hν _)
  have hDiag : (∑ ij : I×I,if ij.1=ij.2 then D ij.1 else 0)=∑ i,D i := by
    rw [Fintype.sum_prod_type]
    simp
  have hSource : (∑ ij : I×I,F ij) ≤ rieszEnergy q μ :=
    sum_prod_restrict_lintegral_le μ C hC hd Finset.univ _
  calc
    _ = ∑ ij : I×I,μ (C ij.1)*μ (C ij.2)*
        (∫⁻ v,rieszKernel q v.1 v.2 ∂(ν ij.1 : Measure X).prod (ν ij.2 : Measure X)) :=
      rieszEnergy_finiteRieszMixture q _ ν
    _ ≤ ∑ ij : I×I,((6 : ENNReal)^q*F ij+(if ij.1=ij.2 then D ij.1 else 0)) :=
      Finset.sum_le_sum (fun ij _ => hPoint ij)
    _ = (6 : ENNReal)^q*(∑ ij : I×I,F ij)+∑ i,D i := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,hDiag]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl hSource) le_rfl

end HarmonicMeasure.Approximation
