module

public import HarmonicMeasure.BernoulliEnergyLayers
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section


/-! The symbolic first-digit cross energy is exactly the sum of the actual
geometric piece-pair energies. Piece probabilities are genuine pushforwards
of the coded Bernoulli probability; zero weights are retained. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def headCylinder (i : I) : Set (ℕ → I) := {x | x 0=i}

 theorem headCylinder_eq_futureCylinder (i : I) :
    headCylinder i=futureCylinder (fun _ : Fin 1 => i) := by
  ext x
  simp [headCylinder,futureCylinder,Fin.forall_fin_one]

 theorem measurableSet_headCylinder (i : I) : MeasurableSet (headCylinder i) := by
  rw [headCylinder_eq_futureCylinder]
  exact measurableSet_futureCylinder _

 theorem bernoulli_restrict_headCylinder (p : Measure I) [IsProbabilityMeasure p] (i : I) :
    (bernoulliSequence p).restrict (headCylinder i)=
      p {i} • (bernoulliSequence p).map (prefixConcat (fun _ : Fin 1 => i)) := by
  rw [headCylinder_eq_futureCylinder,bernoulli_restrict_prefix_eq,bernoulli_futureCylinder]
  simp
end HarmonicMeasure.Symbolic

namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

def bernoulliPieceProbability (p : Measure I) [IsProbabilityMeasure p] (i : I) :
    ProbabilityMeasure X :=
  MeasureTheory.ProbabilityMeasure.map
    (⟨S.codedMeasure (bernoulliSequence p),inferInstance⟩ : ProbabilityMeasure X) (S.maps i)

 theorem coding_one_prefix (i : I) (x : ℕ → I) :
    S.coding (prefixConcat (fun _ : Fin 1 => i) x)=S.maps i (S.coding x) := by
  rw [S.coding_prefixConcat]
  simp [wordOfBlock,List.ofFn_succ,wordMap]

 theorem bernoulli_coding_head_map (p : Measure I) [IsProbabilityMeasure p] (i : I) :
    ((bernoulliSequence p).map (prefixConcat (fun _ : Fin 1 => i))).map S.coding=
      (S.bernoulliPieceProbability p i : Measure X) := by
  have hm : Measurable (S.maps i) := (Dilation.lipschitzWith (f := S.maps i)).continuous.measurable
  change _=(S.codedMeasure (bernoulliSequence p)).map (S.maps i)
  unfold codedMeasure
  rw [Measure.map_map S.coding_continuous.measurable (measurable_prefixConcat _),
    Measure.map_map hm S.coding_continuous.measurable]
  congr 1
  funext x
  exact S.coding_one_prefix i x

 theorem bernoulli_head_pair_energy (q : ℕ) (p : Measure I) [IsProbabilityMeasure p] (i j : I) :
    (∫⁻ z,S.codingRieszKernel q z ∂((bernoulliSequence p).prod (bernoulliSequence p)).restrict
      (headCylinder i×ˢ headCylinder j))=
      p {i}*p {j}*(∫⁻ x,rieszKernel q x.1 x.2 ∂
        (S.bernoulliPieceProbability p i : Measure X).prod (S.bernoulliPieceProbability p j : Measure X)) := by
  have hc := S.coding_continuous.measurable
  have hmap : (((bernoulliSequence p).prod (bernoulliSequence p)).restrict
      (headCylinder i×ˢ headCylinder j)).map (Prod.map S.coding S.coding)=
      (p {i}*p {j}) • ((S.bernoulliPieceProbability p i : Measure X).prod
        (S.bernoulliPieceProbability p j : Measure X)) := by
    rw [←Measure.prod_restrict,bernoulli_restrict_headCylinder,bernoulli_restrict_headCylinder,
      Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.map_smul,
      ←Measure.map_prod_map _ _ hc hc,S.bernoulli_coding_head_map,S.bernoulli_coding_head_map]
    exact (hc.prodMap hc).aemeasurable
  calc
    _=(∫⁻ x,rieszKernel q x.1 x.2 ∂(((bernoulliSequence p).prod (bernoulliSequence p)).restrict
        (headCylinder i×ˢ headCylinder j)).map (Prod.map S.coding S.coding)) := by
      rw [lintegral_map (rieszKernel_continuous q).measurable (hc.prodMap hc)]
      rfl
    _=_ := by rw [hmap,lintegral_smul_measure];rfl

 theorem bernoulliCrossEnergy_eq_piece_sum (q : ℕ) (p : Measure I) [IsProbabilityMeasure p] :
    S.bernoulliCrossEnergy q p=
      ∑ ij∈(Finset.univ : Finset (I×I)).filter (fun ij => ij.1≠ij.2),
        p {ij.1}*p {ij.2}*(∫⁻ x,rieszKernel q x.1 x.2 ∂
          (S.bernoulliPieceProbability p ij.1 : Measure X).prod
            (S.bernoulliPieceProbability p ij.2 : Measure X)) := by
  let s := (Finset.univ : Finset (I×I)).filter (fun ij => ij.1≠ij.2)
  let H := fun ij : I×I => headCylinder ij.1×ˢ headCylinder ij.2
  have hUnion : (⋃ ij∈s,H ij)=pairCross := by
    ext z
    constructor
    · intro hz
      obtain ⟨ij,hz⟩ := mem_iUnion.mp hz
      obtain ⟨hij,hz⟩ := mem_iUnion.mp hz
      change z.1 0≠z.2 0
      intro he
      exact (Finset.mem_filter.mp hij).2 (hz.1.symm.trans (he.trans hz.2))
    · intro hz
      refine mem_iUnion.mpr ⟨(z.1 0,z.2 0),mem_iUnion.mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
      · exact ⟨rfl,rfl⟩
  have hd : Set.PairwiseDisjoint (↑s) H := by
    intro ij _ kl _ hne
    apply Set.disjoint_left.mpr
    intro z hz ht
    exact hne (Prod.ext (hz.1.symm.trans ht.1) (hz.2.symm.trans ht.2))
  change (∫⁻ z,S.codingRieszKernel q z ∂((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross)=_
  rw [←hUnion,lintegral_biUnion_finset hd (fun ij _ =>
    (measurableSet_headCylinder ij.1).prod (measurableSet_headCylinder ij.2))]
  apply Finset.sum_congr rfl
  intro ij _
  exact S.bernoulli_head_pair_energy q p ij.1 ij.2

end HarmonicMeasure.SelfSimilar.SimilaritySystem
