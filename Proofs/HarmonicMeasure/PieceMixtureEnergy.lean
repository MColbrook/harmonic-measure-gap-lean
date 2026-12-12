module

public import HarmonicMeasure.CellMixtureEnergy
public import HarmonicMeasure.EnergyMeshRatio
public import HarmonicMeasure.BernoulliEnergyKernel

@[expose] public section


/-! Local energy witnesses formed from actual dilation images of one fixed
base probability. The base law is unchanged inside every piece. Its exact
energy homogeneity, and the genuine assignment-cell energy bound, control
the diagonal without requiring a new Bernoulli energy ratio below one. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I] [DecidableEq I]

theorem assignment_energy_bound_global (q : ℕ) (μ : Measure X) [SFinite μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (z : I → X) (m : I → NNReal)
    (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i : ℝ)) :
    (∑ i,(μ (C i))^2*((m i : ENNReal)^q)⁻¹) ≤ (2 : ENNReal)^q*rieszEnergy q μ := by
  let k : ℝ := ∑ i,(m i : ℝ)
  have hm (i : I) : (m i : ℝ) ≤ k :=
    Finset.single_le_sum (fun j _ => (m j).coe_nonneg) (Finset.mem_univ i)
  have h := assignment_energy_tail_bound q μ C hC hd z (fun i => (m i : ℝ)) k hm hball
  simp only [ENNReal.ofReal_coe_nnreal] at h
  apply h.trans
  exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))

variable [Nontrivial X]

theorem dilation_mixture_diagonal_energy_bound (q : ℕ) (μ : Measure X) [SFinite μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (z : I → X) (m : I → NNReal)
    (hm : ∀ i,m i≠0) (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i : ℝ))
    (L : NNReal) (hL : L≠0) (f : I → (X →ᵈ X))
    (hscale : ∀ i,Dilation.ratio (f i)=m i/L) (β : ProbabilityMeasure X) :
    (∑ i,(μ (C i))^2*rieszEnergy q (ProbabilityMeasure.map β (f i) : Measure X)) ≤
      (2 : ENNReal)^q*(L : ENNReal)^q*rieszEnergy q (β : Measure X)*rieszEnergy q μ := by
  have hE (i : I) : rieszEnergy q (ProbabilityMeasure.map β (f i) : Measure X)=
      (L : ENNReal)^q*((m i : ENNReal)^q)⁻¹*rieszEnergy q (β : Measure X) := by
    change rieszEnergy q ((β : Measure X).map (f i))=_
    rw [rieszEnergy_map_dilation,hscale,inverse_pow_div_nnreal _ _ (hm i) hL]
  simp_rw [hE]
  calc
    _ = ((L : ENNReal)^q*rieszEnergy q (β : Measure X))*
        (∑ i,(μ (C i))^2*((m i : ENNReal)^q)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ac_rfl
    _ ≤ ((L : ENNReal)^q*rieszEnergy q (β : Measure X))*((2 : ENNReal)^q*rieszEnergy q μ) :=
      mul_le_mul' le_rfl (assignment_energy_bound_global q μ C hC hd z m hball)
    _ = _ := by ac_rfl

theorem dilation_piece_mixture_energy_bound (q : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (z : I → X) (m : I → NNReal)
    (hm : ∀ i,m i≠0) (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i : ℝ))
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (f : I → (X →ᵈ X))
    (hscale : ∀ i,Dilation.ratio (f i)=m i/L)
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) ≤ dist (z i) (z j))
    (β : ProbabilityMeasure X)
    (hPiece : ∀ i,(ProbabilityMeasure.map β (f i) : Measure X)
      (Metric.closedBall (z i) ((m i : ℝ)/(2*(L : ℝ))))ᶜ=0) :
    rieszEnergy q (finiteRieszMixture (fun i => μ (C i))
      (fun i => ProbabilityMeasure.map β (f i))) ≤
      ((6 : ENNReal)^q+(2 : ENNReal)^q*(L : ENNReal)^q*rieszEnergy q (β : Measure X))*rieszEnergy q μ := by
  have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLzero : L≠0 := (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL).ne'
  have hCross := cell_mixture_energy_le_cross_add_diagonal μ q C hC hd z
    (fun i => (m i : ℝ)) (fun i => (m i).coe_nonneg) (L : ℝ) hLreal hsep hball
    (fun i => ProbabilityMeasure.map β (f i)) hPiece
  have hDiag := dilation_mixture_diagonal_energy_bound q μ C hC hd z m hm hball L hLzero f hscale β
  apply hCross.trans
  calc
    _ ≤ (6 : ENNReal)^q*rieszEnergy q μ+
        (2 : ENNReal)^q*(L : ENNReal)^q*rieszEnergy q (β : Measure X)*rieszEnergy q μ :=
      add_le_add le_rfl hDiag
    _ = _ := by ring

end HarmonicMeasure.Approximation
