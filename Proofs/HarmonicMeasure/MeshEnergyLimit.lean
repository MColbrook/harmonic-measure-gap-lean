module

public import HarmonicMeasure.CellMeshEnergy
public import HarmonicMeasure.EnergySlowScale

@[expose] public section


/-! Choose actual slow scales from finite energy, then derive the actual Gamma
limit for every genuine variable-ratio similarity system with the prescribed
mesh ratios. Actual assigned probabilities are derived eventually; zero or
empty assignments at finitely many initial indices are not silently excluded. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
open HarmonicMeasure.Symbolic HarmonicMeasure.SelfSimilar
variable {X : Type*} [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem exists_slow_mesh_scales_energyRatio_tendsto_zero (q : ℕ) (hq : 0<q)
    (μ : Measure X) [IsFiniteMeasure μ] (hE : rieszEnergy q μ≠∞)
    (N : ℕ → ℕ) (C : ∀ n,Fin (N n) → Set X)
    (hC : ∀ n i,MeasurableSet (C n i)) (hd : ∀ n,Pairwise (Disjoint on (C n)))
    (hhalf : ∀ᶠ n in atTop,(1/2 : ℝ≥0∞)≤μ (⋃ i : Fin (N n),C n i))
    (z : ∀ n,Fin (N n) → X) (m : ∀ n,Fin (N n) → NNReal)
    (hm : ∀ n i,m n i≠0) (k w : ℕ → ℝ)
    (hmax : ∀ n i,(m n i : ℝ)≤k n)
    (hball : ∀ n i,C n i⊆Metric.closedBall (z n i) (m n i : ℝ))
    (hk : Tendsto k atTop (𝓝 0)) (hw : Tendsto w atTop atTop) :
    ∃ L : ℕ → NNReal,(∀ n,1≤L n) ∧ Monotone L ∧
      Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n : ℝ)^q) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) ∧
      ∀ S : ∀ n,SimilaritySystem (Fin (N n)) X,
        (∀ᶠ n in atTop,∀ i,Dilation.ratio ((S n).maps i)=m n i/L n) →
        Tendsto (fun n => (S n).bernoulliEnergyRatio q (finiteWeightMeasure (cellWeight μ (C n))))
          atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,IsProbabilityMeasure (finiteWeightMeasure (cellWeight μ (C n))) ∧
          (S n).bernoulliEnergyRatio q (finiteWeightMeasure (cellWeight μ (C n)))<1 := by
  obtain ⟨L,hL1,hLm,hL,hprod,hquot,hlog,hlogTwo⟩ :=
    exists_slow_scales_of_finite_energy q hq μ hE k w hk hw
  refine ⟨L,hL1,hLm,hL,hprod,hquot,hlog,hlogTwo,?_⟩
  intro S hscale
  have hL0 (n : ℕ) : L n≠0 := (zero_lt_one.trans_le (hL1 n)).ne'
  have hmass (n : ℕ) (hn : (1/2 : ℝ≥0∞)≤μ (⋃ i : Fin (N n),C n i)) :
      μ (⋃ i : Fin (N n),C n i)≠0 :=
    ((by norm_num : (0 : ℝ≥0∞)<1/2).trans_le hn).ne'
  have hbound : ∀ᶠ n in atTop,
      (S n).bernoulliEnergyRatio q (finiteWeightMeasure (cellWeight μ (C n)))≤
        (4*(2 : ℝ≥0∞)^q)*((L n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)) := by
    filter_upwards [hhalf,hscale] with n hn hs
    have hb := (S n).cellEnergyRatio_half_mass_bound q μ (C n) (hC n) (hd n) (hmass n hn) hn
      (z n) (m n) (hm n) (k n) (hmax n) (hball n) (L n) (hL0 n) hs
    have hp : (cellProbability μ (C n) (hC n) (hd n) (hmass n hn) : Measure (Fin (N n)))=
        finiteWeightMeasure (cellWeight μ (C n)) := rfl
    rw [hp] at hb
    simpa only [mul_assoc] using hb
  have hfinite : (4*(2 : ℝ≥0∞)^q)≠∞ := by finiteness
  have hupper : Tendsto (fun n => (4*(2 : ℝ≥0∞)^q)*
      ((L n : ℝ≥0∞)^q*localRieszEnergy q μ (k n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hprod (Or.inr hfinite)
  have hGamma : Tendsto (fun n => (S n).bernoulliEnergyRatio q
      (finiteWeightMeasure (cellWeight μ (C n)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      hupper (Eventually.of_forall (fun _ => bot_le)) hbound
  refine ⟨hGamma,?_⟩
  filter_upwards [hhalf,hGamma.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞)<1))] with n hn hsmall
  exact ⟨finiteWeightMeasure_isProbability (cellWeight_nonneg μ (C n))
    (cellWeight_sum_one μ (C n) (hC n) (hd n) (hmass n hn)),hsmall⟩

end HarmonicMeasure.Potential
