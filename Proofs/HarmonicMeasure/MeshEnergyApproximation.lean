module

public import HarmonicMeasure.MeshEnergyLimit
public import HarmonicMeasure.MeshCrossEnergyLimit
public import HarmonicMeasure.BernoulliEnergyLimsup

@[expose] public section


/-! Slow scales are genuinely chosen from the finite source energy, before
constructing the actual variable-alphabet affine systems. The resulting
actual Bernoulli laws have eventual finite energy and the sharp energy
limsup. Geometric source-cell inputs are explicit; no energy-ratio, coupling,
finite target energy, or desired energy-limsup premise is supplied. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem exists_mesh_bernoulli_energy_approximation (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0 < q) (hE : rieszEnergy q μ≠∞)
    (N : ℕ → ℕ) (C : ∀ n,Fin (N n) → Set X)
    (hC : ∀ n i,MeasurableSet (C n i))
    (hd : ∀ n,Pairwise (fun i j => Disjoint (C n i) (C n j)))
    (hmass : ∀ n,μ (⋃ i,C n i)≠0)
    (z : ∀ n,Fin (N n) → X) (m : ∀ n,Fin (N n) → NNReal)
    (hm : ∀ n i,m n i≠0) (hsmall : ∀ n i,m n i ≤ 1)
    (hz : ∀ n i,‖z n i‖ ≤ (1/4 : ℝ))
    (hsep : ∀ n i j,i≠j → max (m n i : ℝ) (m n j : ℝ) < dist (z n i) (z n j))
    (k w : ℕ → ℝ) (hmk : ∀ n i,(m n i : ℝ) ≤ k n)
    (hball : ∀ n i,∀ x∈C n i,dist x (z n i) ≤ m n i)
    (R : ℝ) (hR : ∀ n i j,i≠j → ∀ x∈C n i,∀ y∈C n j,dist x y ≤ R)
    (hk : Tendsto k atTop (𝓝 0)) (hw : Tendsto w atTop atTop)
    (hmasslimit : Tendsto (fun n => μ (⋃ i,C n i)) atTop (𝓝 1)) :
    ∃ L : ℕ → NNReal,∃ hL : ∀ n,(4 : NNReal) ≤ L n,
      Monotone L ∧ Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ENNReal)^q*localRieszEnergy q μ (k n)) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n : ℝ)^q) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) ∧
      (let S := fun n => meshAffineSystem (z n) (m n) (hm n) (hsmall n) (hz n) (hsep n) (L n) (hL n)
       let p := fun n => cellProbability μ (C n) (hC n) (hd n) (hmass n)
       let β := fun n => (S n).codedMeasure (bernoulliSequence (p n : Measure (Fin (N n))))
       Tendsto (fun n => (S n).bernoulliEnergyRatio q (p n : Measure (Fin (N n)))) atTop (𝓝 0) ∧
       limsup (fun n => (S n).bernoulliCrossEnergy q (p n : Measure (Fin (N n)))) atTop ≤ rieszEnergy q μ ∧
       (∀ᶠ n in atTop,rieszEnergy q (β n)≠∞) ∧
       limsup (fun n => rieszEnergy q (β n)) atTop ≤ rieszEnergy q μ) := by
  have hhalf : ∀ᶠ n in atTop,(1/2 : ENNReal) ≤ μ (⋃ i,C n i) :=
    hmasslimit.eventually ((lt_mem_nhds (by norm_num : (1/2 : ENNReal) < 1)).mono (fun _ hn => hn.le))
  obtain ⟨L₀,hLone,hLmono,hLlimit,hprod,hquot,hlog,hlogTwo,hSystem⟩ :=
    exists_slow_mesh_scales_energyRatio_tendsto_zero q hq μ hE N C hC hd hhalf z m hm k w hmk hball hk hw
  let L := fun n => max (4 : NNReal) (L₀ n)
  have hL : ∀ n,(4 : NNReal) ≤ L n := fun n => le_max_left _ _
  have hLeq : ∀ᶠ n in atTop,L n=L₀ n := by
    filter_upwards [hLlimit.eventually (eventually_ge_atTop (4 : ℝ))] with n hn
    have hh : (4 : NNReal) ≤ L₀ n := by exact_mod_cast hn
    exact max_eq_right hh
  have hLm : Monotone L := fun n k hnk => max_le_max le_rfl (hLmono hnk)
  have hLl : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
    hLlimit.congr' (hLeq.mono (fun n hn => by simpa only [hn]))
  have hLp : Tendsto (fun n => (L n : ENNReal)^q*localRieszEnergy q μ (k n)) atTop (𝓝 0) :=
    hprod.congr' (hLeq.mono (fun n hn => by simpa only [hn]))
  have hLq : Tendsto (fun n => w n/(L n : ℝ)^q) atTop atTop :=
    hquot.congr' (hLeq.mono (fun n hn => by simpa only [hn]))
  have hLg : Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    hlog.congr' (hLeq.mono (fun n hn => by simpa only [hn]))
  have hLg2 : Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) :=
    hlogTwo.congr' (hLeq.mono (fun n hn => by simpa only [hn]))
  let S := fun n => meshAffineSystem (z n) (m n) (hm n) (hsmall n) (hz n) (hsep n) (L n) (hL n)
  let p := fun n => cellProbability μ (C n) (hC n) (hd n) (hmass n)
  have hratio : ∀ᶠ n in atTop,∀ i,Dilation.ratio ((S n).maps i)=m n i/L₀ n := by
    filter_upwards [hLeq] with n hn
    intro i
    rw [meshAffineSystem_ratio,hn]
  have hGamma : Tendsto (fun n => (S n).bernoulliEnergyRatio q (p n : Measure (Fin (N n)))) atTop (𝓝 0) := by
    have hp (n : ℕ) : (p n : Measure (Fin (N n)))=finiteWeightMeasure (cellWeight μ (C n)) := rfl
    simpa only [hp] using (hSystem S hratio).1
  have hCross : limsup (fun n => (S n).bernoulliCrossEnergy q (p n : Measure (Fin (N n)))) atTop ≤ rieszEnergy q μ :=
    limsup_mesh_cross_energy_le_source μ q hq hE N C hC hd hmass z m hm hsmall hz hsep k L hL hmk hball R hR hk hmasslimit
  refine ⟨L,hL,hLm,hLl,hLp,hLq,hLg,hLg2,?_⟩
  dsimp only
  exact ⟨hGamma,hCross,bernoulli_energy_eventually_ne_top N S p q hGamma,
    bernoulli_energy_limsup_le N S p q (rieszEnergy q μ) hGamma hCross⟩

end HarmonicMeasure.Approximation
