module

public import HarmonicMeasure.UniformBernoulliCoupling
public import HarmonicMeasure.CouplingEnergyLimit

@[expose] public section


/-! Sharp cross-energy limsup for genuine mesh-affine Bernoulli systems with
actual normalized disjoint-cell masses. The alphabet size varies freely.
Finite source energy derives the near-diagonal limit; mesh convergence
supplies the far comparison. No coupling or energy-limsup premise is used. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem limsup_mesh_cross_energy_le_source (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0 < q) (hE : rieszEnergy q μ≠∞)
    (N : ℕ → ℕ) (C : ∀ n,Fin (N n) → Set X)
    (hC : ∀ n i,MeasurableSet (C n i))
    (hd : ∀ n,Pairwise (fun i j => Disjoint (C n i) (C n j)))
    (hmass : ∀ n,μ (⋃ i,C n i)≠0)
    (z : ∀ n,Fin (N n) → X) (m : ∀ n,Fin (N n) → NNReal)
    (hm : ∀ n i,m n i≠0) (hsmall : ∀ n i,m n i ≤ 1)
    (hz : ∀ n i,‖z n i‖ ≤ (1/4 : ℝ))
    (hsep : ∀ n i j,i≠j → max (m n i : ℝ) (m n j : ℝ) < dist (z n i) (z n j))
    (k : ℕ → ℝ) (L : ℕ → NNReal) (hL : ∀ n,(4 : NNReal) ≤ L n)
    (hmk : ∀ n i,(m n i : ℝ) ≤ k n)
    (hball : ∀ n i,∀ x∈C n i,dist x (z n i) ≤ m n i)
    (R : ℝ) (hR : ∀ n i j,i≠j → ∀ x∈C n i,∀ y∈C n j,dist x y ≤ R)
    (hk : Tendsto k atTop (𝓝 0))
    (hmasslimit : Tendsto (fun n => μ (⋃ i,C n i)) atTop (𝓝 1)) :
    let S := fun n => meshAffineSystem (z n) (m n) (hm n) (hsmall n) (hz n) (hsep n) (L n) (hL n)
    limsup (fun n => (S n).bernoulliCrossEnergy q
      (cellProbability μ (C n) (hC n) (hd n) (hmass n) : Measure (Fin (N n)))) atTop ≤
      rieszEnergy q μ := by
  dsimp only
  apply coupling_energy_limsup_le μ q hq hE _ (fun n => μ (⋃ i,C n i)) hmasslimit
  intro a ha ε hε
  obtain ⟨δ,hδ,hbound⟩ := exists_uniform_fin_mesh_cross_energy_bound μ q a R ε ha hε
  have hzero : Tendsto (fun n => 4*k n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 (4 : ℝ))).mul hk
  filter_upwards [hzero.eventually (gt_mem_nhds hδ)] with n hn
  exact hbound (N n) (C n) (hC n) (hd n) (hmass n) (z n) (m n) (hm n) (hsmall n)
    (hz n) (hsep n) (k n) (L n) (hL n) (hmk n) (hball n) (hR n) hn

end HarmonicMeasure.Approximation
