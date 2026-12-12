module

public import HarmonicMeasure.EnergyTail

@[expose] public section


/-! Actual measurable assignment cells control the sum of squared assigned
masses by the genuine local Riesz energy tail. No discrete-energy or pair
comparison premise replaces the actual ball containment of the cells. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Potential
variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

theorem inverse_radius_pow_le_scaled_rieszKernel (q : ℕ) (r : ℝ) (x y : α)
    (hxy : dist x y≤2*r) :
    ((ENNReal.ofReal r)^q)⁻¹≤(2 : ℝ≥0∞)^q*rieszKernel q x y := by
  let A : ℝ≥0∞ := (2 : ℝ≥0∞)^q
  let R : ℝ≥0∞ := (ENNReal.ofReal r)^q
  have hA0 : A≠0 := by simp [A]
  have hAt : A≠∞ := by finiteness
  have hp : edist x y^q≤A*R := by
    have he : edist x y≤(2 : ℝ≥0∞)*ENNReal.ofReal r := by
      rw [edist_dist]
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),ENNReal.ofReal_ofNat] using
        ENNReal.ofReal_le_ofReal hxy
    exact (pow_le_pow_left' he q).trans_eq (mul_pow _ _ _)
  have hc : A*(A*R)⁻¹=R⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt),←mul_assoc,
      ENNReal.mul_inv_cancel hA0 hAt,one_mul]
  exact hc.symm.le.trans (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hp))

theorem assignment_cell_pair_distance {C : Set α} (z : α) (m : ℝ)
    (hC : C⊆Metric.closedBall z m) {x y : α} (hx : x∈C) (hy : y∈C) : dist x y≤2*m := by
  have hxz : dist x z≤m := hC hx
  have hyz : dist y z≤m := hC hy
  calc
    dist x y≤dist x z+dist z y := dist_triangle _ _ _
    _ ≤ 2*m := by rw [dist_comm z y];linarith

theorem assignment_cell_energy_bound (q : ℕ) (μ : Measure α) [SFinite μ]
    (C : Set α) (hC : MeasurableSet C) (z : α) (m : ℝ)
    (hball : C⊆Metric.closedBall z m) :
    (μ C)^2*((ENNReal.ofReal m)^q)⁻¹≤
      (2 : ℝ≥0∞)^q*(∫⁻ xy : α×α,rieszKernel q xy.1 xy.2 ∂(μ.prod μ).restrict (C×ˢC)) := by
  calc
    _ = ∫⁻ _xy : α×α,((ENNReal.ofReal m)^q)⁻¹ ∂(μ.prod μ).restrict (C×ˢC) := by
      simp only [lintegral_const,Measure.restrict_apply_univ,Measure.prod_prod,pow_two]
      ac_rfl
    _ ≤ ∫⁻ xy : α×α,(2 : ℝ≥0∞)^q*rieszKernel q xy.1 xy.2 ∂(μ.prod μ).restrict (C×ˢC) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hC.prod hC)] with xy hxy
      exact inverse_radius_pow_le_scaled_rieszKernel q m _ _
        (assignment_cell_pair_distance z m hball hxy.1 hxy.2)
    _ = _ := lintegral_const_mul _ (rieszKernel_continuous q).measurable

theorem assignment_energy_tail_bound {I : Type*} [Fintype I] (q : ℕ)
    (μ : Measure α) [SFinite μ] (C : I → Set α) (hC : ∀ i,MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (z : I → α) (m : I → ℝ) (k : ℝ)
    (hm : ∀ i,m i≤k) (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i)) :
    (∑ i,(μ (C i))^2*((ENNReal.ofReal (m i))^q)⁻¹)≤
      (2 : ℝ≥0∞)^q*localRieszEnergy q μ k := by
  have hD (i : I) : MeasurableSet ((C i)×ˢ(C i)) := (hC i).prod (hC i)
  have hd : Pairwise (Disjoint on (fun i : I => (C i)×ˢ(C i))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro xy hi hj
    exact Set.disjoint_left.mp (hdisj hij) hi.1 hj.1
  have hsub : (⋃ i : I,(C i)×ˢ(C i))⊆{xy : α×α | dist xy.1 xy.2≤2*k} := by
    intro xy hxy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxy
    exact (assignment_cell_pair_distance (z i) (m i) (hball i) hi.1 hi.2).trans (by linarith [hm i])
  calc
    _ ≤ ∑ i,(2 : ℝ≥0∞)^q*(∫⁻ xy : α×α,rieszKernel q xy.1 xy.2 ∂(μ.prod μ).restrict ((C i)×ˢ(C i))) :=
      Finset.sum_le_sum (fun i _ => assignment_cell_energy_bound q μ (C i) (hC i) (z i) (m i) (hball i))
    _ = (2 : ℝ≥0∞)^q*(∫⁻ xy : α×α,rieszKernel q xy.1 xy.2 ∂(μ.prod μ).restrict (⋃ i : I,(C i)×ˢ(C i))) := by
      rw [←Finset.mul_sum,lintegral_iUnion hD hd,tsum_fintype]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hsub)

/-- The denominator may be any extended nonnegative scalar in this algebraic
bound. Its application as probability weights uses the actual finite positive
assigned mass, whose normalization is a separate proved statement. -/
theorem normalized_assignment_energy_tail_bound {I : Type*} [Fintype I] (q : ℕ)
    (μ : Measure α) [SFinite μ] (C : I → Set α) (hC : ∀ i,MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (z : I → α) (m : I → ℝ) (k : ℝ)
    (hm : ∀ i,m i≤k) (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i)) (a : ℝ≥0∞) :
    (∑ i,(μ (C i)/a)^2*((ENNReal.ofReal (m i))^q)⁻¹)≤
      ((2 : ℝ≥0∞)^q/a^2)*localRieszEnergy q μ k := by
  calc
    _ = (a⁻¹)^2*(∑ i,(μ (C i))^2*((ENNReal.ofReal (m i))^q)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv,mul_pow]
      ac_rfl
    _ ≤ (a⁻¹)^2*((2 : ℝ≥0∞)^q*localRieszEnergy q μ k) :=
      mul_le_mul' le_rfl (assignment_energy_tail_bound q μ C hC hdisj z m k hm hball)
    _ = _ := by rw [div_eq_mul_inv,ENNReal.inv_pow];ac_rfl

end HarmonicMeasure.Potential
