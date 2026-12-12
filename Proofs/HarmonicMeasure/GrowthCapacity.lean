module

public import HarmonicMeasure.GrowthEnergyScale
public import RieszTransport

@[expose] public section


/-! Actual capacity lower bounds from actual carried probabilities. This
reuses the subtype transport of the checked RieszTransport foundation; the
energy/capacity inequality and the growth energy estimate are derived, not
supplied as capacity assumptions. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem inv_weightedEnergy_le_capacity_of_carried_probability
    (c : ℝ≥0∞) (q : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Set X) (hK : MeasurableSet K) (hfull : μ Kᶜ=0) :
    (weightedRieszEnergy c q μ)⁻¹≤weightedRieszCapacity (α := K) c q := by
  have hmass : μ K=1 := by
    have h := measure_add_measure_compl (μ := μ) hK
    simpa only [hfull,add_zero,measure_univ] using h
  let ρ : Measure K := Measure.comap (Subtype.val : K → X) μ
  have hρmass : ρ univ=1 := by
    change (Measure.comap (Subtype.val : K → X) μ) univ=1
    rw [comap_subtype_coe_apply hK μ]
    simpa only [Set.image_univ,Subtype.range_coe] using hmass
  let : IsProbabilityMeasure ρ := ⟨hρmass⟩
  let ν : ProbabilityMeasure K := ⟨ρ,inferInstance⟩
  have hiso : Isometry (Subtype.val : K → X) := fun _ _ => rfl
  have hmap : ρ.map (Subtype.val : K → X)=μ.restrict K := map_comap_subtype_coe hK μ
  have hmin : minimumWeightedRieszEnergy (α := K) c q≤weightedRieszEnergy c q μ := by
    calc
      _ ≤ weightedRieszEnergy c q ρ := iInf_le _ ν
      _ = weightedRieszEnergy c q (ρ.map (Subtype.val : K → X)) :=
        (weightedRieszEnergy_map_isometry c q _ hiso ρ).symm
      _ = weightedRieszEnergy c q (μ.restrict K) := by rw [hmap]
      _ ≤ weightedRieszEnergy c q μ := weightedRieszEnergy_mono c q Measure.restrict_le_self
  exact ENNReal.inv_le_inv.mpr hmin

 theorem newtonianCapacityOn_lower_of_scaled_ball_growth (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (K : Set (Euclidean d)) (hK : MeasurableSet K) (hfull : μ Kᶜ=0)
    (s : ℝ) (hs : ((d-2 : ℕ) : ℝ)<s) (M R : ℝ) (hM : 0≤M) (hR : 0<R)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (M*(r/R)^s)) :
    (newtonianCoefficient d*ENNReal.ofReal
      ((1+M*((d-2 : ℕ) : ℝ)/(s-((d-2 : ℕ) : ℝ)))/R^(d-2)))⁻¹≤
      newtonianCapacityOn d K := by
  have hq : 0<d-2 := by omega
  have hE := rieszEnergy_le_of_scaled_ball_growth μ (d-2) hq s hs M R hM hR hg
  have hscaled : newtonianEnergy d μ≤newtonianCoefficient d*ENNReal.ofReal
      ((1+M*((d-2 : ℕ) : ℝ)/(s-((d-2 : ℕ) : ℝ)))/R^(d-2)) := by
    rw [newtonianEnergy,weightedRieszEnergy_eq]
    exact mul_le_mul' le_rfl hE
  exact (ENNReal.inv_le_inv.mpr hscaled).trans
    (inv_weightedEnergy_le_capacity_of_carried_probability
      (newtonianCoefficient d) (d-2) μ K hK hfull)

 theorem newtonianCapacityOn_ne_zero_of_scaled_ball_growth (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (K : Set (Euclidean d)) (hK : MeasurableSet K) (hfull : μ Kᶜ=0)
    (s : ℝ) (hs : ((d-2 : ℕ) : ℝ)<s) (M R : ℝ) (hM : 0≤M) (hR : 0<R)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (M*(r/R)^s)) :
    newtonianCapacityOn d K≠0 := by
  have hb := newtonianCapacityOn_lower_of_scaled_ball_growth d hd μ K hK hfull s hs M R hM hR hg
  have hpos : 0<(newtonianCoefficient d*ENNReal.ofReal
      ((1+M*((d-2 : ℕ) : ℝ)/(s-((d-2 : ℕ) : ℝ)))/R^(d-2)))⁻¹ := by
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr
      (ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd) ENNReal.ofReal_ne_top))
  exact (hpos.trans_le hb).ne'

end HarmonicMeasure.Potential
