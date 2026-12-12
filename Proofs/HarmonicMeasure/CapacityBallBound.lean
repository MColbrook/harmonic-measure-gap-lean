module

public import RieszTransport

@[expose] public section


/-! Actual inverse-energy capacity upper bound from the actual diameter.
This covers all subsets of a ball, including empty and polar subsets. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem weightedRieszCapacity_le_of_edist_le (c : ℝ≥0∞) (hc0 : c≠0) (hcfin : c≠∞)
    (q : ℕ) (D : ℝ≥0∞) (hD : ∀ x y : X,edist x y≤D) :
    weightedRieszCapacity (α := X) c q≤c⁻¹*D^q := by
  have hmin : c*(D^q)⁻¹≤minimumWeightedRieszEnergy (α := X) c q := by
    apply le_iInf
    intro μ
    calc
      c*(D^q)⁻¹=∫⁻ _z : X×X,c*(D^q)⁻¹ ∂((μ : Measure X).prod μ) := by simp
      _≤weightedRieszEnergy c q (μ : Measure X) := by
        apply lintegral_mono
        intro z
        exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr (pow_le_pow_left' (hD z.1 z.2) q))
  have hb := ENNReal.inv_le_inv.mpr hmin
  simpa only [weightedRieszCapacity,ENNReal.mul_inv (Or.inl hc0) (Or.inl hcfin),inv_inv] using hb

 theorem newtonianCapacityOn_le_ball_bound (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (x : Euclidean d) (R : ℝ)
    (hK : K⊆Metric.closedBall x R) :
    newtonianCapacityOn d K≤(newtonianCoefficient d)⁻¹*(ENNReal.ofReal (2*R))^(d-2) := by
  apply weightedRieszCapacity_le_of_edist_le (newtonianCoefficient d)
    (newtonianCoefficient_pos d).ne' (newtonianCoefficient_ne_top d hd)
  intro a b
  change edist (a : Euclidean d) (b : Euclidean d)≤_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have ha : dist (a : Euclidean d) x≤R := hK a.2
  have hb0 : dist (b : Euclidean d) x≤R := hK b.2
  have hb : dist x (b : Euclidean d)≤R := by simpa only [dist_comm] using hb0
  calc
    dist (a : Euclidean d) (b : Euclidean d)≤dist (a : Euclidean d) x+dist x (b : Euclidean d) := dist_triangle _ _ _
    _≤R+R := add_le_add ha hb
    _=2*R := by ring

end HarmonicMeasure.Potential
