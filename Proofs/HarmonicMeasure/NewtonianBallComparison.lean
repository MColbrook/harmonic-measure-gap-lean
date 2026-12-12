module

public import NewtonianCanonical

@[expose] public section


/-! Literal pointwise potential bounds for a finite source carried on an
arbitrary translated closed ball. The exact coefficient and exponent d-2
are retained. Empty and zero-capacity source sets are included. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

theorem newtonianPotential_bounds_of_closedBall (d : ℕ)
    (μ : Measure (Euclidean d)) (c : Euclidean d) (r : ℝ)
    (hsource : ∀ᵐ y ∂μ,dist y c ≤ r) (x : Euclidean d) :
    newtonianCoefficient d*μ univ/(ENNReal.ofReal (dist x c+r))^(d-2) ≤
      newtonianPotential d μ x ∧
    newtonianPotential d μ x ≤
      newtonianCoefficient d*μ univ/(ENNReal.ofReal (dist x c-r))^(d-2) := by
  have hLow : ∀ᵐ y ∂μ,newtonianCoefficient d/(ENNReal.ofReal (dist x c+r))^(d-2) ≤
      newtonianKernel d x y := by
    filter_upwards [hsource] with y hy
    have hdist : ‖x-y‖ ≤ dist x c+r := by
      rw [←dist_eq_norm]
      exact (dist_triangle x c y).trans (by rw [dist_comm c y];exact add_le_add le_rfl hy)
    rw [newtonianKernel_eq,div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdist) (d-2)))
  have hUp : ∀ᵐ y ∂μ,newtonianKernel d x y ≤
      newtonianCoefficient d/(ENNReal.ofReal (dist x c-r))^(d-2) := by
    filter_upwards [hsource] with y hy
    have hdist : dist x c-r ≤ ‖x-y‖ := by
      have ht := dist_triangle x y c
      rw [dist_eq_norm x y] at ht
      linarith only [ht,hy]
    rw [newtonianKernel_eq,div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdist) (d-2)))
  constructor
  · calc
      _ = ∫⁻ _y,newtonianCoefficient d/(ENNReal.ofReal (dist x c+r))^(d-2) ∂μ := by
        rw [lintegral_const]
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ _ := lintegral_mono_ae hLow
  · calc
      _ ≤ ∫⁻ _y,newtonianCoefficient d/(ENNReal.ofReal (dist x c-r))^(d-2) ∂μ :=
        lintegral_mono_ae hUp
      _ = _ := by
        rw [lintegral_const]
        simp only [div_eq_mul_inv]
        ac_rfl

theorem canonicalPotential_bounds_of_subset_closedBall (d : ℕ) (hd : 3 ≤ d)
    (A : Set (Euclidean d)) (hA : IsCompact A) (c : Euclidean d) (r : ℝ)
    (hAball : A⊆Metric.closedBall c r) (x : Euclidean d) :
    newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (dist x c+r))^(d-2) ≤
      newtonianPotential d (canonicalCapacitaryMeasure d hd A hA) x ∧
    newtonianPotential d (canonicalCapacitaryMeasure d hd A hA) x ≤
      newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (dist x c-r))^(d-2) := by
  obtain ⟨g,_hfinite,_hregular,hcarrier,_hmassEnergy,hmass,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd A hA
  have hsource : ∀ᵐ y ∂canonicalCapacitaryMeasure d hd A hA,dist y c ≤ r := by
    filter_upwards [show ∀ᵐ y ∂canonicalCapacitaryMeasure d hd A hA,y∈A from ae_iff.mpr hcarrier] with y hy
    exact Metric.mem_closedBall.mp (hAball hy)
  simpa only [hmass] using newtonianPotential_bounds_of_closedBall d
    (canonicalCapacitaryMeasure d hd A hA) c r hsource x

end HarmonicMeasure.Potential
