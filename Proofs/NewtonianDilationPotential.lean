module

public import NewtonianDilation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 10
theorem newtonianKernel_measurable_right (d : ℕ) (hdim : 3≤d) (x : Euclidean d) :
    Measurable (newtonianKernel d x) := by
  have hd : Continuous (fun y : Euclidean d => edist x y) := continuous_const.edist continuous_id
  have hi : Continuous (fun y : Euclidean d => (edist x y^(d-2))⁻¹) :=
    ((ENNReal.continuous_pow (d-2)).comp hd).fun_inv
  exact ((ENNReal.continuous_const_mul (newtonianCoefficient_ne_top d hdim)).comp hi).measurable

theorem newtonianPotential_map_dilation (d : ℕ) (hdim : 3≤d) (f : Euclidean d →ᵈ Euclidean d)
    (μ : Measure (Euclidean d)) (x : Euclidean d) :
    newtonianPotential d (μ.map f) (f x)=
      ((Dilation.ratio f : ℝ≥0∞)^(d-2))⁻¹*newtonianPotential d μ x := by
  have hf := (Dilation.lipschitzWith (f := f)).continuous.measurable
  have hk := newtonianKernel_measurable_right d hdim (f x)
  unfold newtonianPotential
  rw [lintegral_map hk hf]
  calc
    (∫⁻ y,newtonianKernel d (f x) (f y) ∂μ)=
        ∫⁻ y,((Dilation.ratio f : ℝ≥0∞)^(d-2))⁻¹*newtonianKernel d x y ∂μ := by
      apply lintegral_congr
      intro y
      change newtonianCoefficient d*rieszKernel (d-2) (f x) (f y)=
        ((Dilation.ratio f : ℝ≥0∞)^(d-2))⁻¹*(newtonianCoefficient d*rieszKernel (d-2) x y)
      rw [rieszKernel_dilation]
      ac_rfl
    _=((Dilation.ratio f : ℝ≥0∞)^(d-2))⁻¹*∫⁻ y,newtonianKernel d x y ∂μ := by
      apply lintegral_const_mul
      exact newtonianKernel_measurable_right d hdim x

end HarmonicMeasure.Potential

