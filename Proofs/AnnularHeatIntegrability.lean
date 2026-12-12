module

public import GaussianHeatConvolution
public import AnnularPolynomialGrowth
public import HeatRealConvolution

@[expose] public section


/-! Literal manuscript u_(w,eta)=P_eta U_w. All real integrals here are
proved integrable from the actual common polynomial bound. The remaining
Lemma2.3 adjacent-mass dependency is retained explicitly. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem normalizedCylinderVacancy_measurable (ν : Measure (ℕ → I))
    [IsProbabilityMeasure ν] (w : List I) : Measurable (normalizedCylinderVacancy d S ν w) := by
  unfold normalizedCylinderVacancy
  exact measurable_const.mul (measurable_const.sub
    ((Heat.newtonianPotential_measurable d (S.codedMeasure ν)).ennreal_toReal.comp
      (Dilation.lipschitzWith (f := S.wordMap w)).continuous.measurable))

def normalizedHeatVacancy (ν : Measure (ℕ → I)) (w : List I) (η : ℝ) (y : Euclidean d) : ℝ :=
  heatConvolution d (normalizedCylinderVacancy d S ν w) η y

theorem actual_normalized_heat_integrable (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (w : List I) (η : ℝ) (hη : 0<η) (y : Euclidean d) :
    Integrable (fun z => Heat.kernel d η z*normalizedCylinderVacancy d S ν w (y-z)) := by
  obtain ⟨P,C,hC,hbound⟩ := actual_Uw_common_polynomial_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  apply gaussian_heat_convolution_integrable d _ (normalizedCylinderVacancy_measurable d S ν w)
    P C hC.le (fun x => ?_) hη y
  rw [Real.norm_eq_abs,abs_of_nonneg (normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w x)]
  exact hbound w x

end HarmonicMeasure.Annular
