module

public import ActualRadialMeasurability
public import HarmonicMeasure.RadialWeights

@[expose] public section


/-! Individual signed radial integrability and parameter measurability for
the actual contact endpoint. Neither is supplied as a geometric assumption. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

theorem actualRadialJ_continuous (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) :
    Continuous (actualRadialJ m v x) := by
  unfold actualRadialJ
  exact (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det

theorem actualRadialM_continuous (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) :
    Continuous (actualRadialM m v x) := by
  have hA : Continuous (fun z : ℝ => (1 : Matrix (Fin m) (Fin m) ℝ)-z • actualTangentMatrix m v x) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hC : Continuous (fun z : ℝ => cofactorQuadratic ((1 : Matrix (Fin m) (Fin m) ℝ)-z • actualTangentMatrix m v x) (actualMixedVector m v x)) :=
    (cofactorQuadratic_joint_continuous m).comp (hA.prodMk continuous_const)
  exact (continuous_const.mul (actualRadialJ_continuous m v x)).add (continuous_id.mul hC)

theorem actualRadialIntegrand_intervalIntegrable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) {X : ℝ} (hX : 0≤X) :
    IntervalIntegrable (actualRadialIntegrand m v G ε x) volume 0 X := by
  rcases hX.eq_or_lt with hX|hX
  · rw [←hX]
  · apply radialIntegrand_integrable_cutoff _ _ _
      (actualRadialJ_continuous m v x) (actualRadialM_continuous m v x) hX
      (fullCutoffWeight_absolutelyContinuous hG hε 0 X)
    exact ⟨ε,hε,fun z hz => fullCutoffWeight_zero_of_le G hε hz.2⟩

theorem centeredRadialIntegrand_intervalIntegrable (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hψ : Continuous ψ) (x : Ambient (m+1)) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) {X : ℝ} (hX : 0≤X) :
    IntervalIntegrable (centeredRadialIntegrand m v ψ G ε x) volume 0 X := by
  have hC : Continuous (fun z : ℝ => ψ (contactMap (m+1) v (z/radialScale m v x) x)) := by
    apply hψ.comp
    unfold contactMap
    exact continuous_const.sub ((continuous_id.div_const _).smul continuous_const)
  have hI := (actualRadialIntegrand_intervalIntegrable m v x hG hε hX).mul_continuousOn hC.continuousOn
  change IntervalIntegrable (fun z => ψ (contactMap (m+1) v (z/radialScale m v x) x)*actualRadialIntegrand m v G ε x z) volume 0 X
  convert! hI using 1
  funext z
  exact mul_comm _ _

theorem normalizedContactEndpoint_nonnegative (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hpos : ∀ x,0<v x) (x : Ambient (m+1)) : 0≤normalizedContactEndpoint m v x := by
  rw [normalizedContactEndpoint,normalizedRadius_eq_mul_radialScale m v x (hpos x)]
  exact le_min (by norm_num) (mul_nonneg (physicalContactEndpoint_nonneg _ _ _)
    (div_nonneg (norm_nonneg _) (hpos x).le))

theorem actualRadialIntegral_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    Measurable (fun x => ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
      actualRadialIntegrand m v G ε x z) := by
  let S : Set (ℝ × Ambient (m+1)) := {p | 0<p.1 ∧ p.1≤normalizedContactEndpoint m v p.2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst ((normalizedContactEndpoint_measurable m v hv hpos).comp measurable_snd))
  have hF := ((actualRadialIntegrand_measurable m v hv hpos hG hε).indicator hS).stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))
  have hEq : (fun x => ∫ z : ℝ, S.indicator (fun p : ℝ × Ambient (m+1) => actualRadialIntegrand m v G ε p.2 p.1) (z,x))=
      (fun x => ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x, actualRadialIntegrand m v G ε x z) := by
    funext x
    change (∫ z : ℝ, (Ioc (0 : ℝ) (normalizedContactEndpoint m v x)).indicator (actualRadialIntegrand m v G ε x) z)=_
    rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le (normalizedContactEndpoint_nonnegative m v hpos x)]
  rw [hEq] at hF
  exact hF.measurable

end HarmonicMeasure.Contact
