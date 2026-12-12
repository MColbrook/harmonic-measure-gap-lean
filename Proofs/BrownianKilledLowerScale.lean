module

public import BrownianKilledPositive
public import BrownianScaledHarnack

@[expose] public section


/-! Quantitative actual killed-hit lower bound with arbitrary centre and
scale. The Harnack constant is selected before all targets and radii; both
exact capacity coefficients are retained, enabling genuine similarity
transport without assuming a stochastic scaling law.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_brownian_killed_scaledSphere_capacity_lower (d : ℕ) (hd : 3≤d) :
    ∃ C : ℝ,1≤C ∧ ∀ (c : Ambient d) (r : ℝ),0<r →
      ∀ (K : Set (Ambient d)) (hK : IsCompact K),K⊆closedBall c (r/2) →
      ∀ x∈sphere c r,
        ((newtonianSphereLevel d r*newtonianCapacityOn d K).toReal-
          (newtonianSphereLevel d (3*r/2)*newtonianCapacityOn d K).toReal)/C ≤
        hittingProbability d (ball c (2*r)∩Kᶜ)
          (isOpen_ball.inter hK.isClosed.isOpen_compl) K x := by
  obtain ⟨C,hC,hCmp⟩ := exists_hittingProbability_scaledSphere_comparison_constant d hd
  refine ⟨C,hC,?_⟩
  intro c r hr K hK hHalf x hx
  let V := ball c (2*r)
  let U := Kᶜ
  let D := V∩Kᶜ
  have hU : IsOpen U := hK.isClosed.isOpen_compl
  have hD : IsOpen D := isOpen_ball.inter hK.isClosed.isOpen_compl
  let θ := translatedUniformSphereMeasure d (by omega) c r
  let e := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hreg,hs,_hmE,hmass,_hdata⟩ := canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure e := hfinite
  have heK : e K=newtonianCapacityOn d K := by
    have hh := measure_add_measure_compl (μ := e) hK.isClosed.measurableSet
    rw [hs,add_zero] at hh
    exact hh.trans hmass
  have hCapTop : newtonianCapacityOn d K≠⊤ := by rw [←hmass];exact measure_ne_top e _
  let S := newtonianSphereLevel d r*newtonianCapacityOn d K
  let M := newtonianSphereLevel d (3*r/2)*newtonianCapacityOn d K
  have hMt : M≠⊤ := ENNReal.mul_ne_top
    (newtonianSphereLevel_ne_top d hd (by positivity : 0<3*r/2)) hCapTop
  have hKball : K⊆ball c r := fun z hz => by
    have hn := mem_closedBall.mp (hHalf hz)
    exact mem_ball.mpr (by linarith)
  have hMean : (∫⁻ y,brownianExitLaw d U hU y K ∂θ)=S := by
    have hh := congrArg (fun ν : Measure (Ambient d) => ν K)
      (brownianAveragedExitLaw_translatedUniformSphere_eq_scaled_canonical d hd c hr K hK hKball)
    rw [brownianAveragedExitLaw_apply d U hU _ K hK.isClosed.measurableSet,
      Measure.smul_apply,smul_eq_mul,heK] at hh
    exact hh
  have hMF : Measurable (fun y => brownianExitLaw d U hU y K) :=
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE U hU).measurable_coe hK.isClosed.measurableSet
  have hMeanR : (∫ y,hittingProbability d U hU K y ∂θ)=S.toReal := by
    change (∫ y,(brownianExitLaw d U hU y K).toReal ∂θ)=S.toReal
    rw [integral_toReal hMF.aemeasurable (ae_of_all _ fun y => measure_lt_top _ _),hMean]
  have hOuter : ∀ z∈frontier V,brownianExitLaw d U hU z K≤M := by
    intro z hz
    have hn : dist z c=2*r := mem_sphere.mp (frontier_ball_subset_sphere hz)
    have hb := (brownian_hit_mass_bounds_of_subset_closedBall d hd K hK c (r/2) hHalf z
      (by rw [hn];linarith)).2
    apply (measure_mono (subset_univ K)).trans
    have he : newtonianCoefficient d*newtonianCapacityOn d K/
        (ENNReal.ofReal (3*r/2))^(d-2)=M := by
      dsimp [M,newtonianSphereLevel]
      simp only [div_eq_mul_inv]
      ac_rfl
    simpa only [hn,show 2*r-r/2=3*r/2 by ring,he,U] using hb
  have hAnn : {z : Ambient d | r/2<dist z c ∧ dist z c<2*r}⊆D := by
    intro z hz
    exact ⟨mem_ball.mpr hz.2,fun h => not_le_of_gt hz.1 (mem_closedBall.mp (hHalf h))⟩
  have hPoint (z : Ambient d) (hz : z∈sphere c r) :
      hittingProbability d U hU K z≤C*hittingProbability d D hD K x+M.toReal := by
    have hn : dist z c=r := mem_sphere.mp hz
    have hzD : z∈V∩Kᶜ := ⟨mem_ball.mpr (by rw [hn];linarith),
      fun h => by have hhalf := mem_closedBall.mp (hHalf h);rw [hn] at hhalf;linarith⟩
    have hh := (brownianExitLaw_killed_comparison d U V K hU isOpen_ball hK.isClosed
      (fun _ h => by simpa only [U,mem_compl_iff,not_not] using h) inter_subset_right z hzD
      (brownian_exit_ae_finite_of_subset_ball d (by omega) D c (by positivity : 0<2*r)
        inter_subset_left z) K hK.isClosed.measurableSet (fun _ h => h) M hOuter).2
    have hb : brownianExitLaw d D hD z Vᶜ≤1 := (measure_mono (subset_univ Vᶜ)).trans
      (brownianExitLaw_mass_le_one d D hD z)
    have hh' : brownianExitLaw d U hU z K≤brownianExitLaw d D hD z K+M :=
      hh.trans (add_le_add le_rfl ((mul_le_mul' le_rfl hb).trans_eq (mul_one M)))
    have ht : brownianExitLaw d D hD z K≠⊤ := measure_ne_top _ _
    have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht,hMt⟩) hh'
    rw [ENNReal.toReal_add ht hMt] at hR
    exact hR.trans (add_le_add (hCmp c r hr D hD hAnn K hK.isClosed.measurableSet z hz x hx) le_rfl)
  have hInt : Integrable (hittingProbability d U hU K) θ := by
    apply Integrable.of_bound (hittingProbability_measurable d U hU K hK.isClosed.measurableSet).aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hittingProbability_bounds d U hU K z).1]
    exact (hittingProbability_bounds d U hU K z).2
  have hAvg := integral_mono_ae hInt
    (integrable_const (C*hittingProbability d D hD K x+M.toReal)) (by
      filter_upwards [show ∀ᵐ y ∂θ,y∈sphere c r from ae_iff.mpr
        (translatedUniformSphereMeasure_carried d (by omega) c hr)] with y hy
      exact hPoint y hy)
  rw [hMeanR] at hAvg
  have hθreal : θ.real univ=1 := by
    change (θ univ).toReal=1
    rw [measure_univ]
    rfl
  have hAvg' : S.toReal≤C*hittingProbability d D hD K x+M.toReal := by
    simpa only [integral_const,hθreal,one_smul] using hAvg
  apply (div_le_iff₀ (by linarith : 0<C)).mpr
  nlinarith

end HarmonicMeasure.Heat
