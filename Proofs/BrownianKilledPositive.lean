module

public import BrownianKilledComparison
public import BrownianAnnularHarnack
public import HarmonicMeasure.BrownianAnnularBounds

@[expose] public section


/-! A genuinely positive inner-sphere probability of hitting a nonpolar
compact target before exiting its surrounding ball. The exact ordinary
sphere-averaged hitting formula and the actual outer potential bound give
strict loss at the outer boundary; uniform Harnack propagates positivity.
The translated kernel bound is reused from the separately authored actual
NewtonianBallComparison/BrownianAnnularBounds proofs, with attribution.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem brownianAveragedExitLaw_apply (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : Measure (Ambient d)) (A : Set (Ambient d)) (hA : MeasurableSet A) :
    brownianAveragedExitLaw d U hU σ A=∫⁻ y,brownianExitLaw d U hU y A ∂σ := by
  exact Measure.bind_apply hA
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE U hU).aemeasurable

theorem brownian_killed_unitSphere_strict_positive (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∀ x∈sphere (0 : Ambient d) 1,
      0<hittingProbability d (ball (0 : Ambient d) 2∩Kᶜ)
        (isOpen_ball.inter hK.isClosed.isOpen_compl) K x := by
  let V := ball (0 : Ambient d) 2
  let U := Kᶜ
  let D := V∩Kᶜ
  have hU : IsOpen U := hK.isClosed.isOpen_compl
  have hD : IsOpen D := isOpen_ball.inter hK.isClosed.isOpen_compl
  let θ := uniformSphereMeasure d (by omega) 1
  let e := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hreg,hs,_hmE,hmass,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure e := hfinite
  have heK : e K=newtonianCapacityOn d K := by
    have hh := measure_add_measure_compl (μ := e) hK.isClosed.measurableSet
    rw [hs,add_zero] at hh
    exact hh.trans hmass
  let S : ℝ≥0∞ := newtonianCoefficient d*newtonianCapacityOn d K
  let M : ℝ≥0∞ := S/(ENNReal.ofReal (3/2 : ℝ))^(d-2)
  have hCapTop : newtonianCapacityOn d K≠⊤ := by rw [←hmass];exact measure_ne_top e _
  have hSTop : S≠⊤ := ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd) hCapTop
  have hS0 : S≠0 := mul_ne_zero (newtonianCoefficient_pos d).ne' hcap
  have hMTop : M≠⊤ := ENNReal.div_ne_top hSTop
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ)<3/2)).ne')
  have hMlt : M<S := by
    apply (ENNReal.toReal_lt_toReal hMTop hSTop).mp
    have hSpos : 0<S.toReal := ENNReal.toReal_pos hS0 hSTop
    have hpow : 1<(3/2 : ℝ)^(d-2) := one_lt_pow₀ (by norm_num) (by omega)
    change (S/(ENNReal.ofReal (3/2 : ℝ))^(d-2)).toReal<S.toReal
    rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ)≤3/2)]
    exact div_lt_self hSpos hpow
  have hKunit : K⊆ball (0 : Ambient d) 1 := fun z hz => by
    have hn := mem_closedBall_zero_iff.mp (hHalf hz)
    exact mem_ball_zero_iff.mpr (by linarith)
  have hMean : (∫⁻ y,brownianExitLaw d U hU y K ∂θ)=S := by
    have hh := congrArg (fun ν : Measure (Ambient d) => ν K)
      (brownianAveragedExitLaw_uniformSphere_eq_scaled_canonical d hd (by norm_num : (0 : ℝ)<1) K hK hKunit)
    rw [brownianAveragedExitLaw_apply d U hU _ K hK.isClosed.measurableSet,
      Measure.smul_apply,smul_eq_mul,heK] at hh
    simpa only [newtonianSphereLevel,ENNReal.ofReal_one,one_pow,div_one,θ,U] using hh
  have hOuter : ∀ z∈frontier V,brownianExitLaw d U hU z K≤M := by
    intro z hz
    have hn : dist z (0 : Ambient d)=2 := mem_sphere.mp (frontier_ball_subset_sphere hz)
    have hb := (brownian_hit_mass_bounds_of_subset_closedBall d hd K hK 0 (1/2) hHalf z
      (by rw [hn];norm_num)).2
    apply (measure_mono (subset_univ K)).trans
    simpa only [hn,show (2 : ℝ)-1/2=3/2 by norm_num,S,M,U] using hb
  have hAnn : {z : Ambient d | (1/2 : ℝ)<‖z‖ ∧ ‖z‖<2}⊆D := by
    intro z hz
    exact ⟨mem_ball_zero_iff.mpr hz.2,fun h =>
      not_le_of_gt hz.1 (mem_closedBall_zero_iff.mp (hHalf h))⟩
  obtain ⟨C,hC,hCmp⟩ := exists_hittingProbability_unitSphere_comparison_constant d hd
  intro x hx
  by_contra hn
  have hx0 : hittingProbability d D hD K x=0 := le_antisymm (le_of_not_gt hn)
    (hittingProbability_bounds d D hD K x).1
  have hKilled0 (z : Ambient d) (hz : z∈sphere (0 : Ambient d) 1) :
      brownianExitLaw d D hD z K=0 := by
    have hc := hCmp D hD hAnn K hK.isClosed.measurableSet z hz x hx
    rw [hx0,mul_zero] at hc
    apply le_antisymm ?_ bot_le
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp : (0 : ℝ≥0∞)≠⊤)).mp
    simpa only [hittingProbability,ENNReal.toReal_zero] using hc
  have hBound (z : Ambient d) (hz : z∈sphere (0 : Ambient d) 1) :
      brownianExitLaw d U hU z K≤M := by
    have hnorm : ‖z‖=1 := mem_sphere_zero_iff_norm.mp hz
    have hzD : z∈V∩Kᶜ := ⟨mem_ball_zero_iff.mpr (by linarith),
      fun h => by have hhalf := mem_closedBall_zero_iff.mp (hHalf h);linarith⟩
    have hh := (brownianExitLaw_killed_comparison d U V K hU isOpen_ball hK.isClosed
      (fun _ h => by simpa only [U,mem_compl_iff,not_not] using h) inter_subset_right z hzD
      (brownian_exit_ae_finite_of_subset_ball d (by omega) D 0 (by norm_num : (0 : ℝ)<2)
        inter_subset_left z) K hK.isClosed.measurableSet (fun _ h => h) M hOuter).2
    rw [hKilled0 z hz,zero_add] at hh
    exact hh.trans ((mul_le_mul' le_rfl ((measure_mono (subset_univ Vᶜ)).trans
      (brownianExitLaw_mass_le_one d D hD z))).trans_eq (mul_one M))
  have hAvgLe : (∫⁻ y,brownianExitLaw d U hU y K ∂θ)≤M := by
    calc
      _ ≤ ∫⁻ _y,M ∂θ := by
        apply lintegral_mono_ae
        filter_upwards [show ∀ᵐ y ∂θ,y∈sphere (0 : Ambient d) 1 from ae_iff.mpr
          (uniformSphereMeasure_carried d (by omega) (by norm_num : (0 : ℝ)<1))] with y hy
        exact hBound y hy
      _ = M := by rw [lintegral_const];simp [θ]
  rw [hMean] at hAvgLe
  exact (not_le_of_gt hMlt) hAvgLe

theorem exists_brownian_killed_unitSphere_lower (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ η : ℝ,0<η ∧ η≤1 ∧ ∀ x∈sphere (0 : Ambient d) 1,
      η≤hittingProbability d (ball (0 : Ambient d) 2∩Kᶜ)
        (isOpen_ball.inter hK.isClosed.isOpen_compl) K x := by
  let D := ball (0 : Ambient d) 2∩Kᶜ
  have hD : IsOpen D := isOpen_ball.inter hK.isClosed.isOpen_compl
  have hrank : 1<Module.rank ℝ (Ambient d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient,Euclidean] using (show 1<d by omega))
  obtain ⟨b,hb⟩ := (isConnected_sphere hrank (0 : Ambient d) (by norm_num : (0 : ℝ)≤1)).nonempty
  obtain ⟨C,hC,hCmp⟩ := exists_hittingProbability_unitSphere_comparison_constant d hd
  have hCp : 0<C := by linarith
  let a := hittingProbability d D hD K b
  have ha : 0<a := brownian_killed_unitSphere_strict_positive d hd K hK hHalf hcap b hb
  refine ⟨a/C,div_pos ha hCp,?_,?_⟩
  · apply (div_le_one hCp).mpr
    exact ((hittingProbability_bounds d D hD K b).2).trans hC
  · intro x hx
    apply (div_le_iff₀ hCp).mpr
    rw [mul_comm]
    apply hCmp D hD ?_ K hK.isClosed.measurableSet b hb x hx
    intro z hz
    exact ⟨mem_ball_zero_iff.mpr hz.2,fun h =>
      not_le_of_gt hz.1 (mem_closedBall_zero_iff.mp (hHalf h))⟩

end HarmonicMeasure.Heat
