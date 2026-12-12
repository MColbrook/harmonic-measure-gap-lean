module

public import HeatGaussianMarkTransport
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section


/-! Genuine positive mass of a fixed ball for every heat time0<t<=1.
The literal Gaussian/heat measures are transported exactly by a homothety;
no numerical approximation or assumed Gaussian law identification is used. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem standardGaussian_ball_real_pos (d : ℕ) {r : ℝ} (hr : 0<r) :
    0<(Heat.standardGaussian d).real (ball (0 : Ambient d) r) := by
  have hNZ : Heat.standardGaussian d (ball (0 : Ambient d) r)≠0 := by
    intro hz
    change volume.withDensity (fun z : Ambient d => ENNReal.ofReal (Heat.kernel d (1/2) z)) (ball 0 r)=0 at hz
    have hz' : volume ({z : Ambient d | ENNReal.ofReal (Heat.kernel d (1/2) z)≠0}∩ball 0 r)=0 :=
      (withDensity_apply_eq_zero (μ := volume) (Heat.kernel_contDiff d (1/2)).continuous.measurable.ennreal_ofReal).mp hz
    have he : {z : Ambient d | ENNReal.ofReal (Heat.kernel d (1/2) z)≠0}=Set.univ := by
      ext z
      simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (Heat.kernel_pos d (by norm_num) z))
    rw [he,Set.univ_inter] at hz'
    exact (ne_of_gt (measure_ball_pos (μ := volume) (0 : Ambient d) hr)) hz' 
  exact ENNReal.toReal_pos hNZ (measure_ne_top _ _)

theorem heatMeasure_ball_real_eq_integral (d : ℕ) {t : ℝ} (ht : 0<t) (r : ℝ) :
    (volume.withDensity (fun z : Ambient d => ENNReal.ofReal (Heat.kernel d t z))).real (ball 0 r)=
      ∫ z : Ambient d in ball 0 r,Heat.kernel d t z := by
  rw [Measure.real_def,withDensity_apply _ isOpen_ball.measurableSet]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => (Heat.kernel_pos d ht z).le)
      (Heat.kernel_contDiff d t).continuous.aestronglyMeasurable.restrict).symm

theorem heat_kernel_ball_uniform_lower (d : ℕ) {r : ℝ} (hr : 0<r) :
    ∃ b : ℝ,0<b ∧ ∀ t : ℝ,0<t → t≤1 →
      b≤∫ z : Ambient d in ball 0 r,Heat.kernel d t z := by
  let C : ℝ := Real.sqrt 2+1
  have hC : 0<C := by dsimp only [C];positivity
  let b : ℝ := (Heat.standardGaussian d).real (ball (0 : Ambient d) (r/C))
  refine ⟨b,standardGaussian_ball_real_pos d (div_pos hr hC),?_⟩
  intro t ht ht1
  have hρ : 0<Real.sqrt t := Real.sqrt_pos.mpr ht
  have hρ1 : Real.sqrt t≤1 := by nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg t]
  let c : ℝ := Real.sqrt 2*Real.sqrt t
  have hc : 0<c := by dsimp only [c];positivity
  have hcC : c≤C := by dsimp only [c,C];nlinarith [Real.sqrt_nonneg 2]
  have hMaps : ball (0 : Ambient d) (r/C)⊆(fun z : Ambient d => c • z) ⁻¹' ball 0 r := by
    intro z hz
    have hzN : ‖z‖<r/C := by simpa only [mem_ball,dist_zero_right] using hz
    have hzMul : C*‖z‖<r := by
      have h := (lt_div_iff₀ hC).mp hzN
      simpa only [mul_comm] using h
    change c • z∈ball (0 : Ambient d) r
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_right hcC (norm_nonneg z)).trans_lt hzMul
  have hMeasure : Heat.standardGaussian d (ball (0 : Ambient d) (r/C))≤
      ((Heat.standardGaussian d).map (fun z : Ambient d => c • z)) (ball 0 r) := by
    rw [Measure.map_apply (measurable_const_smul c) isOpen_ball.measurableSet]
    exact measure_mono hMaps
  have hTransport : (Heat.standardGaussian d).map (fun z : Ambient d => c • z)=
      volume.withDensity (fun z => ENNReal.ofReal (Heat.kernel d t z)) := by
    simpa only [c,Real.sq_sqrt ht.le] using standardGaussian_scale_eq_heatMeasure d (Real.sqrt t) hρ
  calc
    b≤((Heat.standardGaussian d).map (fun z : Ambient d => c • z)).real (ball 0 r) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hMeasure
    _=(volume.withDensity (fun z : Ambient d => ENNReal.ofReal (Heat.kernel d t z))).real (ball 0 r) := by rw [hTransport]
    _=∫ z : Ambient d in ball 0 r,Heat.kernel d t z := heatMeasure_ball_real_eq_integral d ht r

end HarmonicMeasure.Annular
