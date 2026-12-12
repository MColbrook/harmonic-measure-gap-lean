module

public import HarmonicMeasure.RegularizedLogGradient
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section


/-! Mathlib-only Euclidean heat-kernel normalization and calculus.
The normalized one-dimensional Gaussian/product proofs are reused from this
project's independently reviewed HarmonicMeasureAnalytic/HeatKernel.lean.
The coordinate equivalence and norm-square identity use Mathlib's exact PiLp
volume and norm dictionaries. No PDEFoundation import is required here. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace HarmonicMeasure.Heat

def coordEquiv (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] Ambient d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

theorem coordEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (coordEquiv d) volume volume := PiLp.volume_preserving_toLp (Fin d)

theorem coord_norm_sq (d : ℕ) (x : Fin d → ℝ) :
    ‖coordEquiv d x‖^2=∑ i : Fin d,x i^2 := by
  change ‖WithLp.toLp 2 x‖^2=_
  rw [PiLp.norm_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖))]
  simp only [Real.norm_eq_abs,sq_abs]

def kernel (d : ℕ) (t : ℝ) (x : Ambient d) : ℝ :=
  (4*Real.pi*t)^(-(d : ℝ)/2)*Real.exp (-‖x‖^2/(4*t))

def density1 (t z : ℝ) : ℝ :=
  (4*Real.pi*t)^(-(1 : ℝ)/2)*Real.exp (-z^2/(4*t))

theorem density1_integrable {t : ℝ} (ht : 0<t) : Integrable (density1 t) := by
  have hg := integrable_exp_neg_mul_sq (show 0<(1 : ℝ)/(4*t) by positivity)
  convert hg.const_mul ((4*Real.pi*t)^(-(1 : ℝ)/2)) using 1
  funext z
  unfold density1
  congr 2
  ring

theorem density1_integral {t : ℝ} (ht : 0<t) : (∫ z,density1 t z)=1 := by
  have hb : 0<4*Real.pi*t := by positivity
  have heq : (fun z : ℝ => Real.exp (-z^2/(4*t)))=(fun z : ℝ => Real.exp (-(1/(4*t))*z^2)) := by
    funext z
    congr 1
    ring
  unfold density1
  rw [integral_const_mul,heq,integral_gaussian]
  have hbase : Real.pi/(1/(4*t))=4*Real.pi*t := by field_simp <;>ring
  rw [hbase,Real.sqrt_eq_rpow,←Real.rpow_add hb]
  norm_num

theorem kernel_prefactor (d : ℕ) {t : ℝ} (ht : 0<t) :
    (4*Real.pi*t)^(-(d : ℝ)/2)=((4*Real.pi*t)^(-(1 : ℝ)/2))^d := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤4*Real.pi*t)]
  congr 1
  ring

theorem kernel_eq_coordinate_product (d : ℕ) {t : ℝ} (ht : 0<t) (x : Fin d → ℝ) :
    kernel d t (coordEquiv d x)=∏ i : Fin d,density1 t (x i) := by
  unfold kernel density1
  rw [coord_norm_sq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.exp_sum,kernel_prefactor d ht]
  congr 2
  simp only [neg_div,Finset.sum_div,Finset.sum_neg_distrib]

theorem kernel_pos (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) : 0<kernel d t x := by
  unfold kernel
  positivity

theorem kernel_integrable (d : ℕ) {t : ℝ} (ht : 0<t) : Integrable (kernel d t) := by
  apply ((coordEquiv_measurePreserving d).integrable_comp_emb
    (coordEquiv d).toHomeomorph.measurableEmbedding).mp
  change Integrable (fun x : Fin d → ℝ => kernel d t (coordEquiv d x))
  have hi := Integrable.fintype_prod (fun _ : Fin d => density1_integrable ht)
  exact hi.congr (ae_of_all _ (fun x => (kernel_eq_coordinate_product d ht x).symm))

theorem kernel_integral (d : ℕ) {t : ℝ} (ht : 0<t) : (∫ x,kernel d t x)=1 := by
  rw [←(coordEquiv_measurePreserving d).integral_comp
    (coordEquiv d).toHomeomorph.measurableEmbedding (kernel d t)]
  have hf : (fun x : Fin d → ℝ => kernel d t (coordEquiv d x))=(fun x => ∏ i : Fin d,density1 t (x i)) :=
    funext (kernel_eq_coordinate_product d ht)
  rw [hf,integral_fintype_prod_volume_eq_pow,density1_integral ht,one_pow]

theorem kernel_contDiff (d : ℕ) (t : ℝ) : ContDiff ℝ ∞ (kernel d t) := by
  have hq : ContDiff ℝ ∞ (fun x : Ambient d => ‖x‖^2) := contDiff_id.norm_sq (𝕜 := ℝ)
  have hh : ContDiff ℝ ∞ (fun x : Ambient d =>
      (4*Real.pi*t)^(-(d : ℝ)/2)*Real.exp (-(1/(4*t))*‖x‖^2)) :=
    contDiff_const.mul (contDiff_const.mul hq).exp
  convert hh using 1
  funext x
  unfold kernel
  congr 2
  ring

theorem kernel_hasFDerivAt (d : ℕ) (t : ℝ) (x : Ambient d) :
    HasFDerivAt (kernel d t) ((-(1/(2*t))*kernel d t x) • innerSL ℝ x) x := by
  have hq : HasFDerivAt (fun y : Ambient d => ‖y‖^2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have hh := ((hq.const_mul (-(1/(4*t)))).exp).const_mul ((4*Real.pi*t)^(-(d : ℝ)/2))
  have heq : kernel d t=(fun y : Ambient d =>
      (4*Real.pi*t)^(-(d : ℝ)/2)*Real.exp (-(1/(4*t))*‖y‖^2)) := by
    funext y
    unfold kernel
    congr 2
    ring
  rw [heq]
  convert hh using 1
  ext a
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul]
  ring

theorem kernel_gradient (d : ℕ) (t : ℝ) (x : Ambient d) :
    gradient (kernel d t) x=(-(1/(2*t))*kernel d t x) • x := by
  unfold gradient
  rw [(kernel_hasFDerivAt d t x).fderiv]
  change (toDual ℝ (Ambient d)).symm ((-(1/(2*t))*kernel d t x) • toDual ℝ (Ambient d) x)=_
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply]


end HarmonicMeasure.Heat
