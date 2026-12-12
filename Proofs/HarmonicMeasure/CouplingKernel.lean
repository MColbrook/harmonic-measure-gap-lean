module

public import HarmonicMeasure.CouplingGeometry
public import RieszBasic

@[expose] public section


/-! Singular inverse-distance comparison for the actual source/target coupling.
The ENNReal infinite diagonal is retained, including q=0. Multiplication and
inversion only cancel the explicitly finite nonzero scale factor. -/
noncomputable section
open Filter Set Function Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

 theorem rieszKernel_le_scale_pow_of_dist_bound (q : ℕ) (x y u v : X)
    (C : ℝ) (hC : 0<C) (hdist : dist x y≤C*dist u v) :
    rieszKernel q u v≤(ENNReal.ofReal C)^q*rieszKernel q x y := by
  have hd : edist x y≤ENNReal.ofReal C*edist u v := by
    rw [edist_dist,edist_dist,←ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hdist
  have hpow : edist x y^q≤(ENNReal.ofReal C*edist u v)^q := by gcongr
  have hinv := ENNReal.inv_le_inv.mpr hpow
  have hC0 : (ENNReal.ofReal C)^q≠0 := pow_ne_zero q (ENNReal.ofReal_pos.mpr hC).ne'
  have hCtop : (ENNReal.ofReal C)^q≠∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    rieszKernel q u v=(ENNReal.ofReal C)^q*((ENNReal.ofReal C*edist u v)^q)⁻¹ := by
      dsimp only [rieszKernel]
      symm
      rw [mul_pow,ENNReal.mul_inv (Or.inl hC0) (Or.inl hCtop),←mul_assoc,
        ENNReal.mul_inv_cancel hC0 hCtop,one_mul]
    _≤(ENNReal.ofReal C)^q*(edist x y^q)⁻¹ := by gcongr
    _=(ENNReal.ofReal C)^q*rieszKernel q x y := rfl

 theorem coupling_rieszKernel_bound (q : ℕ) (a b x y u v : X) (mi mj L : ℝ)
    (hmi : 0≤mi) (hmj : 0≤mj) (hL : 2≤L)
    (hsep : max mi mj≤dist a b)
    (hx : dist x a≤mi) (hy : dist y b≤mj)
    (hu : dist u a≤mi/(2*L)) (hv : dist v b≤mj/(2*L)) :
    rieszKernel q u v≤(6 : ENNReal)^q*rieszKernel q x y := by
  have hd := coupling_pair_distance_lower a b x y u v mi mj L hmi hmj hL hsep hx hy hu hv
  simpa only [ENNReal.ofReal_ofNat] using
    rieszKernel_le_scale_pow_of_dist_bound q x y u v 6 (by norm_num) (by linarith)

end HarmonicMeasure.Approximation
