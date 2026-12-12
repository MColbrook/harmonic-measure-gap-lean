module

public import RieszBasic
public import Mathlib.Topology.MetricSpace.Dilation

@[expose] public section


/-! Actual nat-exponent inverse-distance kernel homogeneity. The Newtonian
application uses exactly q=(d-2:Nat); no real exponent is rounded. The infinite
diagonal and q=0 cases remain in the statement. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {α β : Type*} [MetricSpace α] [MetricSpace β]

theorem rieszKernel_edist_scaled (q : ℕ) (f : α → β) (r : NNReal) (hr : r≠0)
    (hf : ∀ x y,edist (f x) (f y)=(r : ℝ≥0∞)*edist x y) (x y : α) :
    rieszKernel q (f x) (f y)=((r : ℝ≥0∞)^q)⁻¹*rieszKernel q x y := by
  have h0 : (r : ℝ≥0∞)^q≠0 := pow_ne_zero q (ENNReal.coe_ne_zero.mpr hr)
  have ht : (r : ℝ≥0∞)^q≠∞ := by finiteness
  unfold rieszKernel
  rw [hf,mul_pow,ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]

theorem rieszKernel_dilation (q : ℕ) (f : α →ᵈ β) (x y : α) :
    rieszKernel q (f x) (f y)=((Dilation.ratio f : ℝ≥0∞)^q)⁻¹*rieszKernel q x y :=
  rieszKernel_edist_scaled q f (Dilation.ratio f) (Dilation.ratio_ne_zero f)
    (Dilation.edist_eq f) x y

end HarmonicMeasure.Potential
