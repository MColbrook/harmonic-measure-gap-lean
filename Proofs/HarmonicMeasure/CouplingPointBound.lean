module

public import HarmonicMeasure.UniformInverseDistance

@[expose] public section


/-! A genuine uniform near/far coupling kernel bound for all actual assigned
source and target points. The singular near part retains ENNReal infinity;
the far error is derived from the compact-continuity modulus. -/
noncomputable section
open Filter Set Function Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

 theorem exists_uniform_coupling_point_bound (q : ℕ) (a R ε : ℝ)
    (ha : 0<a) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ z w x y u v : X,∀ mi mj k L : ℝ,
      0≤mi → 0≤mj → mi≤k → mj≤k → 2≤L →
      max mi mj≤dist z w → dist x z≤mi → dist y w≤mj →
      dist u z≤mi/(2*L) → dist v w≤mj/(2*L) →
      dist x y≤R → 4*k<δ →
      rieszKernel q u v≤(6 : ENNReal)^q*
        (if dist x y≤a then rieszKernel q x y else 0)+rieszKernel q x y+ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,heps⟩ := exists_uniform_coupling_riesz_error (X := X) q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro z w x y u v mi mj k L hmi hmj hmik hmjk hL hsep hx hy hu hv hxyR hsmall
  by_cases hnear : dist x y≤a
  · rw [if_pos hnear]
    calc
      _≤(6 : ENNReal)^q*rieszKernel q x y := coupling_rieszKernel_bound q z w x y u v mi mj L hmi hmj hL hsep hx hy hu hv
      _≤(6 : ENNReal)^q*rieszKernel q x y+rieszKernel q x y := le_add_right le_rfl
      _≤(6 : ENNReal)^q*rieszKernel q x y+rieszKernel q x y+ENNReal.ofReal ε := le_add_right le_rfl
  · rw [if_neg hnear,mul_zero,zero_add]
    have hxu := coupling_source_target_displacement z x u mi L hmi hL hx hu
    have hyv := coupling_source_target_displacement w y v mj L hmj hL hy hv
    have hclose : dist x u+dist y v<δ := by linarith
    exact heps x y u v (lt_of_not_ge hnear).le hxyR hclose

end HarmonicMeasure.Approximation
