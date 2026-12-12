module

public import PositiveHomothety
public import HarmonicMeasure.AffineSystems
public import HarmonicMeasure.MeasureDimension

@[expose] public section


/-! Actual canonical dimension is invariant under positive homotheties.
Reuse: Mathlib's kernel-proved Lipschitz/antilipschitz Hausdorff-dimension
bounds, the attributed actual measure-dimension transport, and the proved
Newtonian capacity/canonical probability homothety identities. The final
normalization maps the given compact set itself into the quarter-ball. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped NNReal ENNReal
namespace HarmonicMeasure.Potential

theorem positiveHomothety_dimH_image (d : ℕ) [NeZero d] (c : Euclidean d)
    (r : NNReal) (hr : r≠0) (A : Set (Euclidean d)) :
    dimH ((positiveHomothety d c r hr) '' A)=dimH A := by
  let f := HarmonicMeasure.Approximation.affineDilation c r hr
  have hf : (f : Euclidean d→Euclidean d)=positiveHomothety d c r hr := rfl
  calc
    dimH ((positiveHomothety d c r hr) '' A)=dimH (f '' A) := by rw [hf]
    _=dimH A := le_antisymm ((Dilation.lipschitzWith (f:=f)).dimH_image_le A)
      ((Dilation.antilipschitzWith (f:=f)).le_dimH_image A)

theorem upperHausdorffDim_map_positiveHomothety (d : ℕ) [NeZero d] (c : Euclidean d)
    (r : NNReal) (hr : r≠0) (μ : Measure (Euclidean d)) :
    upperHausdorffDim (μ.map (positiveHomothety d c r hr))=upperHausdorffDim μ :=
  upperHausdorffDim_map_measurableEquiv (positiveHomothety d c r hr).toMeasurableEquiv
    (positiveHomothety_dimH_image d c r hr) μ

theorem canonicalEquilibriumProbability_homothety_dimension (d : ℕ) [NeZero d] (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (c : Euclidean d) (r : NNReal) (hr : r≠0) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd ((positiveHomothety d c r hr) '' K)
      (hK.image (positiveHomothety d c r hr).continuous)
      (by rw [newtonianCapacityOn_image_positiveHomothety d c r hr K]
          exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap) : Measure (Euclidean d))=
      upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) := by
  rw [←canonicalEquilibriumProbability_map_homeomorph_scaled d hd _ r hr
    (positiveHomothety_edist d c r hr) K hK hcap,ProbabilityMeasure.toMeasure_map]
  exact upperHausdorffDim_map_positiveHomothety d c r hr _

theorem exists_quarter_ball_normalization (d : ℕ) [NeZero d] (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    ∃(r : NNReal) (hr : r≠0)
      (hcapImage : newtonianCapacityOn d ((positiveHomothety d 0 r hr) '' K)≠0),
      (positiveHomothety d 0 r hr) '' K⊆closedBall (0 : Euclidean d) (1/4) ∧
      upperHausdorffDim (canonicalEquilibriumProbability d hd ((positiveHomothety d 0 r hr) '' K)
        (hK.image (positiveHomothety d 0 r hr).continuous) hcapImage : Measure (Euclidean d))=
        upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Euclidean d=>x) K)
  let r : NNReal := ⟨1/(4*(|M|+1)),by positivity⟩
  have hrp : 0<(r : ℝ) := by change 0<1/(4*(|M|+1));positivity
  have hr : r≠0 := NNReal.coe_ne_zero.mp hrp.ne'
  have hcapImage : newtonianCapacityOn d ((positiveHomothety d 0 r hr) '' K)≠0 := by
    rw [newtonianCapacityOn_image_positiveHomothety]
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap
  refine ⟨r,hr,hcapImage,?_,canonicalEquilibriumProbability_homothety_dimension d hd K hK hcap 0 r hr⟩
  rintro x ⟨y,hy,rfl⟩
  rw [mem_closedBall,dist_zero_right,positiveHomothety_apply,zero_add,norm_smul,
    Real.norm_of_nonneg r.coe_nonneg]
  have hBound : ‖y‖≤|M|+1 := (hM y hy).trans ((le_abs_self M).trans (by linarith))
  calc
    (r : ℝ)*‖y‖≤(r : ℝ)*(|M|+1) := mul_le_mul_of_nonneg_left hBound r.coe_nonneg
    _=1/4 := by
      change (1/(4*(|M|+1)))*(|M|+1)=1/4
      field_simp [ne_of_gt (by positivity : 0 < |M|+1)] <;> ring

end HarmonicMeasure.Potential
