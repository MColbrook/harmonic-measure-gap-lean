module

public import NormalizedApproximationDimensionBound
public import HarmonicMeasure.NormalizedApproximationTheorem
public import RefinedParaboloidConstants
public import BishopConsequences

@[expose] public section


/-! Unconditional global conclusions for the literal supremum over actual
Brownian harmonic measures on proper connected open domains. The constructed
normalized approximation discharges the only construction premise of the
logical transfer. The non-strict uniform relaxation bound is taken before
the strict scalar estimate, so strictness is preserved at the supremum.
The earlier parametric paraboloid conclusion follows here from this stronger
bound; this alternative proof order is recorded explicitly. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Paper

theorem canonical_equilibrium_dimension_relaxation_bound
    (d : ℕ) (hd : 3≤d) (E : Set (Euclidean d)) (hE : IsCompact E)
    (hcap : newtonianCapacityOn d E≠0) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d))≤
      ENNReal.ofReal ((d : ℝ)-1+Relaxation.value (d-1)) := by
  letI : NeZero d := ⟨by omega⟩
  apply canonical_dimension_bound_of_normalized_bound d hd _ ?_ E hE hcap
  intro K hK hcapK hQuarter
  obtain ⟨P⟩ := Approximation.exists_normalized_selfSimilar_approximation d hd K hK hcapK
    (fun x hx => mem_closedBall_zero_iff.mp (hQuarter hx))
    (fun j : ℕ => (j : ℝ)+2) (fun j => by
      have hj : (0 : ℝ)≤j := Nat.cast_nonneg j
      linarith)
  exact canonical_relaxation_bound_of_normalized_approximation d hd K hK hcapK _ P

theorem dimension_relaxation_bound (d : ℕ) (hd : 3≤d) :
    HarmonicMeasure.Analytic.dimensionSup d≤(d : ℝ)-1+Relaxation.value (d-1) := by
  letI : NeZero d := ⟨by omega⟩
  apply dimensionSup_le_relaxation_of_normalized_approximations d hd
  intro E hE hcap hQuarter
  exact Approximation.exists_normalized_selfSimilar_approximation d hd E hE hcap
    (fun x hx => mem_closedBall_zero_iff.mp (hQuarter hx))
    (fun j : ℕ => (j : ℝ)+2) (fun j => by
      have hj : (0 : ℝ)≤j := Nat.cast_nonneg j
      linarith)

theorem dimension_strict_exp_bound (d : ℕ) (hd : 3≤d) :
    HarmonicMeasure.Analytic.dimensionSup d<(d : ℝ)-1+Real.exp (-2) := by
  have h := dimension_relaxation_bound d hd
  have hv := Relaxation.value_lt_exp (m := d-1) (by omega)
  change Relaxation.value (d-1)<Real.exp (-2) at hv
  linarith

theorem dimension_three_strict_bound : HarmonicMeasure.Analytic.dimensionSup 3<(102 : ℝ)/49 := by
  have h := dimension_relaxation_bound 3 (by decide)
  have hv := Relaxation.dimension_three_upper
  norm_num at h
  linarith

theorem dimension_finite_root_bound (d : ℕ) (hd : 3≤d) :
    HarmonicMeasure.Analytic.dimensionSup d≤
      (d : ℝ)-2+(1-positiveRoot ((d-1 : ℕ) : ℝ) (Real.exp (-2)))⁻¹ := by
  have h := dimension_relaxation_bound d hd
  have hm : 2≤d-1 := by omega
  have hroot := Relaxation.value_le_root (m := d-1) hm
  let t : ℝ := positiveRoot ((d-1 : ℕ) : ℝ) (Real.exp (-2))
  have hmpos : (0 : ℝ)<((d-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hthreshold := positive_root_lt_threshold hmpos (Real.exp_pos (-2))
  have hratio : Real.exp (-2)/(1+Real.exp (-2))<1 :=
    (div_lt_one (by positivity : 0<1+Real.exp (-2))).mpr (by linarith)
  have ht : t<1 := hthreshold.trans hratio
  have hroot' : Relaxation.value (d-1)≤t/(1-t) := hroot
  calc
    _ ≤ (d : ℝ)-1+t/(1-t) := h.trans (add_le_add le_rfl hroot')
    _ = (d : ℝ)-2+(1-t)⁻¹ := by field_simp [ne_of_gt (sub_pos.mpr ht)] <;> ring

theorem bourgain_strict_exp_bound (d : ℕ) (hd : 3≤d) :
    1-Real.exp (-2)<HarmonicMeasure.Analytic.bourgainConstant d := by
  have h := dimension_strict_exp_bound d hd
  unfold HarmonicMeasure.Analytic.bourgainConstant
  linarith

theorem bourgain_three_strict_bound : (45 : ℝ)/49<HarmonicMeasure.Analytic.bourgainConstant 3 := by
  have h := dimension_three_strict_bound
  unfold HarmonicMeasure.Analytic.bourgainConstant
  norm_num
  linarith

theorem main_dimension_bounds :
    HarmonicMeasure.Analytic.dimensionSup 3<(102 : ℝ)/49 ∧
      ∀ d : ℕ,4≤d → HarmonicMeasure.Analytic.dimensionSup d<(d : ℝ)-1+Real.exp (-2) :=
  ⟨dimension_three_strict_bound,fun d hd => dimension_strict_exp_bound d (by omega)⟩

theorem refined_paraboloid_dimension_bound (d : ℕ) (hd : 3≤d)
    (u : ℝ) (hu : 0≤u) (hu1 : u≤1) :
    HarmonicMeasure.Analytic.dimensionSup d≤(d : ℝ)-refinedOpeningGap (d-1) u :=
  refinedOpening_bound_of_exp_gap (by omega : 2≤d-1) hu hu1 (dimension_strict_exp_bound d hd).le

theorem refined_paraboloid_bourgain_bound (d : ℕ) (hd : 3≤d)
    (u : ℝ) (hu : 0≤u) (hu1 : u≤1) :
    refinedOpeningGap (d-1) u≤HarmonicMeasure.Analytic.bourgainConstant d := by
  have h := refined_paraboloid_dimension_bound d hd u hu hu1
  unfold HarmonicMeasure.Analytic.bourgainConstant
  linarith

end HarmonicMeasure.Paper
