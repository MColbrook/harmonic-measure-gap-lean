module

public import HarmonicMeasure.MeasureLocalDimension
public import HarmonicMeasure.BrownianBoundedExitExhaustion
public import NativeSemanticBridge
public import BrownianExteriorAC
public import SharpNewtonianBounds
public import NewtonianCanonicalProbability

@[expose] public section


/-!
A nonzero measure absolutely continuous with respect to a finite exact-dimensional measure has the same upper Hausdorff dimension. The exterior Brownian hitting law of a compact nonpolar set supplies a domain attaining its equilibrium dimension. The measure argument uses the interpolation lemmas of `MeasureLocalDimension` and Mathlib's Hausdorff-measure theory.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure
set_option maxHeartbeats 600000

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem IsExactDimensional.upperHausdorffDim_of_nonzero_ac
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ≥0}
    (h : IsExactDimensional μ s) (hν : ν≠0) (hac : ν≪μ) :
    upperHausdorffDim ν=(s : ℝ≥0∞) := by
  apply le_antisymm
  · exact (upperHausdorffDim_mono_ac hac).trans_eq h.upperHausdorffDim_eq
  · by_contra hn
    have hlt : upperHausdorffDim ν<(s : ℝ≥0∞) := lt_of_not_ge hn
    obtain ⟨t,hDimt,hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have htE : (0 : ℝ≥0∞)<t := lt_of_le_of_lt bot_le hDimt
    have ht0 : 0<(t : ℝ) := by exact_mod_cast htE
    have hts' : t<s := by exact_mod_cast hts
    have hAC : ν≪Measure.hausdorffMeasure (t : ℝ) :=
      hac.trans (absolutelyContinuous_hausdorff_of_ae_localLogLimit μ s t ht0 hts' h.2)
    exact not_lt_of_ge (le_upperHausdorffDim_of_ac_hausdorff hν hAC) hDimt

end HarmonicMeasure
namespace HarmonicMeasure.Analytic
open HarmonicMeasure.Heat
set_option maxHeartbeats 600000

theorem exact_equilibrium_dimension_le_supENNReal (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (s : ℝ≥0)
    (hExact : IsExactDimensional
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) s) :
    (s : ℝ≥0∞)≤dimensionSupENNReal d := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨M,hM,hBound⟩ := exists_positive_radius_of_compact d K hK
  obtain ⟨x,hxS⟩ : (sphere (0 : Euclidean d) (M+1)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by linarith)
  have hKball : K⊆closedBall (0 : Euclidean d) M := fun y hy =>
    mem_closedBall_zero_iff.mpr (hBound y hy)
  have hxball : x∉closedBall (0 : Euclidean d) M := by
    intro hx
    have hnorm : ‖x‖=M+1 := by simpa only [dist_zero_right] using mem_sphere.mp hxS
    have hle := mem_closedBall_zero_iff.mp hx
    linarith
  have hxK : x∉K := fun h=>hxball (hKball h)
  let ν := brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x
  have hν : ν≠0 := by
    intro hz
    have hpos := brownianExitLaw_mass_pos_of_capacity_ne_zero d hd K hK hcap hxK
    change 0<ν univ at hpos
    have hzero : ν univ=0 := by rw [hz];rfl
    exact (ne_of_gt hpos) hzero
  have hAC : ν≪(canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) := by
    have h := brownianExitLaw_absolutelyContinuous_canonical_of_outside_ball d hd K hK x 0 M hKball hxball hM
    rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap] at h
    exact h.trans Measure.smul_absolutelyContinuous
  have hDim : upperHausdorffDim ν=(s : ℝ≥0∞) :=
    hExact.upperHausdorffDim_of_nonzero_ac hν hAC
  have hproper : connectedComponentIn Kᶜ x≠univ := by
    intro heq
    obtain ⟨y,hy⟩ := nonempty_of_newtonianCapacityOn_ne_zero d K hcap
    have hyC : y∈connectedComponentIn Kᶜ x := by rw [heq];trivial
    exact (connectedComponentIn_subset Kᶜ x hyC) hy
  let U : ProperDomain d :=
    ⟨connectedComponentIn Kᶜ x,hK.isClosed.isOpen_compl.connectedComponentIn,
      isConnected_connectedComponentIn_iff.mpr hxK,hproper⟩
  have hxU : x∈U.carrier := mem_connectedComponentIn hxK
  have hLaw : harmonicMeasure U.carrier U.isOpen x=ν := by
    rw [native_harmonicMeasure_eq_brownianExitLaw]
    exact brownianExitLaw_connectedComponent_eq d Kᶜ hK.isClosed.isOpen_compl x
  have hNonzero : harmonicMeasure U.carrier U.isOpen x≠0 := by rw [hLaw];exact hν
  have hSup : upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)≤dimensionSupENNReal d :=
    le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le hxU (le_iSup_of_le hNonzero le_rfl)))
  rwa [hLaw,hDim] at hSup

theorem exact_equilibrium_dimension_le_sup (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (s : ℝ≥0)
    (hExact : IsExactDimensional
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) s) :
    (s : ℝ)≤dimensionSup d := by
  have h := ENNReal.toReal_mono (dimensionSupENNReal_ne_top d)
    (exact_equilibrium_dimension_le_supENNReal d hd K hK hcap s hExact)
  simpa only [ENNReal.coe_toReal,dimensionSup] using h

theorem exact_equilibrium_upperHausdorffDim_le_supENNReal (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (s : ℝ≥0)
    (hExact : IsExactDimensional
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) s) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))≤
      dimensionSupENNReal d := by
  rw [hExact.upperHausdorffDim_eq]
  exact exact_equilibrium_dimension_le_supENNReal d hd K hK hcap s hExact

theorem exact_equilibrium_upperHausdorffDim_le_sup (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (s : ℝ≥0)
    (hExact : IsExactDimensional
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) s) :
    (upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))).toReal≤
      dimensionSup d :=
  ENNReal.toReal_mono (dimensionSupENNReal_ne_top d)
    (exact_equilibrium_upperHausdorffDim_le_supENNReal d hd K hK hcap s hExact)

end HarmonicMeasure.Analytic
