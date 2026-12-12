module

public import HarmonicMeasure.ContactRatio
public import Mathlib.MeasureTheory.Measure.Stieltjes

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace HarmonicMeasure.Contact

/-- Put the residual survival mass at the positive final endpoint. -/
def endpointCDF (U : ℝ → ℝ) (X z : ℝ) : ℝ :=
  if z<X then 1-U (max z 0) else 1

theorem endpointCDF_monotone (U : ℝ → ℝ) (X : ℝ) (hX : 0<X)
    (ha : AntitoneOn U (Ico (0 : ℝ) X))
    (hp : ∀ z ∈ Ico (0 : ℝ) X, 0≤U z) : Monotone (endpointCDF U X) := by
  intro x y hxy
  by_cases hy : y<X
  · have hx : x<X := lt_of_le_of_lt hxy hy
    have hxm : max x 0 ∈ Ico (0 : ℝ) X := ⟨le_max_right _ _, max_lt hx hX⟩
    have hym : max y 0 ∈ Ico (0 : ℝ) X := ⟨le_max_right _ _, max_lt hy hX⟩
    simp only [endpointCDF, if_pos hx, if_pos hy]
    exact sub_le_sub_left (ha hxm hym (max_le_max hxy le_rfl)) 1
  · have hfy : endpointCDF U X y=1 := by simp [endpointCDF, hy]
    rw [hfy]
    by_cases hx : x<X
    · rw [endpointCDF, if_pos hx]
      have h := hp (max x 0) ⟨le_max_right _ _, max_lt hx hX⟩
      linarith
    · simp [endpointCDF, hx]

theorem endpointCDF_right_continuous (U : ℝ → ℝ) (X : ℝ) (hX : 0<X)
    (hc : ∀ z ∈ Ico (0 : ℝ) X, ContinuousAt U z) (x : ℝ) :
    ContinuousWithinAt (endpointCDF U X) (Ici x) x := by
  change Tendsto (endpointCDF U X) (𝓝[Ici x] x) (𝓝 (endpointCDF U X x))
  by_cases hx : x<X
  · rw [endpointCDF, if_pos hx]
    have hum := hc (max x 0) ⟨le_max_right _ _, max_lt hx hX⟩
    have hmax : ContinuousAt (fun z : ℝ => max z 0) x :=
      continuousAt_id.max continuousAt_const
    have hcomp : ContinuousAt (fun z : ℝ => U (max z 0)) x :=
      Filter.Tendsto.comp hum hmax
    have hf : ContinuousAt (fun z : ℝ => 1-U (max z 0)) x :=
      continuousAt_const.sub hcomp
    apply (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    have hsmall : ∀ᶠ z : ℝ in 𝓝[Ici x] x, z<X :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
    filter_upwards [hsmall] with z hz
    simp [endpointCDF, hz]
  · rw [endpointCDF, if_neg hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzX : X≤z := (le_of_not_gt hx).trans hz
    simp [endpointCDF, not_lt_of_ge hzX]

theorem exists_probability_endpoint_law (U : ℝ → ℝ) (X : ℝ) (hX : 0<X)
    (hzero : U 0=1) (ha : AntitoneOn U (Ico (0 : ℝ) X))
    (hp : ∀ z ∈ Ico (0 : ℝ) X, 0≤U z)
    (hc : ∀ z ∈ Ico (0 : ℝ) X, ContinuousAt U z) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioc (0 : ℝ) X)ᶜ=0 ∧
      ∀ z ∈ Ico (0 : ℝ) X, ν (Ioi z)=ENNReal.ofReal (U z) := by
  let F : StieltjesFunction ℝ :=
    ⟨endpointCDF U X, endpointCDF_monotone U X hX ha hp,
      endpointCDF_right_continuous U X hX hc⟩
  have hbot : Tendsto F atBot (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
    change (0 : ℝ) = endpointCDF U X z
    simp [endpointCDF, hz.trans hX, max_eq_right hz.le, hzero]
  have htop : Tendsto F atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop X] with z hz
    change (1 : ℝ) = endpointCDF U X z
    simp [endpointCDF, not_lt_of_ge hz]
  letI : IsProbabilityMeasure F.measure := F.isProbabilityMeasure hbot htop
  have hF0 : F 0=0 := by
    change endpointCDF U X 0=0
    simp [endpointCDF, hX, hzero]
  have hFX : F X=1 := by
    change endpointCDF U X X=1
    simp [endpointCDF]
  refine ⟨F.measure, inferInstance, ?_, ?_⟩
  · have hmass : F.measure (Ioc (0 : ℝ) X)=1 := by
      rw [F.measure_Ioc, hFX, hF0]
      norm_num
    rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), hmass]
    simp
  · intro z hz
    rw [F.measure_Ioi htop]
    change ENNReal.ofReal (1-endpointCDF U X z)=ENNReal.ofReal (U z)
    simp only [endpointCDF, if_pos hz.2, max_eq_left hz.1]
    congr 1
    ring

theorem jacobianRatio_continuousAt {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h z : ℝ)
    (htrace : (∑ i, eigenvalues i) = -h) (hcontact : ∀ i, 0<1-z*eigenvalues i) :
    ContinuousAt (jacobianRatio eigenvalues h) z := by
  have hn : Continuous (fun w : ℝ => ∏ i : Fin m, (1-w*eigenvalues i)) := by fun_prop
  have hd : Continuous (fun w : ℝ => (1+h*w/(m : ℝ))^m) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt
    (pow_ne_zero _ (comparison_factor_positive hm eigenvalues h z htrace hcontact).ne')

/-- Section 5's random endpoint exists for the actual comparison ratio, with
support on strictly positive radii and the possible residual atom at X. -/
theorem exists_jacobian_endpoint_law {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h X : ℝ) (hX : 0<X)
    (htrace : (∑ i, eigenvalues i) = -h)
    (hcontact : ∀ z ∈ Ico (0 : ℝ) X, ∀ i, 0<1-z*eigenvalues i) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioc (0 : ℝ) X)ᶜ=0 ∧
      ∀ z ∈ Ico (0 : ℝ) X,
        ν (Ioi z)=ENNReal.ofReal (jacobianRatio eigenvalues h z) := by
  apply exists_probability_endpoint_law _ X hX (jacobianRatio_at_zero eigenvalues h)
  · exact jacobianRatio_antitoneOn hm eigenvalues h htrace _ (convex_Ico 0 X)
      (fun _ hz => hz.1) hcontact
  · intro z hz
    exact (jacobianRatio_bounds hm eigenvalues h X hX htrace hcontact z hz).1.le
  · intro z hz
    exact jacobianRatio_continuousAt hm eigenvalues h z htrace (hcontact z hz)


end HarmonicMeasure.Contact
