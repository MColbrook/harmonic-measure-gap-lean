module

public import HarmonicMeasure.BrownianBoundedExitExhaustion
public import HarmonicMeasure.MeasureDimension

@[expose] public section


/-! Upper measure-Hausdorff dimension for a genuine unbounded-domain exit
law is bounded by the supremum along actual bounded connected-component
exit laws. This uses full Borel carriers and actual exit-event convergence,
not an assumed dimension-exhaustion principle. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem upperHausdorffDim_brownianExitLaw_le_bounded_component_sup (d : ℕ)
    (U : Set (Ambient d)) (hU : IsOpen U) (x : Ambient d) (hx : x∈U) (N : ℕ) :
    HarmonicMeasure.upperHausdorffDim (brownianExitLaw d U hU x) ≤
      ⨆ n : ℕ,HarmonicMeasure.upperHausdorffDim (brownianExitLaw d
        (connectedComponentIn (U∩Metric.ball (0 : Ambient d) (((n+N : ℕ) : ℝ)+1)) x)
        ((hU.inter Metric.isOpen_ball).connectedComponentIn) x) := by
  let μ := brownianExitLaw d U hU x
  let ν := fun n : ℕ => brownianExitLaw d
    (connectedComponentIn (U∩Metric.ball (0 : Ambient d) (((n+N : ℕ) : ℝ)+1)) x)
    ((hU.inter Metric.isOpen_ball).connectedComponentIn) x
  choose F hF using fun n => HarmonicMeasure.exists_full_carrier_dim_eq (ν n)
  let S := ⋃ n : ℕ,F n
  have hSm : MeasurableSet S := MeasurableSet.iUnion (fun n => (hF n).1)
  let A := Sᶜ∩Uᶜ
  have hAm : MeasurableSet A := hSm.compl.inter hU.isClosed_compl.measurableSet
  have hAn (n : ℕ) : ν n A=0 := by
    apply measure_mono_null ?_ (hF n).2.1
    intro y hy hFn
    exact hy.1 (mem_iUnion.mpr ⟨n,hFn⟩)
  have hAlim : Tendsto (fun n : ℕ => ν n A) atTop (𝓝 (μ A)) :=
    (brownian_bounded_component_exit_limit d U hU x A hAm inter_subset_right).comp
      (tendsto_add_atTop_nat N)
  have hAzero : μ A=0 := by
    have hzero : Tendsto (fun n : ℕ => ν n A) atTop (𝓝 0) := by
      simpa only [hAn] using (tendsto_const_nhds (x := (0 : ENNReal)) :
        Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0))
    exact tendsto_nhds_unique hAlim hzero
  have hUzero : μ U=0 := by
    have hdisj : Disjoint (frontier U) U := disjoint_frontier_iff_isOpen.mpr hU
    apply measure_mono_null ?_ (brownianExitLaw_compl_frontier d U hU hx)
    intro y hy hf
    exact Set.disjoint_left.mp hdisj hf hy
  have hfull : μ Sᶜ=0 := by
    apply measure_mono_null ?_ (measure_union_null hAzero hUzero)
    intro y hy
    by_cases hyU : y∈U
    · exact Or.inr hyU
    · exact Or.inl ⟨hy,hyU⟩
  calc
    _ ≤ dimH S := HarmonicMeasure.upperHausdorffDim_le_of_full hSm hfull
    _ = ⨆ n : ℕ,dimH (F n) := by dsimp only [S];rw [dimH_iUnion]
    _ = ⨆ n : ℕ,HarmonicMeasure.upperHausdorffDim (ν n) := by
      congr 1
      funext n
      exact (hF n).2.2

theorem eventually_bounded_connected_component_data (d : ℕ) (U : Set (Ambient d))
    (hU : IsOpen U) (hproper : U≠univ) (x : Ambient d) (hx : x∈U) :
    ∀ᶠ n : ℕ in atTop,
      let V := connectedComponentIn (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) x
      IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ V≠univ ∧ x∈V := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hxBall : x∈Metric.ball (0 : Ambient d) ((n : ℝ)+1) := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith only [hN,hnR]
  have hxInt : x∈U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1) := ⟨hx,hxBall⟩
  refine ⟨(hU.inter Metric.isOpen_ball).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hxInt,
    Metric.isBounded_ball.subset ((connectedComponentIn_subset _ _).trans inter_subset_right),?_,
    mem_connectedComponentIn hxInt⟩
  intro heq
  apply hproper
  apply Set.eq_univ_of_forall
  intro y
  have hy : y∈connectedComponentIn (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) x := by rw [heq];trivial
  exact (connectedComponentIn_subset _ _ hy).1

theorem exists_bounded_domain_dimension_exhaustion (d : ℕ) (U : Set (Ambient d))
    (hU : IsOpen U) (hproper : U≠univ) (x : Ambient d) (hx : x∈U) :
    ∃ N : ℕ,
      (∀ n : ℕ,
        let V := connectedComponentIn (U∩Metric.ball (0 : Ambient d) (((n+N : ℕ) : ℝ)+1)) x
        IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ V≠univ ∧ x∈V) ∧
      HarmonicMeasure.upperHausdorffDim (brownianExitLaw d U hU x) ≤
        ⨆ n : ℕ,HarmonicMeasure.upperHausdorffDim (brownianExitLaw d
          (connectedComponentIn (U∩Metric.ball (0 : Ambient d) (((n+N : ℕ) : ℝ)+1)) x)
          ((hU.inter Metric.isOpen_ball).connectedComponentIn) x) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_bounded_connected_component_data d U hU hproper x hx)
  exact ⟨N,(fun n => hN (n+N) (by omega)),
    upperHausdorffDim_brownianExitLaw_le_bounded_component_sup d U hU x hx N⟩

end HarmonicMeasure.Heat
