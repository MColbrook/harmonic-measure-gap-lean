module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section


/-!
Upper Hausdorff dimension is the infimum of the Hausdorff dimensions of Borel sets of full measure. We use Yury Kudryashov's Hausdorff-dimension development in Mathlib and the measure-theoretic lemmas on absolute continuity.
-/

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace HarmonicMeasure

/-- Upper Hausdorff dimension of a Borel measure: infimum of the dimensions
of its Borel full-measure carriers. No analytic bound is built into this definition. -/
def upperHausdorffDim {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (s : Set X) (_hs : MeasurableSet s) (_hfull : μ sᶜ = 0), dimH s

section General

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ ν : Measure X}

theorem upperHausdorffDim_le_of_full {s : Set X}
    (hs : MeasurableSet s) (hfull : μ sᶜ = 0) :
    upperHausdorffDim μ ≤ dimH s := by
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le _ hfull))

/-- The nested infimum is exactly the source's infimum of set dimensions. -/
theorem upperHausdorffDim_eq_sInf (μ : Measure X) :
    upperHausdorffDim μ = sInf {a : ℝ≥0∞ | ∃ s : Set X,
      MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = a} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro a ⟨s, hs, hfull, rfl⟩
    exact upperHausdorffDim_le_of_full hs hfull
  · unfold upperHausdorffDim
    refine le_iInf fun s => le_iInf fun hs => le_iInf fun hfull => ?_
    exact sInf_le ⟨s, hs, hfull, rfl⟩

theorem upperHausdorffDim_le_univ (μ : Measure X) :
    upperHausdorffDim μ ≤ dimH (univ : Set X) :=
  upperHausdorffDim_le_of_full MeasurableSet.univ (by simp)

/-- A measure absolutely continuous with respect to another cannot have
larger upper Hausdorff dimension: every full carrier for the latter is full
for the former. -/
theorem upperHausdorffDim_mono_ac (h : μ ≪ ν) :
    upperHausdorffDim μ ≤ upperHausdorffDim ν := by
  unfold upperHausdorffDim
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hfull => ?_
  exact upperHausdorffDim_le_of_full hs (h hfull)

theorem upperHausdorffDim_eq_of_mutual_ac (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    upperHausdorffDim μ = upperHausdorffDim ν :=
  le_antisymm (upperHausdorffDim_mono_ac hμν) (upperHausdorffDim_mono_ac hνμ)

theorem upperHausdorffDim_mono_measure (h : μ ≤ ν) :
    upperHausdorffDim μ ≤ upperHausdorffDim ν :=
  upperHausdorffDim_mono_ac h.absolutelyContinuous

theorem upperHausdorffDim_mono_of_le_smul {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    upperHausdorffDim μ ≤ upperHausdorffDim ν :=
  upperHausdorffDim_mono_ac (Measure.absolutelyContinuous_of_le_smul h)

theorem upperHausdorffDim_eq_of_mutual_domination {c C : ℝ≥0∞}
    (hμν : μ ≤ C • ν) (hνμ : ν ≤ c • μ) :
    upperHausdorffDim μ = upperHausdorffDim ν :=
  le_antisymm (upperHausdorffDim_mono_of_le_smul hμν)
    (upperHausdorffDim_mono_of_le_smul hνμ)

/-- In particular, bounded positive mutual densities preserve the actual
measure dimension. The positive lower scalar is an explicit hypothesis. -/
theorem upperHausdorffDim_eq_of_sandwich {c C : ℝ≥0∞} (hc : c ≠ 0)
    (hlower : c • ν ≤ μ) (hupper : μ ≤ C • ν) :
    upperHausdorffDim μ = upperHausdorffDim ν := by
  apply upperHausdorffDim_eq_of_mutual_ac
  · exact Measure.absolutelyContinuous_of_le_smul hupper
  · exact (Measure.absolutelyContinuous_smul hc).trans hlower.absolutelyContinuous

theorem upperHausdorffDim_smul {c : ℝ≥0∞} (hc : c ≠ 0) :
    upperHausdorffDim (c • μ) = upperHausdorffDim μ :=
  upperHausdorffDim_eq_of_mutual_ac Measure.smul_absolutelyContinuous
    (Measure.absolutelyContinuous_smul hc)

theorem upperHausdorffDim_restrict_le (μ : Measure X) (s : Set X) :
    upperHausdorffDim (μ.restrict s) ≤ upperHausdorffDim μ :=
  upperHausdorffDim_mono_measure Measure.restrict_le_self

@[simp] theorem upperHausdorffDim_zero : upperHausdorffDim (0 : Measure X) = 0 := by
  apply le_antisymm
  · simpa only [dimH_empty] using
      (upperHausdorffDim_le_of_full (μ := (0 : Measure X)) MeasurableSet.empty (by simp))
  · exact bot_le

@[simp] theorem upperHausdorffDim_dirac (x : X) :
    upperHausdorffDim (Measure.dirac x) = 0 := by
  apply le_antisymm
  · simpa only [dimH_singleton] using
      (upperHausdorffDim_le_of_full (μ := Measure.dirac x)
        (measurableSet_singleton x) (by simp))
  · exact bot_le

/-- Normalizing a finite measure does not change its dimension. The source
uses this for a nonzero capacitary measure; nonzeroness is retained here. -/
theorem upperHausdorffDim_normalize (μ : Measure X) [IsFiniteMeasure μ] (_hμ : μ ≠ 0) :
    upperHausdorffDim ((μ univ)⁻¹ • μ) = upperHausdorffDim μ := by
  apply upperHausdorffDim_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top μ univ)

/-- Absolute continuity with respect to a Hausdorff measure gives the genuine
mass-distribution lower bound for any nonzero Borel measure. -/
theorem le_upperHausdorffDim_of_ac_hausdorff {d : ℝ≥0}
    (hμ : μ ≠ 0) (hac : μ ≪ Measure.hausdorffMeasure (d : ℝ)) :
    (d : ℝ≥0∞) ≤ upperHausdorffDim μ := by
  unfold upperHausdorffDim
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hfull => ?_
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hzero
  have hμs : μ s = 0 := hac hzero
  have huniv : μ univ = 0 := by
    rw [← measure_add_measure_compl hs, hμs, hfull, add_zero]
  exact hμ (Measure.measure_univ_eq_zero.mp huniv)

/-- A local diameter bound is sufficient for the mass-distribution argument.
It is a hypothesis about the actual measure, not a dimension bound assumption. -/
theorem le_upperHausdorffDim_of_diameter_bound {d : ℝ≥0} {ε : ℝ≥0∞}
    (hμ : μ ≠ 0) (hε : 0 < ε)
    (hbound : ∀ s : Set X, ediam s ≤ ε → μ s ≤ ediam s ^ (d : ℝ)) :
    (d : ℝ≥0∞) ≤ upperHausdorffDim μ := by
  apply le_upperHausdorffDim_of_ac_hausdorff hμ
  exact (Measure.le_hausdorffMeasure (d : ℝ) μ ε hε hbound).absolutelyContinuous

end General

section Euclidean

theorem upperHausdorffDim_euclidean_le (d : ℕ)
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : upperHausdorffDim μ ≤ d := by
  calc
    upperHausdorffDim μ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin d))) :=
      upperHausdorffDim_le_univ μ
    _ = d := by rw [Real.dimH_univ_eq_finrank]; simp

theorem upperHausdorffDim_euclidean_ne_top (d : ℕ)
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : upperHausdorffDim μ ≠ ⊤ :=
  ne_of_lt ((upperHausdorffDim_euclidean_le d μ).trans_lt (by simp))

end Euclidean


section FullRestrictions

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ ν : Measure X}

theorem upperHausdorffDim_restrict_eq_of_full {s : Set X} (hfull : μ sᶜ = 0) :
    upperHausdorffDim (μ.restrict s) = upperHausdorffDim μ := by
  have hs : ∀ᵐ x ∂μ, x ∈ s := by
    apply ae_iff.mpr
    convert hfull using 1
  rw [Measure.restrict_eq_self_of_ae_mem hs]

theorem le_upperHausdorffDim_of_restrict_ac_hausdorff {s : Set X} {d : ℝ≥0}
    (hpos : μ s ≠ 0) (hac : μ.restrict s ≪ Measure.hausdorffMeasure (d : ℝ)) :
    (d : ℝ≥0∞) ≤ upperHausdorffDim μ := by
  have hn : μ.restrict s ≠ 0 := fun hz => hpos (Measure.restrict_eq_zero.mp hz)
  exact (le_upperHausdorffDim_of_ac_hausdorff hn hac).trans (upperHausdorffDim_restrict_le μ s)

theorem upperHausdorffDim_euclidean_toReal_le (d : ℕ)
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (upperHausdorffDim μ).toReal ≤ (d : ℝ) := by
  simpa only [ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by simp : (d : ℝ≥0∞) ≠ ⊤) (upperHausdorffDim_euclidean_le d μ)


end FullRestrictions


section CarrierLocalization

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem exists_full_carrier_dim_eq (μ : Measure X) :
    ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = upperHausdorffDim μ := by
  classical
  let S : Set ℝ≥0∞ := {a | ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = a}
  have hS : S.Nonempty := ⟨dimH (univ : Set X), univ, MeasurableSet.univ, by simp, rfl⟩
  have hb : BddBelow S := ⟨0, fun _ _ => bot_le⟩
  obtain ⟨u, _hanti, hu, hmem⟩ := exists_seq_tendsto_sInf hS hb
  choose s hs using hmem
  let A : Set X := ⋂ n : ℕ, s n
  have hAm : MeasurableSet A := MeasurableSet.iInter fun n => (hs n).1
  have hAf : μ Aᶜ = 0 := by
    change μ (⋂ n : ℕ, s n)ᶜ = 0
    rw [compl_iInter]
    exact measure_iUnion_null fun n => (hs n).2.1
  have hbound : ∀ n : ℕ, dimH A ≤ u n := fun n =>
    (dimH_mono (iInter_subset s n)).trans_eq (hs n).2.2
  have hdim : dimH A ≤ upperHausdorffDim μ := by
    rw [upperHausdorffDim_eq_sInf]
    change dimH A ≤ sInf S
    exact ge_of_tendsto hu (Filter.Eventually.of_forall hbound)
  exact ⟨A, hAm, hAf, le_antisymm hdim (upperHausdorffDim_le_of_full hAm hAf)⟩


theorem upperHausdorffDim_le_iff_carrier (μ : Measure X) (a : ℝ≥0∞) :
    upperHausdorffDim μ ≤ a ↔ ∃ s : Set X,
      MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s ≤ a := by
  constructor
  · intro h
    obtain ⟨s, hs, hfull, hdim⟩ := exists_full_carrier_dim_eq μ
    exact ⟨s, hs, hfull, hdim.le.trans h⟩
  · rintro ⟨s, hs, hfull, hdim⟩
    exact (upperHausdorffDim_le_of_full hs hfull).trans hdim

theorem upperHausdorffDim_eq_iSup_restrict (μ : Measure X) (F : ℕ → Set X)
    (hcover : μ (⋃ n, F n)ᶜ = 0) :
    upperHausdorffDim μ = ⨆ n, upperHausdorffDim (μ.restrict (F n)) := by
  classical
  choose s hs using fun n => exists_full_carrier_dim_eq (μ.restrict (F n))
  let A : Set X := ⋃ n, s n
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun n => (hs n).1
  have hpart : ∀ n, μ ((s n)ᶜ ∩ F n) = 0 := by
    intro n
    simpa only [Measure.restrict_apply (hs n).1.compl] using (hs n).2.1
  have hsub : Aᶜ ⊆ (⋃ n, F n)ᶜ ∪ ⋃ n, (s n)ᶜ ∩ F n := by
    intro x hx
    by_cases hxc : x ∈ ⋃ n, F n
    · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxc
      right
      apply mem_iUnion.mpr
      refine ⟨n, ?_, hxn⟩
      intro hxs
      exact hx (mem_iUnion.mpr ⟨n, hxs⟩)
    · exact Or.inl hxc
  have hAf : μ Aᶜ = 0 :=
    measure_mono_null hsub (measure_union_null hcover (measure_iUnion_null hpart))
  apply le_antisymm
  · calc
      upperHausdorffDim μ ≤ dimH A := upperHausdorffDim_le_of_full hAm hAf
      _ = ⨆ n, upperHausdorffDim (μ.restrict (F n)) := by
        change dimH (⋃ n, s n) = _
        rw [dimH_iUnion]
        congr 1
        funext n
        exact (hs n).2.2
  · exact iSup_le fun n => upperHausdorffDim_restrict_le μ (F n)

theorem exists_positive_restrict_dim_gt (μ : Measure X) (F : ℕ → Set X)
    (hcover : μ (⋃ n, F n)ᶜ = 0) {a : ℝ≥0∞} (h : a < upperHausdorffDim μ) :
    ∃ n, μ (F n) ≠ 0 ∧ a < upperHausdorffDim (μ.restrict (F n)) := by
  rw [upperHausdorffDim_eq_iSup_restrict μ F hcover] at h
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp h
  refine ⟨n, ?_, hn⟩
  intro hzero
  have hr : μ.restrict (F n) = 0 := Measure.restrict_eq_zero.mpr hzero
  rw [hr, upperHausdorffDim_zero] at hn
  exact not_lt_of_ge bot_le hn


end CarrierLocalization


section MassDistribution

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X}

theorem absolutelyContinuous_hausdorff_of_scaled_diameter_bound
    {d : ℝ≥0} {ε C : ℝ≥0∞} (hε : 0 < ε) (hC : C ≠ 0) (hCtop : C ≠ ⊤)
    (hbound : ∀ s : Set X, ediam s ≤ ε → μ s ≤ C * ediam s ^ (d : ℝ)) :
    μ ≪ Measure.hausdorffMeasure (d : ℝ) := by
  have hscaled : C⁻¹ • μ ≤ Measure.hausdorffMeasure (d : ℝ) := by
    apply Measure.le_hausdorffMeasure (d : ℝ) (C⁻¹ • μ) ε hε
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    have hi : C⁻¹ * μ s ≤ C⁻¹ * (C * ediam s ^ (d : ℝ)) := by
      gcongr
      exact hbound s hs
    exact hi.trans_eq (ENNReal.inv_mul_cancel_left hC hCtop)
  exact (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hCtop)).trans
    hscaled.absolutelyContinuous

theorem le_upperHausdorffDim_of_scaled_diameter_bound
    {d : ℝ≥0} {ε C : ℝ≥0∞} (hμ : μ ≠ 0) (hε : 0 < ε) (hC : C ≠ 0) (hCtop : C ≠ ⊤)
    (hbound : ∀ s : Set X, ediam s ≤ ε → μ s ≤ C * ediam s ^ (d : ℝ)) :
    (d : ℝ≥0∞) ≤ upperHausdorffDim μ :=
  le_upperHausdorffDim_of_ac_hausdorff hμ
    (absolutelyContinuous_hausdorff_of_scaled_diameter_bound hε hC hCtop hbound)

theorem measure_zero_of_dimH_lt_of_scaled_diameter_bound
    {d : ℝ≥0} {ε C : ℝ≥0∞} (hε : 0 < ε) (hC : C ≠ 0) (hCtop : C ≠ ⊤)
    (hbound : ∀ s : Set X, ediam s ≤ ε → μ s ≤ C * ediam s ^ (d : ℝ))
    {s : Set X} (hdim : dimH s < (d : ℝ≥0∞)) : μ s = 0 :=
  measure_zero_of_dimH_lt
    (absolutelyContinuous_hausdorff_of_scaled_diameter_bound hε hC hCtop hbound) hdim


end MassDistribution


section Transport
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem upperHausdorffDim_map_measurableEquiv
    {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵐ Y) (hdim : ∀ s : Set X, dimH (e '' s) = dimH s) (μ : Measure X) :
    upperHausdorffDim (μ.map e) = upperHausdorffDim μ := by
  obtain ⟨s, hs, hfull, hsdim⟩ := exists_full_carrier_dim_eq μ
  have himg : MeasurableSet (e '' s) := e.measurableSet_image.mpr hs
  have himgfull : μ.map e (e '' s)ᶜ = 0 := by
    rw [Measure.map_apply e.measurable himg.compl]
    simpa using hfull
  apply le_antisymm
  · exact (upperHausdorffDim_le_of_full himg himgfull).trans_eq ((hdim s).trans hsdim)
  · obtain ⟨t, ht, htfull, htdim⟩ := exists_full_carrier_dim_eq (μ.map e)
    have hpre : MeasurableSet (e ⁻¹' t) := e.measurable ht
    have hprefull : μ (e ⁻¹' t)ᶜ = 0 := by
      rw [Measure.map_apply e.measurable ht.compl] at htfull
      simpa only [preimage_compl] using htfull
    have hpredim : dimH (e ⁻¹' t) = dimH t := by
      simpa only [e.image_preimage] using (hdim (e ⁻¹' t)).symm
    exact (upperHausdorffDim_le_of_full hpre hprefull).trans_eq (hpredim.trans htdim)


theorem upperHausdorffDim_map_isometryEquiv
    {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (μ : Measure X) :
    upperHausdorffDim (μ.map e) = upperHausdorffDim μ :=
  upperHausdorffDim_map_measurableEquiv e.toHomeomorph.toMeasurableEquiv
    (fun s => e.dimH_image s) μ

theorem upperHausdorffDim_map_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (μ : Measure E) :
    upperHausdorffDim (μ.map e) = upperHausdorffDim μ :=
  upperHausdorffDim_map_measurableEquiv e.toHomeomorph.toMeasurableEquiv
    (fun s => e.dimH_image s) μ


end Transport


end HarmonicMeasure
