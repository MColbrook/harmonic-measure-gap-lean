module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section


/-! Nonnegative real integrals over genuine finite covers. Integrability
on the covered region is proved by an integrable finite indicator sum,
so the result does not exploit Bochner's nonintegrable default value. -/
noncomputable section
open Filter MeasureTheory Set
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000

theorem finite_two_cover_integral_le {X ι κ : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (t : Finset κ) (A : ι → Set X) (B : κ → Set X)
    (K : Set X) (hK : MeasurableSet K)
    (hA : ∀ i∈s,MeasurableSet (A i)) (hB : ∀ j∈t,MeasurableSet (B j))
    (hCover : K⊆(⋃ i∈s,A i)∪(⋃ j∈t,B j)) (f : X → ℝ)
    (hf : Measurable f) (hf0 : ∀ x,0≤f x)
    (hiA : ∀ i∈s,IntegrableOn f (A i) μ) (hiB : ∀ j∈t,IntegrableOn f (B j) μ) :
    IntegrableOn f K μ ∧ (∫ x in K,f x ∂μ)≤
      (∑ i∈s,∫ x in A i,f x ∂μ)+(∑ j∈t,∫ x in B j,f x ∂μ) := by
  classical
  let F : X → ℝ := fun x => ∑ i∈s,(A i).indicator f x
  let G : X → ℝ := fun x => ∑ j∈t,(B j).indicator f x
  have hAi (i : ι) (hi : i∈s) : Integrable ((A i).indicator f) μ :=
    (integrable_indicator_iff (hA i hi)).mpr (hiA i hi)
  have hBj (j : κ) (hj : j∈t) : Integrable ((B j).indicator f) μ :=
    (integrable_indicator_iff (hB j hj)).mpr (hiB j hj)
  have hF : Integrable F μ := integrable_finsetSum s hAi
  have hG : Integrable G μ := integrable_finsetSum t hBj
  have hAN (i : ι) (x : X) : 0≤(A i).indicator f x := by
    apply Set.indicator_nonneg;intro y _;exact hf0 y
  have hBN (j : κ) (x : X) : 0≤(B j).indicator f x := by
    apply Set.indicator_nonneg;intro y _;exact hf0 y
  have hFN (x : X) : 0≤F x := Finset.sum_nonneg (fun i _ => hAN i x)
  have hGN (x : X) : 0≤G x := Finset.sum_nonneg (fun j _ => hBN j x)
  have hKN (x : X) : 0≤K.indicator f x := by
    apply Set.indicator_nonneg;intro y _;exact hf0 y
  have hPoint (x : X) : K.indicator f x≤F x+G x := by
    by_cases hx : x∈K
    · rw [indicator_of_mem hx]
      rcases hCover hx with hxa|hxb
      · obtain ⟨i,hxi⟩ := mem_iUnion.mp hxa
        obtain ⟨hi,hxAi⟩ := mem_iUnion.mp hxi
        have hs := Finset.single_le_sum (f := fun i => (A i).indicator f x) (fun j _ => hAN j x) hi
        rw [indicator_of_mem hxAi] at hs
        exact hs.trans (le_add_of_nonneg_right (hGN x))
      · obtain ⟨j,hxj⟩ := mem_iUnion.mp hxb
        obtain ⟨hj,hxBj⟩ := mem_iUnion.mp hxj
        have ht := Finset.single_le_sum (f := fun j => (B j).indicator f x) (fun i _ => hBN i x) hj
        rw [indicator_of_mem hxBj] at ht
        exact ht.trans (le_add_of_nonneg_left (hFN x))
    · rw [indicator_of_notMem hx]
      exact add_nonneg (hFN x) (hGN x)
  have hiK : Integrable (K.indicator f) μ := by
    apply (hF.add hG).mono' (hf.indicator hK).aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hKN x)];exact hPoint x
  have hIF : (∫ x,F x ∂μ)=∑ i∈s,∫ x in A i,f x ∂μ := by
    change (∫ x,∑ i∈s,(A i).indicator f x ∂μ)=_
    rw [integral_finsetSum s hAi]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_indicator (hA i hi)
  have hIG : (∫ x,G x ∂μ)=∑ j∈t,∫ x in B j,f x ∂μ := by
    change (∫ x,∑ j∈t,(B j).indicator f x ∂μ)=_
    rw [integral_finsetSum t hBj]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_indicator (hB j hj)
  refine ⟨(integrable_indicator_iff hK).mp hiK,?_⟩
  rw [←integral_indicator hK]
  calc
    (∫ x,K.indicator f x ∂μ)≤∫ x,F x+G x ∂μ := integral_mono_ae hiK (hF.add hG) (ae_of_all _ hPoint)
    _=(∑ i∈s,∫ x in A i,f x ∂μ)+(∑ j∈t,∫ x in B j,f x ∂μ) := by rw [integral_add hF hG,hIF,hIG]

end HarmonicMeasure.Annular
