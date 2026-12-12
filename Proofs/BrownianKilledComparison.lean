module

public import BrownianNestedExit

@[expose] public section


/-! Genuine comparison with killing at a surrounding boundary. Actual
nested stopped laws and the proved immediate-exit law identify the landing
term on the inner compact set. The outer term keeps its actual exit mass.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem brownianExitLaw_killed_comparison (d : ℕ)
    (U V K : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V) (hK : IsClosed K)
    (hKU : K⊆Uᶜ) (hsub : V∩Kᶜ⊆U) (x : Ambient d) (hx : x∈V∩Kᶜ)
    (hfin : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x,exitTime (V∩Kᶜ) omega<⊤)
    (A : Set (Ambient d)) (hA : MeasurableSet A) (hAK : A⊆K) (M : ℝ≥0∞)
    (hM : ∀ z∈frontier V,brownianExitLaw d U hU z A≤M) :
    brownianExitLaw d (V∩Kᶜ) (hV.inter hK.isOpen_compl) x A ≤ brownianExitLaw d U hU x A ∧
      brownianExitLaw d U hU x A ≤
        brownianExitLaw d (V∩Kᶜ) (hV.inter hK.isOpen_compl) x A +
          M*brownianExitLaw d (V∩Kᶜ) (hV.inter hK.isOpen_compl) x Vᶜ := by
  let D := V∩Kᶜ
  have hD : IsOpen D := hV.inter hK.isOpen_compl
  let ν := brownianExitLaw d D hD x
  have he := brownianExitLaw_eq_restart_of_ae_finite d U D hU hD hsub x hfin A hA
  have hI : (∫⁻ z,A.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν)=ν A := by
    rw [lintegral_indicator_const hA]
    simp
  have hJ : (∫⁻ z,Vᶜ.indicator (fun _ => M) z ∂ν)=M*ν Vᶜ :=
    lintegral_indicator_const hV.measurableSet.compl M
  have hlow (z : Ambient d) : A.indicator (fun _ => (1 : ℝ≥0∞)) z ≤
      brownianExitLaw d U hU z A := by
    by_cases hzA : z∈A
    · rw [indicator_of_mem hzA,brownianExitLaw_apply_of_not_mem d U hU z (hKU (hAK hzA)) A hA]
      simp only [hzA,ite_true]
      exact le_rfl
    · rw [indicator_of_notMem hzA]
      exact bot_le
  have hupp : ∀ᵐ z ∂ν,brownianExitLaw d U hU z A ≤
      A.indicator (fun _ => (1 : ℝ≥0∞)) z + Vᶜ.indicator (fun _ => M) z := by
    filter_upwards [show ∀ᵐ z ∂ν,z∈frontier D from ae_iff.mpr
      (brownianExitLaw_compl_frontier d D hD hx)] with z hz
    by_cases hzK : z∈K
    · have hEq : brownianExitLaw d U hU z A=A.indicator (fun _ => (1 : ℝ≥0∞)) z := by
        rw [brownianExitLaw_apply_of_not_mem d U hU z (hKU hzK) A hA]
        simp only [Set.indicator_apply]
      rw [hEq]
      exact le_self_add
    · have hzV : z∈frontier V :=
        (frontier_inter_compl_closed_subset d V K hV hK hz).resolve_left hzK
      have hnotV : z∉V := by
        have hn : z∉interior V := hzV.2
        simpa only [hV.interior_eq] using hn
      have hzA : z∉A := fun h => hzK (hAK h)
      rw [indicator_of_notMem hzA,indicator_of_mem hnotV,zero_add]
      exact hM z hzV
  constructor
  · rw [he]
    exact hI ▸ lintegral_mono hlow
  · rw [he]
    calc
      _ ≤ ∫⁻ z,A.indicator (fun _ => (1 : ℝ≥0∞)) z + Vᶜ.indicator (fun _ => M) z ∂ν :=
        lintegral_mono_ae hupp
      _ = ν A+M*ν Vᶜ := by
        rw [lintegral_add_left (measurable_const.indicator hA),hI,hJ]

theorem brownian_killed_inner_outer_mass_le_one (d : ℕ)
    (V K : Set (Ambient d)) (hV : IsOpen V) (hK : IsClosed K) (hKV : K⊆V)
    (x : Ambient d) :
    brownianExitLaw d (V∩Kᶜ) (hV.inter hK.isOpen_compl) x K+
      brownianExitLaw d (V∩Kᶜ) (hV.inter hK.isOpen_compl) x Vᶜ≤1 := by
  have hDis : Disjoint K Vᶜ := Set.disjoint_left.mpr fun _ hKx hnot => hnot (hKV hKx)
  rw [←measure_union hDis hV.measurableSet.compl]
  exact (measure_mono (subset_univ _)).trans
    (brownianExitLaw_mass_le_one d (V∩Kᶜ) (hV.inter hK.isOpen_compl) x)

end HarmonicMeasure.Heat
