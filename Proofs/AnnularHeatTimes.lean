module

public import AnnularStoppingPartition
public import Mathlib.Data.Fintype.Lattice

@[expose] public section


/-! Exact normalized heat-time ranges. The minimum contraction is an
actual attained minimum of the finite family, not a chosen lower proxy. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [Nontrivial X]
  [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

def wordHeatTime (ρ : ℝ) (w : List I) : ℝ := ρ^2/(S.wordRatio w : ℝ)^2

theorem actual_wordRatio_pos (w : List I) : 0<(S.wordRatio w : ℝ) := by
  rw [←S.wordMap_ratio]
  exact_mod_cast Dilation.ratio_pos (S.wordMap w)

theorem exists_actual_minimum_contraction :
    ∃ rmin : ℝ,0<rmin ∧ rmin<1 ∧
      (∀ i : I,rmin≤(Dilation.ratio (S.maps i) : ℝ)) ∧
      ∃ i : I,rmin=(Dilation.ratio (S.maps i) : ℝ) := by
  obtain ⟨i,hi⟩ := Finite.exists_min (fun i : I => (Dilation.ratio (S.maps i) : ℝ))
  refine ⟨(Dilation.ratio (S.maps i) : ℝ),?_,?_,hi,i,rfl⟩
  · exact_mod_cast Dilation.ratio_pos (S.maps i)
  · exact_mod_cast S.contracting i

theorem ancestor_wordHeatTime_lt_one {ρ : ℝ} (hρ : 0<ρ) (w : List I)
    (hw : w∈aboveScaleWords S ρ) : wordHeatTime S ρ w<1 := by
  have hp := actual_wordRatio_pos S w
  unfold wordHeatTime
  apply (div_lt_one (sq_pos_of_pos hp)).mpr
  change ρ<(S.wordRatio w : ℝ) at hw
  nlinarith

theorem stopped_wordHeatTime_lower {ρ : ℝ} (hρ : 0<ρ) (w : List I)
    (hw : w∈stoppedWords S ρ) : 1≤wordHeatTime S ρ w := by
  have hp := actual_wordRatio_pos S w
  unfold wordHeatTime
  apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
  have h := hw.2.1
  nlinarith

theorem stopped_wordHeatTime_upper (rmin : ℝ) (hrmin : 0<rmin)
    (hmin : ∀ i : I,rmin≤(Dilation.ratio (S.maps i) : ℝ))
    {ρ : ℝ} (hρ : 0<ρ) (w : List I) (hw : w∈stoppedWords S ρ) :
    wordHeatTime S ρ w≤1/rmin^2 := by
  cases w with
  | nil => exact False.elim (hw.1 rfl)
  | cons i w =>
    have hp := actual_wordRatio_pos S (i::w)
    have hparent := actual_wordRatio_pos S w
    have he : (S.wordRatio (i::w) : ℝ)=
        (Dilation.ratio (S.maps i) : ℝ)*(S.wordRatio w : ℝ) := by
      simp only [SimilaritySystem.wordRatio,List.map_cons,List.prod_cons,NNReal.coe_mul]
    have hbefore : ρ<(S.wordRatio w : ℝ) := hw.2.2
    have hprod : rmin*ρ≤(S.wordRatio (i::w) : ℝ) := by
      calc
        rmin*ρ≤rmin*(S.wordRatio w : ℝ) := mul_le_mul_of_nonneg_left hbefore.le hrmin.le
        _≤(Dilation.ratio (S.maps i) : ℝ)*(S.wordRatio w : ℝ) :=
          mul_le_mul_of_nonneg_right (hmin i) hparent.le
        _=(S.wordRatio (i::w) : ℝ) := he.symm
    unfold wordHeatTime
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hrmin)).mpr
    have hs := mul_self_le_mul_self (mul_nonneg hrmin.le hρ.le) hprod
    nlinarith

theorem actual_stopped_heat_time_compact_range :
    ∃ rmin : ℝ,0<rmin ∧ rmin<1 ∧
      (∀ i : I,rmin≤(Dilation.ratio (S.maps i) : ℝ)) ∧
      (∃ i : I,rmin=(Dilation.ratio (S.maps i) : ℝ)) ∧
      ∀ (ρ : ℝ),0<ρ → ∀ w∈stoppedWords S ρ,wordHeatTime S ρ w∈Icc 1 (1/rmin^2) := by
  obtain ⟨rmin,hrmin,hrmin1,hmin,hattain⟩ := exists_actual_minimum_contraction S
  exact ⟨rmin,hrmin,hrmin1,hmin,hattain,fun ρ hρ w hw =>
    ⟨stopped_wordHeatTime_lower S hρ w hw,stopped_wordHeatTime_upper S rmin hrmin hmin hρ w hw⟩⟩

end HarmonicMeasure.Annular
