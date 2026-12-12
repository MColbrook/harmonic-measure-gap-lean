module

public import AnnularBoundaryNull
public import AnnularStoppingPartition

@[expose] public section


/-! A genuine finite physical cover of the unit ball by all above-scale
annular pieces and first-crossing balls. The cover follows the actual
similarity maps and contraction products; no covering premise is assumed. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_closed_ball_annular_stopping_cover {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    closedBall (0 : Euclidean d) 1⊆
      (⋃ w∈aboveScaleFinset S ρ hρ,S.wordMap w '' closedParentAnnulus d S)∪
      (⋃ w∈stoppedFinset S ρ hρ,S.wordMap w '' closedBall (0 : Euclidean d) 1) := by
  let A : Set (Euclidean d) :=
    (⋃ w∈aboveScaleFinset S ρ hρ,S.wordMap w '' closedParentAnnulus d S)∪
    (⋃ w∈stoppedFinset S ρ hρ,S.wordMap w '' closedBall (0 : Euclidean d) 1)
  have hAnn (w : List I) (hw : ρ<(S.wordRatio w : ℝ)) :
      S.wordMap w '' closedParentAnnulus d S⊆A := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨(mem_aboveScaleFinset S hρ w).mpr hw,hx⟩⟩)
  have hStop (w : List I) (hw : w∈stoppedWords S ρ) :
      S.wordMap w '' closedBall (0 : Euclidean d) 1⊆A := by
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨(mem_stoppedFinset S hρ w).mpr hw,hx⟩⟩)
  let q : ℝ := S.maxRatio
  have hq : 0≤q := NNReal.coe_nonneg _
  have hq1 : q<1 := by exact_mod_cast S.maxRatio_lt_one
  have hRec (n : ℕ) : ∀ w : List I,(w=[] ∨ ρ<(S.wordRatio w.tail : ℝ)) →
      (S.wordRatio w : ℝ)*q^n≤ρ → S.wordMap w '' closedBall (0 : Euclidean d) 1⊆A := by
    induction n with
    | zero =>
      intro w hPrev hBound
      have hw : (S.wordRatio w : ℝ)≤ρ := by simpa only [pow_zero,mul_one] using hBound
      have hne : w≠[] := by
        intro he
        subst w
        simp [SimilaritySystem.wordRatio] at hw
        linarith
      exact hStop w ⟨hne,hw,hPrev.resolve_left hne⟩
    | succ n ih =>
      intro w hPrev hBound x hx
      by_cases hw : (S.wordRatio w : ℝ)≤ρ
      · have hne : w≠[] := by
          intro he
          subst w
          simp [SimilaritySystem.wordRatio] at hw
          linarith
        exact hStop w ⟨hne,hw,hPrev.resolve_left hne⟩ hx
      have hwHigh : ρ<(S.wordRatio w : ℝ) := lt_of_not_ge hw
      obtain ⟨y,hy,rfl⟩ := hx
      by_cases hyA : y∈closedParentAnnulus d S
      · exact hAnn w hwHigh ⟨y,hyA,rfl⟩
      have hi : y∈⋃ i : I,S.maps i '' ball (0 : Euclidean d) 1 := by
        by_contra hn
        exact hyA ⟨hy,hn⟩
      obtain ⟨i,z,hz,hzy⟩ := mem_iUnion.mp hi
      have hCons : (S.wordRatio (i::w) : ℝ)=
          (Dilation.ratio (S.maps i) : ℝ)*(S.wordRatio w : ℝ) := by
        simp only [SimilaritySystem.wordRatio,List.map_cons,List.prod_cons,NNReal.coe_mul]
      have hRatio : (Dilation.ratio (S.maps i) : ℝ)≤q := by exact_mod_cast S.ratio_le_max i
      have hChild : (S.wordRatio (i::w) : ℝ)*q^n≤ρ := by
        rw [hCons]
        calc
          ((Dilation.ratio (S.maps i) : ℝ)*(S.wordRatio w : ℝ))*q^n≤
              (q*(S.wordRatio w : ℝ))*q^n := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hRatio (NNReal.coe_nonneg _)) (pow_nonneg hq _)
          _=(S.wordRatio w : ℝ)*q^(n+1) := by rw [pow_succ];ring
          _≤ρ := hBound
      apply ih (i::w) (Or.inr (by simpa only [List.tail_cons] using hwHigh)) hChild
      refine ⟨z,ball_subset_closedBall hz,?_⟩
      change S.wordMap w (S.maps i z)=S.wordMap w y
      rw [hzy]
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  obtain ⟨N,hN⟩ := (hPow.eventually (gt_mem_nhds hρ)).exists
  intro x hx
  apply hRec N [] (Or.inl rfl) (by simpa only [SimilaritySystem.wordRatio,List.map_nil,List.prod_nil,
    NNReal.coe_one,one_mul] using hN.le)
  exact ⟨x,hx,rfl⟩

end HarmonicMeasure.Annular
