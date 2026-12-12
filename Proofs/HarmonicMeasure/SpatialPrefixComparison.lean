module

public import HarmonicMeasure.SpatialPrefixEvents
public import HarmonicMeasure.PrefixComparison
public import HarmonicMeasure.OneSidedSMB

@[expose] public section


/-! Literal spatial word-image bounds imply the manuscript symbolic prefix/tail
comparison. This is a proved event identification, not an assumed symbolic law.
All Borel subsets of the actual attractor and zero cylinders are retained. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

/-- The actual spatial comparison on every Borel part of K. Multiplication
retains zero cylinders without an undefined conditional ratio. -/
structure SpatialPrefixComparison (μ : Measure X) (a b : ℝ) : Prop where
  lower : ∀ (w : List I) (A : Set X), MeasurableSet A → A⊆S.attractor →
    ENNReal.ofReal a*μ (S.attractorCylinder w)*μ A≤μ (S.wordMap w '' A)
  upper : ∀ (w : List I) (A : Set X), MeasurableSet A → A⊆S.attractor →
    μ (S.wordMap w '' A)≤ENNReal.ofReal b*μ (S.attractorCylinder w)*μ A

/-- The genuine coding comap satisfies the actual prefix comparison. Its
probability and nonempty alphabet are derived from the given spatial law. -/
theorem SpatialPrefixComparison.to_symbolic {μ : Measure X} [IsProbabilityMeasure μ]
    (hfull : μ S.attractorᶜ=0) {a b : ℝ} (h : S.SpatialPrefixComparison μ a b) :
    PrefixComparison (S.symbolicMeasure μ) a b := by
  classical
  letI : IsProbabilityMeasure (S.symbolicMeasure μ) := S.symbolicMeasure_isProbability μ hfull
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (S.symbolicMeasure μ)
  have hRaw (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)) (hD : MeasurableSet D) :
      ENNReal.ofReal a*S.symbolicMeasure μ (futureCylinder w)*S.symbolicMeasure μ D≤
          S.symbolicMeasure μ (futureCylinder w∩shiftPlus^[n] ⁻¹' D) ∧
      S.symbolicMeasure μ (futureCylinder w∩shiftPlus^[n] ⁻¹' D)≤
          ENNReal.ofReal b*S.symbolicMeasure μ (futureCylinder w)*S.symbolicMeasure μ D := by
    let z : ℕ → I := fun k => if hk : k<n then w ⟨k,hk⟩ else x₀ k
    have hz : futureBlock n z=w := by
      funext k
      simp [futureBlock,z,k.isLt]
    let v := PiNat.res z n
    have hv : v.length=n := PiNat.res_length z n
    have hC : {y : ℕ → I | PiNat.res y v.length=v}=futureCylinder w := by
      rw [hv]
      change {y : ℕ → I | PiNat.res y n=PiNat.res z n}=futureCylinder w
      rw [←futureCylinder_eq_prefix,hz]
    let A := S.coding '' D
    have hA : MeasurableSet A := S.coding_measurableEmbedding.measurableSet_image.mpr hD
    have hAK : A⊆S.attractor := by
      rintro x ⟨y,hy,rfl⟩
      exact mem_range_self y
    have hμA : μ A=S.symbolicMeasure μ D := S.symbolicMeasure_coding_image μ hfull D
    have hμK : μ (S.attractorCylinder v)=S.symbolicMeasure μ (futureCylinder w) := by
      rw [←S.symbolicMeasure_prefix μ hfull v,hC]
    have hμw : μ (S.wordMap v '' A)=
        S.symbolicMeasure μ (futureCylinder w∩shiftPlus^[n] ⁻¹' D) := by
      rw [S.symbolicMeasure_word_coding_image μ hfull v D,hC,hv]
    have hl := h.lower v A hA hAK
    have hu := h.upper v A hA hAK
    rw [hμA,hμK,hμw] at hl hu
    exact ⟨hl,hu⟩
  exact ⟨fun n w D hD => (hRaw n w D hD).1,fun n w D hD => (hRaw n w D hD).2⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem
