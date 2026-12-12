module

public import PalomarAnnularDefinitionBridges

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology InnerProductSpace
namespace PalomarHarmonic.IFS
variable {d : ℕ} [NeZero d]

theorem annulus_eq_native (S : IFS d) (hg : Geometry S 1 2) :
    annulus S = HarmonicMeasure.Annular.parentAnnulus d (S.ballNative hg) := rfl

theorem wordHeatTime_eq_native (S : IFS d) (hg : Geometry S 1 2)
    (ρ : ℝ) (w : List (Fin S.card)) :
    ρ^2/(wordRatio S w)^2 = HarmonicMeasure.Annular.wordHeatTime (S.ballNative hg) ρ w := by
  simp only [HarmonicMeasure.Annular.wordHeatTime, ballNative_wordRatio]

theorem goodRegion_eq_native (S : IFS d) [Nonempty (Fin S.card)] (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) :
    goodRegion S (mu d hd S.K S.compact hcap) ρ β =
      HarmonicMeasure.Annular.paperAnnularGoodRegion d (S.ballNative hg)
        (S.canonicalSymbolic hg hd hcap) ρ hρ β := by
  ext x
  simp only [goodRegion, HarmonicMeasure.Annular.paperAnnularGoodRegion,
    mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, y, ⟨hy, hgrad⟩, hxy⟩
    refine ⟨w, (HarmonicMeasure.Annular.mem_aboveScaleFinset (S.ballNative hg) hρ w).mpr ?_,
      y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [ballNative_wordRatio] using hw
    · simpa only [annulus_eq_native S hg] using hy
    · simpa only [S.wordHeat_eq_native hg hd hcap, S.wordHeatTime_eq_native hg ρ w] using hgrad
    · simpa only [ballNative_wordMap] using hxy
  · rintro ⟨w, hw, y, ⟨hy, hgrad⟩, hxy⟩
    refine ⟨w, ?_, y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [ballNative_wordRatio] using
        (HarmonicMeasure.Annular.mem_aboveScaleFinset (S.ballNative hg) hρ w).mp hw
    · simpa only [annulus_eq_native S hg] using hy
    · simpa only [S.wordHeat_eq_native hg hd hcap, S.wordHeatTime_eq_native hg ρ w] using hgrad
    · simpa only [ballNative_wordMap] using hxy

theorem badEnergyRatio_eq_native (S : IFS d) [Nonempty (Fin S.card)] (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) (ψ : E d → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    badEnergyRatio S (mu d hd S.K S.compact hcap) ψ β ρ =
      HarmonicMeasure.Annular.paperGoodComplEnergyRatio d (S.ballNative hg)
        (S.canonicalSymbolic hg hd hcap) ψ β ρ := by
  simp only [badEnergyRatio, HarmonicMeasure.Annular.paperGoodComplEnergyRatio,
    dif_pos hρ, goodRegion_eq_native S hg hd hcap hρ,
    S.probabilityVacancy_eq_native_root hg hd hcap, W_eq_native, H_eq_native]
  rfl

theorem ContactRadius_iff_native {v : E d → ℝ} {x : E d} {r : ℝ} :
    ContactRadius v x r ↔ r ∈ HarmonicMeasure.Contact.contactRadii d v x := Iff.rfl

end PalomarHarmonic.IFS
