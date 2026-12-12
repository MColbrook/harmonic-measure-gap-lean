module

public import GeneralYoung

@[expose] public section


/-! Genuine Lp translation continuity, using Mathlib's joint continuity of
composition by continuous measure-preserving maps in compact-open topology.
The statements concern the actual translated representative, modulo the
ordinary volume-a.e. equivalence built into Lp. -/

noncomputable section
open MeasureTheory
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

def lpTranslationMap {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
  ⟨fun x => x - y, continuous_id.sub continuous_const⟩

theorem continuous_lpTranslationMap (d : ℕ) :
    Continuous (lpTranslationMap (d := d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.sub continuous_fst

theorem lpTranslationMap_measurePreserving {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (lpTranslationMap y) volume volume :=
  measurePreserving_sub_right volume y

def lpTranslate {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreserving (lpTranslationMap y) (lpTranslationMap_measurePreserving y) f

theorem continuous_lpTranslate {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (lpTranslate f) :=
  continuous_const.compMeasurePreservingLp (continuous_lpTranslationMap d)
    lpTranslationMap_measurePreserving hp

theorem lpTranslate_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    lpTranslate f 0 = f := by
  have he : lpTranslationMap (0 : EuclideanSpace ℝ (Fin d)) = ContinuousMap.id _ := by
    ext x
    simp [lpTranslationMap]
  simp only [lpTranslate, he]
  exact congrArg (fun T => T f) Lp.compMeasurePreserving_id

theorem norm_lpTranslate {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) : ‖lpTranslate f y‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving _ _

theorem norm_lpTranslate_sub_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) : ‖lpTranslate f y - f‖ ≤ 2 * ‖f‖ := by
  simpa only [norm_lpTranslate, two_mul] using norm_sub_le (lpTranslate f y) f

theorem eLpNorm_translation_sub_eq_ofReal_norm {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume)
    (y : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun x => f (x - y) - f x) p volume =
      ENNReal.ofReal ‖lpTranslate (hf.toLp f) y - hf.toLp f‖ := by
  have ht : MemLp (fun x => f (x - y)) p volume :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hd : MemLp (fun x => f (x - y) - f x) p volume := ht.sub hf
  have he : lpTranslate (hf.toLp f) y - hf.toLp f =
      hd.toLp (fun x => f (x - y) - f x) := rfl
  rw [he, Lp.norm_toLp _ hd, ENNReal.ofReal_toReal hd.eLpNorm_ne_top]


end HarmonicMeasure.Potential
