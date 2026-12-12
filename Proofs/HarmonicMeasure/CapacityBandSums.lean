module

public import HarmonicMeasure.DyadicCapacityBound
public import HarmonicMeasure.DyadicCapacityBorel
public import HarmonicMeasure.FirstThresholdClasses
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section


/-! Actual finite capacity-band sums. Finiteness is proved before toReal is
used. Weighted pigeonhole is reused from Mathlib, and the first qualifying
classes are Borel via its genuine measurable_find construction. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def capacityBandSum (d : ℕ) (E : Set (GridSpace d)) (I : Finset ℕ)
    {J : ℕ} (b : ℕ → Fin J) (i : Fin J) (x : GridSpace d) : ℝ≥0∞ :=
  ∑ j∈I.filter (fun j => b j=i),normalizedCapacityTerm d E x 1 j

 theorem measurable_capacityBandSum (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (I : Finset ℕ)
    {J : ℕ} (b : ℕ → Fin J) (i : Fin J) : Measurable (capacityBandSum d E I b i) :=
  Finset.measurable_sum _ (fun j _ => measurable_normalizedCapacityTerm d hd E hE 1 j)

 theorem capacityBandSum_ne_top (d : ℕ) (hd : 3≤d) (E : Set (GridSpace d))
    (I : Finset ℕ) {J : ℕ} (b : ℕ → Fin J) (i : Fin J) (x : GridSpace d) :
    capacityBandSum d E I b i x≠∞ :=
  ENNReal.sum_ne_top.mpr (fun j _ => normalizedCapacityTerm_ne_top d hd E x j)

 theorem exists_capacityBandSum_ge_of_total (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (I : Finset ℕ) (J : ℕ) (hJ : 0<J) (b : ℕ → Fin J)
    (W : ℝ) (hW : 0≤W) (x : GridSpace d)
    (htotal : ENNReal.ofReal ((J : ℝ)*W)≤∑ j∈I,normalizedCapacityTerm d E x 1 j) :
    ∃ i : Fin J,W≤(capacityBandSum d E I b i x).toReal := by
  have hfin : (∑ j∈I,normalizedCapacityTerm d E x 1 j)≠∞ :=
    ENNReal.sum_ne_top.mpr (fun j _ => normalizedCapacityTerm_ne_top d hd E x j)
  have hreal := ENNReal.toReal_mono hfin htotal
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg J) hW),
    ENNReal.toReal_sum (fun j _ => normalizedCapacityTerm_ne_top d hd E x j)] at hreal
  have ht : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0,hJ⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := b) (s := I) (t := (Finset.univ : Finset (Fin J)))
    (w := fun j => (normalizedCapacityTerm d E x 1 j).toReal) (b := W)
    (fun _ _ => Finset.mem_univ _) ht (by simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hreal)
  refine ⟨i,?_⟩
  dsimp only [capacityBandSum]
  rw [ENNReal.toReal_sum (fun j _ => normalizedCapacityTerm_ne_top d hd E x j)]
  exact hi

 theorem exists_borel_capacity_band_classes (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (I : Finset ℕ)
    (J : ℕ) (hJ : 0<J) (b : ℕ → Fin J) (W : ℝ) (hW : 0≤W)
    (G : Set (GridSpace d)) (hG : MeasurableSet G)
    (htotal : ∀ x∈G,ENNReal.ofReal ((J : ℝ)*W)≤∑ j∈I,normalizedCapacityTerm d E x 1 j) :
    ∃ F : Fin J → Set (GridSpace d),(∀ i,MeasurableSet (F i) ∧ F i⊆G) ∧
      Pairwise (Disjoint on F) ∧ (⋃ i,F i)=G ∧
        ∀ i x,x∈F i → ENNReal.ofReal W≤capacityBandSum d E I b i x ∧
          ∀ k : Fin J,k < i → capacityBandSum d E I b k x<ENNReal.ofReal W := by
  let f : Fin J → GridSpace d → ℝ := fun i x => (capacityBandSum d E I b i x).toReal
  have hf (i : Fin J) : Measurable (f i) :=
    ENNReal.measurable_toReal.comp (measurable_capacityBandSum d hd E hE I b i)
  obtain ⟨F,hF,hdisj,hunion,hbound⟩ := exists_borel_first_threshold_classes J f hf G hG W
    (fun x hx => exists_capacityBandSum_ge_of_total d hd E I J hJ b W hW x (htotal x hx))
  refine ⟨F,hF,hdisj,hunion,?_⟩
  intro i x hx
  obtain ⟨hi,hbefore⟩ := hbound i x hx
  constructor
  · simpa only [f,ENNReal.ofReal_toReal (capacityBandSum_ne_top d hd E I b i x)] using
      ENNReal.ofReal_le_ofReal hi
  · intro k hki
    apply (ENNReal.toReal_lt_toReal (capacityBandSum_ne_top d hd E I b k x) ENNReal.ofReal_ne_top).mp
    simpa only [f,ENNReal.toReal_ofReal hW] using hbefore k hki

end HarmonicMeasure.Approximation
