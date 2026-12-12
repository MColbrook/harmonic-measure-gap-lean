module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section


/-! A genuine thin consecutive triple in an actual nested measurable family.
The 2/N bound is derived from disjoint annuli and actual probability mass,
not supplied as an expectation premise. Weighted pigeonhole is Mathlib's. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

 theorem exists_thin_nested_triple (μ : Measure X) [IsProbabilityMeasure μ]
    (O : ℕ → Set X) (hO : ∀ a,MeasurableSet (O a)) (hm : Monotone O)
    (N : ℕ) (hN : 0<N) :
    ∃ a : ℕ,a+2<3*N ∧ μ (O (a+2)\O a)≤ENNReal.ofReal (2/(N : ℝ)) := by
  let D : Fin N → Set X := fun i => O (3*i.val+2)\O (3*i.val)
  have hD (i : Fin N) : MeasurableSet (D i) := (hO _).diff (hO _)
  have hdisj : Pairwise (Disjoint on D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hlt : i.val < j.val := hij
      exact hj.2 (hm (by omega : 3*i.val+2≤3*j.val) hi.1)
    · have hlt : j.val < i.val := hji
      exact hi.2 (hm (by omega : 3*j.val+2≤3*i.val) hj.1)
  have hsum : (∑ i : Fin N,μ (D i))≤1 := by
    calc
      _ = ∑' i : Fin N,μ (D i) := by rw [tsum_fintype]
      _ = μ (⋃ i : Fin N,D i) := (measure_iUnion hdisj hD).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hreal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠∞) hsum
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ (D i)),ENNReal.toReal_one] at hreal
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  have hmul : (N : ℝ)*(2/(N : ℝ))=2 := by field_simp
  have hs : (∑ i : Fin N,(μ (D i)).toReal)≤N • (2/(N : ℝ)) := by
    rw [nsmul_eq_mul,hmul]
    linarith only [hreal]
  have ht : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_sum_fiber_le_of_maps_to_of_sum_le_nsmul
    (f := (id : Fin N → Fin N)) (s := Finset.univ) (t := Finset.univ)
    (w := fun i => (μ (D i)).toReal) (b := 2/(N : ℝ))
    (fun _ _ => Finset.mem_univ _) ht (by simpa only [Finset.card_univ,Fintype.card_fin] using hs)
  have hbound : (μ (D i)).toReal≤2/(N : ℝ) := by simpa [Finset.sum_filter] using hi
  refine ⟨3*i.val,by have := i.isLt;omega,?_⟩
  change μ (D i)≤_
  simpa only [ENNReal.ofReal_toReal (measure_ne_top μ (D i))] using
    ENNReal.ofReal_le_ofReal hbound

end HarmonicMeasure.Approximation
