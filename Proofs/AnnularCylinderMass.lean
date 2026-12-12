module

public import HarmonicMeasure.SelfSimilarCylinders
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section


/-! Actual cylinder weights: the mass at a fixed depth is at most one,
and all weights through a finite depth have at most linear total mass.
The measure is the literal coding pushforward; no desired mass bound is
postulated. This works for arbitrary probability laws on infinite codes. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

def symbolicCylinder {I : Type*} (w : List I) : Set (ℕ → I) :=
  {x | PiNat.res x w.length=w}

variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)
include S

theorem symbolicCylinder_measurable (w : List I) : MeasurableSet (symbolicCylinder w) := by
  have he : S.coding ⁻¹' S.attractorCylinder w=symbolicCylinder w := by
    ext x
    rw [←S.attractor_inter_cylinderSet]
    have hx : S.coding x∈S.attractor := ⟨x,rfl⟩
    simpa only [mem_preimage,mem_inter_iff,hx,true_and,symbolicCylinder,mem_setOf_eq] using
      S.coding_mem_cylinder_iff x w
  rw [←he]
  exact (S.attractorCylinder_compact w).isClosed.measurableSet.preimage S.coding_continuous.measurable

theorem actual_cylinder_mass_eq_prefix (ν : Measure (ℕ → I)) (w : List I) :
    (S.codedMeasure ν).real (S.attractorCylinder w)=ν.real (symbolicCylinder w) := by
  change (S.codedMeasure ν (S.attractorCylinder w)).toReal=(ν (symbolicCylinder w)).toReal
  rw [S.codedMeasure_attractorCylinder]
  rfl

theorem cylinder_mass_fixed_depth_le_one (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (A : Finset (List I)) (n : ℕ) (hA : ∀ w∈A,w.length=n) :
    (∑ w∈A,ν.real (symbolicCylinder w))≤1 := by
  have hd : PairwiseDisjoint (A : Set (List I)) symbolicCylinder := by
    intro u hu v hv hne
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    apply hne
    have he : PiNat.res x n=u := by simpa only [symbolicCylinder,mem_setOf_eq,hA u hu] using hxu
    have hf : PiNat.res x n=v := by simpa only [symbolicCylinder,mem_setOf_eq,hA v hv] using hxv
    exact he.symm.trans hf
  have hm := measureReal_biUnion_finset (μ := ν) hd (fun w _ => symbolicCylinder_measurable S w)
  calc
    (∑ w∈A,ν.real (symbolicCylinder w))=ν.real (⋃ w∈A,symbolicCylinder w) := hm.symm
    _≤ν.real univ := measureReal_mono (subset_univ _) (measure_ne_top _ _)
    _=1 := by simp

theorem cylinder_mass_through_depth_le (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (N : ℕ) (A : Finset (List I)) (hA : ∀ w∈A,w.length≤N) :
    (∑ w∈A,ν.real (symbolicCylinder w))≤(N : ℝ)+1 := by
  classical
  induction N generalizing A with
  | zero =>
    simpa only [Nat.cast_zero,zero_add] using cylinder_mass_fixed_depth_le_one S ν A 0
      (fun w hw => Nat.eq_zero_of_le_zero (hA w hw))
  | succ N ih =>
    have h₀ := ih (A.filter (fun w => w.length≤N)) (fun w hw => (Finset.mem_filter.mp hw).2)
    have h₁ := cylinder_mass_fixed_depth_le_one S ν (A.filter (fun w => ¬w.length≤N)) (N+1)
      (fun w hw => by have h := Finset.mem_filter.mp hw;have h' := hA w h.1;omega)
    have he : (∑ w∈A.filter (fun w => w.length≤N),ν.real (symbolicCylinder w))+
        (∑ w∈A.filter (fun w => ¬w.length≤N),ν.real (symbolicCylinder w))=
        ∑ w∈A,ν.real (symbolicCylinder w) :=
      Finset.sum_filter_add_sum_filter_not A (fun w => w.length≤N) (fun w => ν.real (symbolicCylinder w))
    rw [←he]
    calc
      _≤((N : ℝ)+1)+1 := add_le_add h₀ h₁
      _=(↑(N+1) : ℝ)+1 := by push_cast;ring

theorem actual_cylinder_mass_through_depth_le (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (N : ℕ) (A : Finset (List I)) (hA : ∀ w∈A,w.length≤N) :
    (∑ w∈A,(S.codedMeasure ν).real (S.attractorCylinder w))≤(N : ℝ)+1 := by
  simp_rw [actual_cylinder_mass_eq_prefix S ν]
  exact cylinder_mass_through_depth_le S ν N A hA

end HarmonicMeasure.Annular
