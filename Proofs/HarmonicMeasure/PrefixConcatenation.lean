module

public import HarmonicMeasure.PrefixComparison

@[expose] public section


/-! Actual concatenated prefix/tail events, preserving the forward finite-word
orientation. These are literal set identities, not assumed coding laws. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem futureCylinder_append {m n : ℕ} (u : Fin m → I) (w : Fin n → I) :
    futureCylinder (Fin.append u w)=futureCylinder u ∩ shiftPlus^[m] ⁻¹' futureCylinder w := by
  ext x
  simp only [futureCylinder,mem_ofPred_eq,mem_inter_iff,mem_preimage,iterate_shiftPlus_apply]
  constructor
  · intro h
    constructor
    · intro k
      simpa only [Fin.append_left,Fin.val_castAdd] using h (Fin.castAdd n k)
    · intro k
      simpa only [Fin.append_right,Fin.val_natAdd,Nat.add_comm] using h (Fin.natAdd m k)
  · rintro ⟨hu,hw⟩ k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa only [Fin.append_left,Fin.val_castAdd] using hu j
    · simpa only [Fin.append_right,Fin.val_natAdd,Nat.add_comm] using hw j

theorem append_prefix_tail_event {m n : ℕ} (u : Fin m → I) (w : Fin n → I)
    (D : Set (ℕ → I)) :
    futureCylinder (Fin.append u w) ∩ shiftPlus^[m+n] ⁻¹' D =
      futureCylinder u ∩ shiftPlus^[m] ⁻¹' (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) := by
  rw [futureCylinder_append]
  ext x
  have hi : shiftPlus^[m+n] x=shiftPlus^[n] (shiftPlus^[m] x) := by
    rw [Nat.add_comm,Function.iterate_add_apply]
  simp only [mem_inter_iff,mem_preimage,hi]
  tauto

theorem sum_measure_appended_prefix (rho : Measure (ℕ → I)) (m : ℕ) {n : ℕ}
    (w : Fin n → I) :
    (∑ u : Fin m → I,rho (futureCylinder (Fin.append u w)))=
      rho (shiftPlus^[m] ⁻¹' futureCylinder w) := by
  simp_rw [futureCylinder_append]
  exact sum_measure_prefix_inter rho m _

theorem sum_measure_appended_tail (rho : Measure (ℕ → I)) (m : ℕ) {n : ℕ}
    (w : Fin n → I) (D : Set (ℕ → I)) :
    (∑ u : Fin m → I,rho (futureCylinder (Fin.append u w) ∩ shiftPlus^[m+n] ⁻¹' D))=
      rho (shiftPlus^[m] ⁻¹' (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)) := by
  simp_rw [append_prefix_tail_event]
  exact sum_measure_prefix_inter rho m _

/-- Every actual iterated pushforward inherits the source's same prefix/tail
constants, with its own prefix mass and the original source tail measure. -/
theorem PrefixComparison.iterated_prefix_tail_bounds
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (j n : ℕ) (w : Fin n → I)
    (D : Set (ℕ → I)) (hD : MeasurableSet D) :
    let μ := (fun η : Measure (ℕ → I) => η.map shiftPlus)^[j] rho
    ENNReal.ofReal a*μ (futureCylinder w)*rho D≤μ (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) ∧
      μ (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤ENNReal.ofReal b*μ (futureCylinder w)*rho D := by
  have hθ : Measurable (shiftPlus : (ℕ → I) → ℕ → I) :=
    Measurable.of_eval fun k => measurable_pi_apply (k+1)
  have hevent : MeasurableSet (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) :=
    (measurableSet_futureCylinder w).inter ((hθ.iterate n) hD)
  dsimp only
  rw [iterate_map_eq shiftPlus hθ rho j,
    Measure.map_apply (hθ.iterate j) (measurableSet_futureCylinder w),
    Measure.map_apply (hθ.iterate j) hevent]
  have hl := Finset.sum_le_sum (fun u (_ : u∈Finset.univ) => hpc.lower (j+n) (Fin.append u w) D hD)
  have hu := Finset.sum_le_sum (fun u (_ : u∈Finset.univ) => hpc.upper (j+n) (Fin.append u w) D hD)
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_measure_appended_prefix,sum_measure_appended_tail] at hl
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_measure_appended_prefix,sum_measure_appended_tail] at hu
  exact ⟨hl,hu⟩

end HarmonicMeasure.Symbolic
