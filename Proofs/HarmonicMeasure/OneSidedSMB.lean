module

public import HarmonicMeasure.NaturalExtensionErgodic
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section


/-!
# Shannon--McMillan--Breiman for actual one-sided prefix masses

The entropy rate is the limit-under expression of the actual finite Shannon
block entropies. The proof uses the actual ergodic natural extension, the
attributed kernel-checked two-sided SMB proof, and a proved equality of all
finite marginal masses and entropies. No entropy convergence is assumed.
-/
noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def futureBlock (n : ℕ) (x : ℕ → I) : Fin n → I := fun k => x k

def futureCylinder {n : ℕ} (w : Fin n → I) : Set (ℕ → I) :=
  {x | ∀ k : Fin n, x k = w k}

def futureBlockEntropy (ν : Measure (ℕ → I)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → I, Real.negMulLog (ν.real (futureCylinder w))

def futureEntropy (ν : Measure (ℕ → I)) : ℝ :=
  limUnder atTop (fun n : ℕ => futureBlockEntropy ν n / n)

theorem measurableSet_futureCylinder {n : ℕ} (w : Fin n → I) :
    MeasurableSet (futureCylinder w) := by
  simpa only [futureCylinder, Set.setOf_forall] using
    (MeasurableSet.iInter (fun k : Fin n =>
      measurableSet_eq_fun (measurable_pi_apply (k : ℕ)) (measurable_const (a := w k))))

theorem futureCylinder_eq_prefix (x : ℕ → I) (n : ℕ) :
    futureCylinder (futureBlock n x) = {y | PiNat.res y n = PiNat.res x n} := by
  ext y
  constructor
  · intro h
    apply PiNat.res_eq_res.mpr
    intro j hj
    exact h ⟨j,hj⟩
  · intro h k
    exact PiNat.res_eq_res.mp h k.isLt

theorem futureCylinder_preimage_eta {n : ℕ} (w : Fin n → I) :
    eta ⁻¹' futureCylinder w = cylinder w := by rfl

theorem measure_cylinder_eq_future {μ : Measure (ℤ → I)} {ν : Measure (ℕ → I)}
    (hmap : μ.map eta = ν) {n : ℕ} (w : Fin n → I) :
    μ (cylinder w) = ν (futureCylinder w) := by
  rw [← hmap,Measure.map_apply measurable_eta (measurableSet_futureCylinder w),
    futureCylinder_preimage_eta]

theorem entropy_eq_future {μ : Measure (ℤ → I)} {ν : Measure (ℕ → I)}
    (hmap : μ.map eta = ν) : entropy μ = futureEntropy ν := by
  have hb (n : ℕ) : blockEntropy μ n = futureBlockEntropy ν n := by
    unfold blockEntropy futureBlockEntropy
    apply Finset.sum_congr rfl
    intro w _
    rw [measureReal_def,measureReal_def,measure_cylinder_eq_future hmap]
  simp only [entropy,futureEntropy,hb]

theorem measurable_futureCylinder_mass (ν : Measure (ℕ → I)) (n : ℕ) :
    Measurable (fun x : ℕ → I => ν.real (futureCylinder (futureBlock n x))) := by
  have hb : Measurable (futureBlock (I := I) n) :=
    Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)
  exact (measurable_of_countable (fun w : Fin n → I => ν.real (futureCylinder w))).comp hb

/-- Actual one-sided SMB at every length, with the canonical block entropy rate. -/
theorem oneSided_smb {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) :
    ∀ᵐ x ∂ν, Tendsto (fun n : ℕ =>
      -Real.log (ν.real {y | PiNat.res y n = PiNat.res x n}) / n)
      atTop (𝓝 (futureEntropy ν)) := by
  obtain ⟨μ,hprob,herg,hmap⟩ := exists_ergodic_map_eta_eq hν
  have := hprob
  have hmeas : MeasurableSet {x : ℕ → I | Tendsto (fun n : ℕ =>
      -Real.log (ν.real (futureCylinder (futureBlock n x))) / n)
      atTop (𝓝 (futureEntropy ν))} := by
    apply measurableSet_tendsto (𝓝 (futureEntropy ν))
    intro n
    exact ((Real.measurable_log.comp (measurable_futureCylinder_mass ν n)).neg).div_const n
  have hsmb := tendsto_neg_log_cylinder_entropy herg
  have hfuture : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      -Real.log (ν.real (futureCylinder (futureBlock n (eta x)))) / n)
      atTop (𝓝 (futureEntropy ν)) := by
    filter_upwards [hsmb] with x hx
    rw [entropy_eq_future hmap] at hx
    convert hx using 1
    funext n
    rw [measureReal_def,measureReal_def,measure_cylinder_eq_future hmap]
    rfl
  have hmapAE := (ae_map_iff measurable_eta.aemeasurable hmeas).mpr hfuture
  rw [hmap] at hmapAE
  simpa only [futureCylinder_eq_prefix] using hmapAE

/-- Positivity uses actual finite cylinder masses; null cylinders are removed
by a countable union, following the attributed two-sided source proof. -/
theorem ae_prefix_mass_pos {ν : Measure (ℕ → I)} [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, ∀ n : ℕ, 0 < ν.real {y | PiNat.res y n = PiNat.res x n} := by
  have h : ∀ᵐ x ∂ν, ∀ n : ℕ, ∀ w : Fin n → I,
      ν (futureCylinder w) = 0 → x ∉ futureCylinder w :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun w => by
      by_cases hw : ν (futureCylinder w) = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hw] with x hx using fun _ => hx
      · exact ae_of_all _ fun x h => absurd h hw
  filter_upwards [h] with x hx n
  rw [← futureCylinder_eq_prefix]
  exact ENNReal.toReal_pos (fun h0 => hx n (futureBlock n x) h0 (fun _ => rfl))
    (measure_ne_top _ _)

end HarmonicMeasure.Symbolic

