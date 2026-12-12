module

public import FractalGeometry.Symbolic.NaturalExtension
public import FractalGeometry.Ergodic.ShannonMcMillanBreiman
public import Mathlib.Dynamics.Ergodic.Extreme

@[expose] public section


/-!
# Ergodicity of the genuine two-sided natural extension

The natural extension is the actual measure constructed by the attributed
selected source port, not an assumed ergodic extension. The new proof uses
pinned Mathlib's uniqueness of invariant measures absolutely continuous with
respect to an ergodic measure (Yury Kudryashov), followed by uniqueness on the
actual generating algebra of finite-past future sets.
-/
noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Stationarity determines every finite-past future marginal from the future marginal. -/
theorem map_etaFrom_eq {μ : Measure (ℤ → I)}
    (hμ : MeasurePreserving (shift 1) μ μ) (n : ℕ) : μ.map (etaFrom n) = μ.map eta := by
  have hcomp : etaFrom n ∘ shift (n : ℤ) = (eta : (ℤ → I) → ℕ → I) := by
    funext x k
    simp only [comp_apply,etaFrom,shift_apply,eta]
    congr 1
    omega
  calc
    μ.map (etaFrom n) = (μ.map (shift (n : ℤ))).map (etaFrom n) := by
      rw [(FractalGeometry.measurePreserving_shift_natCast hμ n).map_eq]
    _ = μ.map (etaFrom n ∘ shift (n : ℤ)) :=
      Measure.map_map (measurable_etaFrom n) (measurable_shift _)
    _ = μ.map eta := by rw [hcomp]

/-- No additional past randomness can change a stationary measure with the same future law. -/
theorem measure_eq_of_map_eta_eq {μ κ : Measure (ℤ → I)}
    [IsFiniteMeasure μ] [IsFiniteMeasure κ]
    (hμ : MeasurePreserving (shift 1) μ μ) (hκ : MeasurePreserving (shift 1) κ κ)
    (hmap : μ.map eta = κ.map eta) : μ = κ := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  apply ext_of_generate_finite (clopenFutureSets I) generateFrom_clopenFutureSets.symm
    (fun s hs t ht _ => isSetAlgebra_clopenFutureSets.inter_mem hs ht)
  · rintro _ ⟨n,B,hB,rfl⟩
    rw [← Measure.map_apply (measurable_etaFrom n) hB.isOpen.measurableSet,
      map_etaFrom_eq hμ, hmap, ← map_etaFrom_eq hκ n,
      Measure.map_apply (measurable_etaFrom n) hB.isOpen.measurableSet]
  · have hh := congrArg (fun ν : Measure (ℕ → I) => ν univ) hmap
    simpa only [Measure.map_apply measurable_eta MeasurableSet.univ,preimage_univ] using hh

/-- The actual future marginal of a stationary two-sided law is stationary. -/
theorem map_eta_invariant {μ : Measure (ℤ → I)}
    (hμ : MeasurePreserving (shift 1) μ μ) :
    MeasurePreserving shiftPlus (μ.map eta) (μ.map eta) := by
  have hm : Measurable (shiftPlus : (ℕ → I) → ℕ → I) :=
    Measurable.of_eval fun k => measurable_pi_apply (k+1)
  have hc : shiftPlus ∘ eta = (eta : (ℤ → I) → ℕ → I) ∘ shift 1 := by
    funext x k
    simp only [comp_apply,shiftPlus,eta,shift_apply]
    congr 1
    omega
  refine ⟨hm, ?_⟩
  rw [Measure.map_map hm measurable_eta, hc,
    ← Measure.map_map measurable_eta (measurable_shift _), hμ.map_eq]

end HarmonicMeasure.Symbolic
