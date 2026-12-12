module

public import HarmonicMeasure.MovingNeighbourhoodMass
public import HarmonicMeasure.MovingCompactCapacity
public import HarmonicMeasure.BrownianPathMixture

@[expose] public section


/-! Portmanteau for actual Brownian finite-hit events from a single ordinary
surrounding sphere, with moving compact targets and shrinking landing sets.
The measure identity uses the canonical capacitary source, not a surrogate law. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat

 theorem limsup_scaled_mass_le_of_shrinking_neighbourhoods
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : FiniteMeasure X) (νn : ℕ → FiniteMeasure X)
    (hWeak : Tendsto νn atTop (𝓝 ν)) (F : Set X) (hF : IsClosed F)
    (A : ℕ → Set X) (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hClose : ∀ᶠ n in atTop,A n⊆Metric.cthickening (k n) F)
    (c : ENNReal) (hc : c≠⊤) :
    limsup (fun n => c*(νn n : Measure X) (A n)) atTop ≤ c*(ν : Measure X) F := by
  have hUpper := limsup_measure_le_of_shrinking_neighbourhoods ν νn hWeak F hF A k hk hClose
  have hFin : limsup (fun n => (νn n : Measure X) (A n)) atTop≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (ν : Measure X) F) hUpper
  have hMul := ENNReal.limsup_mul_le'
    (u := fun _n : ℕ => c) (v := fun n => (νn n : Measure X) (A n))
    (f := atTop) (Or.inr hFin) (Or.inl (by simpa only [limsup_const] using hc))
  calc
    _ ≤ c*limsup (fun n => (νn n : Measure X) (A n)) atTop := by
      simpa only [Pi.mul_def,limsup_const] using hMul
    _ ≤ _ := by gcongr

 theorem limsup_sphere_hitEvent_le_of_shrinking_neighbourhoods
    (d : ℕ) (hd : 3 ≤ d) (E : Set (Ambient d)) (hE : IsCompact E)
    (hEB : E⊆Metric.ball 0 (2 : ℝ)) (F : Set (Ambient d)) (hF : IsClosed F)
    (K : ℕ → Set (Ambient d)) (hK : ∀ n,IsCompact (K n))
    (hKB : ∀ n,K n⊆Metric.ball 0 (2 : ℝ))
    (hWeak : Tendsto (fun n => canonicalCapacitaryFiniteMeasure d hd (K n) (hK n)) atTop
      (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)))
    (A : ℕ → Set (Ambient d)) (hA : ∀ n,MeasurableSet (A n))
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hClose : ∀ᶠ n in atTop,A n⊆Metric.cthickening (k n) F) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    limsup (fun n => ν (brownianHitEvent d (K n)ᶜ (A n))) atTop ≤
      ν (brownianHitEvent d Eᶜ F) := by
  intro ν
  have hHit (n : ℕ) := brownianPathLaw_sphere_hitEvent d hd 0 (by norm_num : (0 : ℝ) < 2)
    (K n) (hK n) (hKB n) (A n) (hA n)
  have hHitE := brownianPathLaw_sphere_hitEvent d hd 0 (by norm_num : (0 : ℝ) < 2)
    E hE hEB F hF.measurableSet
  simp only [ν,hHit,hHitE]
  exact limsup_scaled_mass_le_of_shrinking_neighbourhoods
    (canonicalCapacitaryFiniteMeasure d hd E hE)
    (fun n => canonicalCapacitaryFiniteMeasure d hd (K n) (hK n)) hWeak F hF A k hk hClose
    (newtonianSphereLevel d 2) (newtonianSphereLevel_ne_top d hd (by norm_num))

end HarmonicMeasure.Heat
